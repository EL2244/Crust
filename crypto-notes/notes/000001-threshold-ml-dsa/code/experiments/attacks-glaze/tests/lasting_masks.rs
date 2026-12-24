//! Masks of the projections that serve again in later sessions of glaze-lasting give the engine key to whoever reads the
//! relayed sums. Sessions run the crate under the driver of its tests up to Project, at T = 2 on dealt stores of rank 1
//! and 2, with one sample each, and no party is corrupt. The rule is dropped before Project, where each party takes the
//! masks y of its first session. Two projections then differ by 48 exact equations on the key. So by linear algebra
//! alone rank r takes 256 r / 48 further sessions, rounded up, which is 171 at rank 32.
#![cfg(feature = "lasting")]
#[allow(dead_code)]
#[path = "lasting_pool/moves.rs"]
mod moves;
#[allow(dead_code)]
#[path = "../../../glaze/lasting/tests/common/session.rs"]
mod session;

use attacks_glaze::report;
use glaze_lasting::matrix::Matrix;
use glaze_lasting::params::{DEGREE, Form, MASKS, Z_BITS};
use glaze_lasting::ring::Vectors;
use glaze_lasting::zq::{self, Zq};
use moulin_mpc::ring::I192;
use moulin_mpc::wire::Vector;
use moves::{agree, whole};
use session::{Play, Seat, World, plan, run};

struct Sessions {
    /// The masks of the first session by party, if they serve again.
    kept: Option<Vec<Vec<I192>>>,
    name: [u8; 64],
    rank: usize,
    ct: Vec<Zq>,
    /// For each projection, its weights on the key and, last, its value up to the masks.
    rows: Vec<Vec<Zq>>,
}

impl Play for Sessions {
    fn messages(&mut self, round: usize, seats: &mut [Seat], messages: &mut [Vec<u8>]) {
        if round == 1 {
            for (p, seat) in seats.iter_mut().enumerate() {
                let y = seat.session.as_mut().expect("a session").masks_of_z();
                match &mut self.kept {
                    Some(kept) if kept.len() == p => kept.push(y.to_vec()),
                    Some(kept) => y.copy_from_slice(&kept[p]),
                    None => {}
                }
            }
            let [a, b] = [0, 1].map(|p| moves::samples(&messages[p][256..], DEGREE));
            self.ct = a.into_iter().zip(b).map(|(x, y)| whole(x + y, 2)).collect();
        }
        if round == 3 {
            // Name and toss are hashes of relayed bytes. They are read here at a party.
            let g = Matrix::read(seats[1].toss.as_ref().expect("a toss"), DEGREE);
            let a = Vectors::new(&self.name, &seats[1].channel.sid, 1, self.rank);
            let [y, z] = [0, 1].map(|p| Vector::integers(MASKS, Z_BITS).read_wide(&messages[p]));
            for r in 0..MASKS {
                let weights = Vec::from_iter(g.row(r).iter().map(|&x| Zq::from_i64(x as i64)));
                let value = zq::dot(&weights, &self.ct) - Zq::from_words(y[r] + z[r], 0);
                self.rows.push(a.adjoint(&weights).into_iter().chain([value]).collect());
            }
        }
    }
}

/// The entries of the engine key that so many further sessions give.
fn play(rank: usize, further: u64, again: bool) -> String {
    let mut world = World::new(Form::small(rank, 3), 2, 4, 1);
    let name = *world.loaded[1].name();
    let mut seen = Sessions { kept: again.then(Vec::new), name, rank, ct: Vec::new(), rows: Vec::new() };
    for number in 0..=further {
        run(&mut world, &[0, 1], &plan(DEGREE, 0, 5), number, 3, &mut seen).expect("a projection");
    }
    let (first, later) = seen.rows.split_at(MASKS);
    let less =
        |(k, row): (usize, &Vec<Zq>)| Vec::from_iter(row.iter().zip(&first[k % MASKS]).map(|(&x, &y)| x - y));
    let key = moves::eliminate(later.iter().enumerate().map(less).collect(), rank * DEGREE);
    let truth = Vec::from_iter(world.sk.iter().map(|&x| Zq::from_i64(x).bytes()));
    format!("engine key {}", agree(&Vec::from_iter(key.iter().map(Zq::bytes)), &truth))
}

#[test]
fn masks_that_serve_again_give_the_engine_key() {
    report("rank 1, six further sessions", &play(1, 6, true), "engine key 256 of 256");
    report("rank 2, eleven further sessions", &play(2, 11, true), "engine key 512 of 512");
    report("control, rank 1, new masks", &play(1, 6, false), "engine key 0 of 256");
}
