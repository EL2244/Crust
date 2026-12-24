//! The pool's program on dealt slots. Each pair (K, J) gives its E and each link is true. The audit of moulin-mpc finds
//! each opened value the square of a source or under a mask of its own, a twin or a mask of a link, which no value of
//! its round or before reads. Planted faults are seen.
use glaze::params::UNITS_PER_LN2;
use glaze_joined::gates::{Gates, comb};
use glaze_joined::place::{Placement, Sign};
use moulin_core::field::Fp;
use moulin_mpc::error::Abort;
use moulin_mpc::program::audit::{NONE, Run, Walk, ensure, play};
use moulin_mpc::program::{Program, Wire, Wires};
use moulin_mpc::testing::World;

const FAR: u64 = 9_123_456_789_012;

fn lambda() -> [[glaze_proof::Fp; 4]; 4] {
    core::array::from_fn(|p| {
        core::array::from_fn(|j| glaze_proof::Fp::new(7 + (p * p + 11 * j * (p + 1)) as u64))
    })
}

/// The program with its links. After the stage of each round, more may add openings to that round.
fn run(place: &Placement, world: World, more: &dyn Fn(usize, &mut Program)) -> (Run, Vec<Gates>) {
    let count = world.programs.len();
    let (mut gates, mut round) = (Vec::from_iter((0..count).map(|_| Gates::new(place, FAR))), vec![0; count]);
    let last = gates[0].rounds();
    let stage = |i: usize, program: &mut Program| {
        if round[i] <= last && !gates[i].stage(program).expect("squares") {
            gates[i].links(program, &lambda());
        }
        if round[i] <= last {
            more(round[i], program);
        }
        round[i] += 1;
        round[i] <= last + 1
    };
    let run = play(world, stage, |_| ());
    (run, gates)
}

fn signs(place: &Placement) -> Vec<Sign> {
    (0..place.chain).map(Sign::Chain).chain((0..place.index).map(Sign::Index)).collect()
}

/// Each chain from 3 to 23 with each comb. The rows of all crates that build this program lie among them.
fn sizes() -> Vec<(usize, usize)> {
    let all = Vec::from_iter((3..24).flat_map(|chain| [(chain, 64), (chain, 128)]));
    let rows = glaze_joined::rows::ROWS.iter().chain(&glaze_joined::rows::GROUPED);
    assert!(rows.into_iter().all(|r| all.contains(&(r.core.chain, r.comb))));
    all
}

#[test]
fn each_pair_gives_its_value_and_each_link_is_true() {
    // The second run turns each bit after the first zero.
    for ((chain, points), turned) in sizes().into_iter().flat_map(|x| [(x, false), (x, true)]) {
        let place = Placement::new((chain + 1) * points / 4, chain, points).expect("within the caps");
        let bit = |s: Sign, k: usize| match s {
            Sign::Chain(i) => i != k / points && (i < k / points || (i + k).is_multiple_of(3) == turned),
            Sign::Index(i) => (k % points) >> i & 1 == 1,
        };
        // Each source has a square of its own. The root r that the program takes gives the sign 1, and -r gives -1.
        let sources =
            Vec::from_iter((0..place.coins).flat_map(|k| signs(&place).into_iter().map(move |s| (s, k))));
        let squares = Vec::from_iter((3..3 + sources.len() as i64).map(|x| Fp::from_i64(x * x)));
        let inverses = Fp::inverse_roots(&squares);
        let world = World::with(place.layout(), 3, "pairs", |slots| {
            for (x, &(s, k)) in sources.iter().enumerate() {
                let root = squares[x] * inverses[x];
                slots[place.sign(s, k)] = if bit(s, k) { root } else { -root };
            }
        });
        let (run, gates) = run(&place, world, &|_, _| ());
        assert!(run.world.openings_hold());
        let e = run.world.values(gates[0].e());
        for k in 0..place.coins {
            let steps = if k / points == chain { FAR } else { (k / points) as u64 * UNITS_PER_LN2 };
            assert_eq!(e[k].value(), steps + comb(place.index)[k % points], "chain {chain}, attempt {k}");
        }
        // The kept shares give E, and their links are the opened ones.
        let kept = Vec::from_iter((0..3).map(|i| gates[i].keep(&run.world.programs[i])));
        let values = moulin_mpc::program::audit::public(&run.world.programs[0])[0];
        let links = &values[values.len() - place.coins..];
        for g in 0..place.coins / 4 {
            let shares =
                kept.iter().map(|s| glaze_joined::listing::link(&s.e[4 * g..4 * g + 4], &s.mu[g], &lambda()));
            let sum = shares.fold([glaze_proof::Fp::ZERO; 4], |x, y| core::array::from_fn(|j| x[j] + y[j]));
            assert_eq!(sum.map(|x| x.to_u64()), core::array::from_fn(|j| links[4 * g + j].value()));
            assert_ne!(sum[0].to_u64(), links[4 * g + 1].value(), "the control");
        }
    }
}

fn audit(place: &Placement, run: &Run) -> Result<(), String> {
    let mut walk = Walk::new(run)?;
    ensure(walk.bare.is_empty(), "a value opens with no mask")?;
    ensure(walk.ordered(&run.rounds, 0..0), "no order of the masks exists")?;
    ensure(walk.read_later(&run.rounds), "a mask is read in its own round or before")?;
    let mut masks = Vec::new();
    for g in 0..place.coins / 4 {
        let of = |k: usize| signs(place).into_iter().map(move |s| place.sign(s, k) as u32);
        let mut own: Vec<u32> = (4 * g..4 * g + 4).flat_map(of).collect();
        own.sort_unstable();
        for j in 0..4 {
            let read = walk.reads(&[place.mask(g, j) as u32]);
            ensure(read == own, "a link reads other values than the signs of its quartet")?;
            masks.push(place.mask(g, j));
        }
    }
    for (k, s) in (0..place.coins).flat_map(|k| signs(place).into_iter().map(move |s| (k, s))) {
        masks.extend((0..place.twins(s)).map(|j| place.twin(s, j, k)));
        // What a twin hides reads the signs of its own attempt alone.
        let own = Vec::from_iter(signs(place).into_iter().map(|s| place.sign(s, k) as u32));
        for j in 0..place.twins(s) {
            let read = walk.reads(&[place.twin(s, j, k) as u32]);
            ensure(read.iter().all(|c| own.contains(c)), "a twin hides a value of another attempt")?;
        }
    }
    masks.sort_unstable();
    let masked = (0..walk.masked.len()).filter(|&c| walk.masked[c] != NONE);
    ensure(masked.eq(masks), "the masks are not the twins and the masks of links")
}

#[test]
fn each_mask_serves_once_and_attempts_read_their_own_signs() {
    let one = |quartets: usize, chain: usize, points: usize| {
        let place = Placement::new(quartets, chain, points).expect("within the caps");
        let run = run(&place, World::new(place.layout(), 1, "audit"), &|_, _| ()).0;
        assert_eq!(audit(&place, &run), Ok(()), "{quartets} quartets, chain {chain}, {points} points");
    };
    [(1, 3, 128), (1, 3, 64), (12, 13, 128), (200, 22, 64)].into_iter().for_each(|(q, c, p)| one(q, c, p));
    // 4,100 quartets pass the end of a group of each kind.
    std::thread::scope(|threads| {
        for first in 0..4 {
            threads.spawn(move || {
                sizes().into_iter().skip(first).step_by(4).for_each(|(c, p)| one(4_100, c, p))
            });
        }
    });
}

#[test]
fn the_audit_sees_planted_faults() {
    let place = Placement::new(2, 13, 128).expect("within the caps");
    let one = |slot: usize| Wires::run(Wire::slot(slot), 1);
    let planted = |at: usize, fault: &dyn Fn(&mut Program)| {
        let more = |round: usize, program: &mut Program| {
            if round == at {
                fault(program)
            }
        };
        audit(&place, &run(&place, World::new(place.layout(), 1, "audit"), &more).0)
    };
    // Slots 8 and 9 of the masks' ciphertext are free.
    let (spare, other, mu, first) = (8, 9, place.mask(1, 2), place.twin(Sign::Chain(10), 0, 3));
    let fault = |words: &str| Err(words.to_string());
    let under = |value: usize, mask: usize| {
        move |p: &mut Program| {
            let x = p.combine(one(value), Fp::ONE, one(mask), -Fp::ONE);
            p.open(x);
        }
    };
    assert_eq!(planted(3, &under(spare, first)), fault("a mask serves twice"));
    assert_eq!(planted(11, &under(spare, mu)), fault("a mask serves twice"));
    let bare = |p: &mut Program| {
        let x = p.sum(&[Wire::slot(spare).times(Fp::from_i64(2)), Wire::slot(other).times(Fp::from_i64(2))]);
        p.open(Wires::run(x, 1));
    };
    assert_eq!(planted(3, &bare), fault("a value opens with no mask"));
    // A value reads the mask of a link before the link opens, or in its round.
    assert_eq!(planted(3, &under(mu, spare)), fault("no order of the masks exists"));
    assert_eq!(planted(11, &under(mu, spare)), fault("a mask is read in its own round or before"));
    assert_eq!(planted(0, &under(first, spare)), fault("a mask is read in its own round or before"));
    assert_eq!(planted(3, &under(other, spare)), fault("the masks are not the twins and the masks of links"));
    assert_eq!(planted(3, &|_| ()), Ok(()), "the twin passes");
}

#[test]
fn a_zero_square_ends_the_program_and_no_stage_follows_the_last() {
    let place = Placement::new(1, 13, 128).expect("within the caps");
    let signs = [Sign::Chain(0), Sign::Chain(12), Sign::Index(1), Sign::Index(6)];
    for (coin, sign) in signs.into_iter().enumerate() {
        let start = |value: i64| {
            let source = place.sign(sign, coin);
            let mut world =
                World::with(place.layout(), 1, "zero", |slots| slots[source] = Fp::from_i64(value));
            Gates::new(&place, FAR).stage(&mut world.programs[0])
        };
        assert_eq!([start(0), start(5)], [Err(Abort::OpenedValue), Ok(true)], "{sign:?}");
    }
    let (mut run, mut gates) = run(&place, World::new(place.layout(), 1, "end"), &|_, _| ());
    assert_eq!(gates[0].stage(&mut run.world.programs[0]), Err(Abort::OutOfTurn));
}

/// log2 of the ripple that a normal dither of this deviation, in nats, leaves on a comb.
fn ripple(table: &[u64], deviation: f64) -> f64 {
    let (unit, tau) = (UNITS_PER_LN2, core::f64::consts::TAU);
    let weight = |x: u64| 2f64.powf(x as f64 / unit as f64);
    let term = |k: u64| {
        let part = |f: fn(f64) -> f64| -> f64 {
            table.iter().map(|&x| weight(x) * f(tau * (k * x % unit) as f64 / unit as f64)).sum()
        };
        let phi = tau * k as f64 / core::f64::consts::LN_2 * deviation;
        part(f64::cos).hypot(part(f64::sin)) * (-phi * phi / 2.0).exp()
    };
    (2.0 * (1..260).map(term).sum::<f64>() / table.iter().map(|&x| weight(x)).sum::<f64>()).log2()
}

#[test]
fn the_comb_of_64_is_that_of_the_proof_and_has_its_ripple() {
    // The sum of the table in proofs/glaze-lean.md, plain and with the weights 1, 4, 9, ...
    let sum = |power: u32| comb(6).iter().zip(1u64..).map(|(x, j)| j.pow(power) * x).sum::<u64>();
    assert_eq!((sum(0), sum(2)), (11683514205465, 25530543950655492));
    assert!(ripple(comb(6), 0.026) < -40.5 && ripple(comb(7), 0.016) < -40.4);
    // Controls: the smaller dither, and one point moved by 1,000 units.
    let mut moved = comb(6).to_vec();
    moved[20] += 1000;
    assert!(ripple(comb(6), 0.016) > -19.0 && ripple(&moved, 0.026) > -28.0);
}
