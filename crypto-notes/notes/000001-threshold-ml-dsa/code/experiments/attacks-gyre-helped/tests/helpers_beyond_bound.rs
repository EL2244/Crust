//! One helper more than the bound h (specification, sections 1 and 12), in setting B. The adversary holds the keys or
//! seeds of some helpers and a record of the network. No holder's key is read. All steps are real. Each control makes
//! the same move with one helper fewer or under a larger h, where the points are too few for the degree.
#[path = "support/store.rs"]
mod store;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{KEY, NO_KEY, key, report};
use attacks_gyre_helped::world::Keys;
use gyre_helped::circuit::{Attempts, XI_CANDIDATES};
use gyre_helped::engine::Helper;
use gyre_helped::field::{add, is_non_residue, low_root, mul, neg};
use gyre_helped::hand_off::width;
use gyre_helped::hash::{short, values};
use gyre_helped::key::N1;
use gyre_helped::keycircuit::KeyCircuit;
use gyre_helped::keygen::{Committee, Step};
use gyre_helped::pack::{Geometry, dot, lane, point, weights};
use gyre_helped::shows::{Fresh, Out, Program, Show, View};
use gyre_helped::wire::Reader;
use store::{Opened, Record, generate_honest, links, nothing, prepare, run_name, two_rounds};

/// Place by place, the value at x of the polynomial through the given lists at the given nodes.
fn through(nodes: &[u32], lists: &[Vec<u32>], x: u32) -> Vec<u32> {
    let w = &weights(nodes, &[x])[0];
    (0..lists[0].len()).map(|c| dot(w, &Vec::from_iter(lists.iter().map(|l| l[c])))).collect()
}

/// At 3 of 3, hosts 0 and 1 each run a holder and a helper, and both are corrupt, which the bound on holders allows.
/// Their helpers keep the points of s1 that they hold in key generation, which the play forms again from their seeds.
/// The holders add nothing to the move.
fn hosts(m: usize, h: usize) -> &'static str {
    let c = Committee::setting_b(3, 3, m, h, 1, 1).unwrap();
    let (mut run, geo, name) = (generate_honest(&c), c.geometry().unwrap(), run_name(&c));
    let task = short(b"gyre-helped/keygen-batch", &[&name, b"circuit"]);
    let points = |a: usize| {
        let (taken, seed) = (&run.taken[a], short(b"gyre-helped/nonce-seed", &[&store::seeds(a).1, &task]));
        let keys = links(&c, a, taken).run[..m].to_vec();
        let mut own = Helper::new(&geo, a, keys, name, task, &seed, KeyCircuit::new());
        own.round(&geo, &task).unwrap();
        taken.iter().filter(|t| t.0 == Step::Circuit).for_each(|t| drop(own.round(&geo, &t.1).unwrap()));
        own.program().unwrap().s()[..N1].to_vec()
    };
    let s1 = through(&[point(0), point(1)], &[points(0), points(1)], 0);
    key(run.keys().unwrap().public.pk(), &s1)
}

#[test]
fn hosts_with_a_helper_and_a_holder_count_against_both_bounds() {
    report("two hosts at 3 of 3, h = 1, before any signing", hosts(3, 1), KEY);
    report("two hosts at 3 of 3, h = 2, before any signing", hosts(5, 2), NO_KEY);
}

/// The pair keys in the stored string of a helper, which stand in the clear before its last 64 bytes.
struct File {
    me: usize,
    holders: Vec<[u8; 32]>,
    peers: Vec<[u8; 32]>,
}

/// An honest run at 2 of 3: key generation, a batch of one group, its hand-off, and two rounds on each of k lanes. The
/// helpers' keys are stored, and the first count of them are read afterwards.
fn recorded(m: usize, k: usize, count: usize) -> (Keys, Vec<File>, Record, Vec<Opened>) {
    let keys = Keys::generate(&Committee::setting_b(3, 2, m, 1, k, k).unwrap(), "files");
    let (public, mut signers) = (&keys.public, keys.signers());
    let record =
        prepare((&keys.helpers, &vec![public; m]), (&mut signers, public), &[0, 1], [1; 32]).unwrap();
    let open = |s| two_rounds(public, &record.handed, s, &mut signers, nothing).unwrap();
    let opened = (0..k).map(open).collect();
    let read = |me: usize| {
        let string = keys.helpers[me].store(public, &[me as u8; 32]).unwrap();
        let pairs = string[string.len() - 32 * (3 + m + 2)..].as_chunks::<32>().0;
        File { me, holders: pairs[..3].to_vec(), peers: pairs[3..3 + m].to_vec() }
    };
    let files = (0..count).map(read).collect();
    (keys, files, record, opened)
}

/// The pair keys of a helper with the holders take the masks off its recorded hand-off, which leaves its points of xi.
/// These fix lane 0 from the other lanes, and so one combination of the responses of all lanes.
fn from_hand_off(m: usize, k: usize, count: usize) -> &'static str {
    let (keys, files, record, opened) = recorded(m, k, count);
    let points = |file: &File| {
        let (a, mut xi) = (file.me, Reader::new(&record.sent[file.me]).values(width(2)).unwrap());
        for j in 0..2 {
            let [from, to, group] = [a as u32, j as u32, 0].map(u32::to_le_bytes);
            let parts: [&[u8]; 5] = [&file.holders[j], &from, &to, &record.handed.label, &group];
            let mask = values(b"gyre-helped/hand-off", &parts, N1);
            (0..N1).for_each(|c| xi[c] = add(xi[c], mask[c]));
        }
        xi[..N1].to_vec()
    };
    let nodes: Vec<u32> = (1..k).map(lane).chain((0..count).map(point)).collect();
    let lists: Vec<_> = opened[1..].iter().map(|o| o.psi.clone()).chain(files.iter().map(points)).collect();
    let w = &weights(&nodes, &[lane(0)])[0];
    let c_hat = std::array::from_fn(|p| (1..k).fold(0, |x, s| add(x, mul(w[s - 1], opened[s].c_hat[p]))));
    let s1 = from_two(&opened[0].psi, &opened[0].c_hat, &through(&nodes, &lists, lane(0)), &c_hat).unwrap();
    key(keys.public.pk(), &s1)
}

#[test]
fn key_files_open_a_recorded_hand_off() {
    report("h = 1, one lane, two files, one attempt", from_hand_off(3, 1, 2), KEY);
    report("h = 1, one lane, one file, one attempt", from_hand_off(3, 1, 1), NO_KEY);
    report("h = 1, two lanes, two files, both attempts of a group", from_hand_off(5, 2, 2), KEY);
    report("h = 1, two lanes, one file, both attempts of a group", from_hand_off(5, 2, 1), NO_KEY);
}

/// The circuit, with a note of the helper's points of the first values, their opened squares and the range tests.
struct Noted {
    circuit: Attempts,
    round: usize,
    points: Vec<u32>,
    opened: Vec<Vec<Vec<u32>>>,
}

const BITS: usize = 23 * XI_CANDIDATES;

impl Program for Noted {
    fn fresh(&self) -> usize {
        self.circuit.fresh()
    }

    fn shows(&self) -> [usize; 2] {
        self.circuit.shows()
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let shows = self.circuit.ask(fresh);
        if self.round == 0 {
            self.points = shows[..BITS].iter().map(|s| s.pairs[0].0).collect();
        }
        shows
    }

    fn take(&mut self, outs: &[Out]) {
        if self.round == 0 || self.round == 3 {
            self.opened.push(outs.iter().take(BITS).map(Out::lanes).collect());
        }
        self.round += 1;
        self.circuit.take(outs);
    }
}

/// The pair keys of a helper with the other helpers run the recorded batch again, under the batch nonce of the record.
/// Each bit of xi is the sign of a value whose square is open, and one choice of signs in two lanes fits the points.
fn from_batch(count: usize) -> String {
    let (keys, files, record, opened) = recorded(5, 2, count);
    let (public, geo) = (&keys.public, Geometry::new(5, 1, 2).unwrap());
    let again = |file: &File| {
        let (a, to) = (file.me, &record.to[file.me]);
        let circuit = Attempts::for_key(View::of(geo.to_points[a].clone()), public);
        let noted = Noted { circuit, round: 0, points: Vec::new(), opened: Vec::new() };
        let mut own = Helper::new(&geo, a, file.peers.clone(), public.kid(), [1; 32], &[0; 32], noted);
        own.pick_nonce(to[1][64 * a..64 * a + 64].try_into().unwrap());
        to.iter().for_each(|m| drop(own.round(&geo, m).unwrap()));
        let noted = own.program_mut().unwrap();
        (std::mem::take(&mut noted.points), std::mem::take(&mut noted.opened))
    };
    let noted: Vec<_> = files.iter().map(again).collect();
    let w = &weights(&Vec::from_iter([lane(1)].into_iter().chain((0..count).map(point))), &[lane(0)])[0];
    let (squares, range) = (&noted[0].1[0], &noted[0].1[1]);
    let mut fixed = 0;
    let mut bit = |b: usize| {
        let [r0, r1] = [0, 1].map(|s| low_root(squares[b][s]).unwrap());
        let known = (0..count).fold(0, |x, q| add(x, mul(w[q + 1], noted[q].0[b])));
        let fits = |a0: u32| [r1, neg(r1)].iter().any(|&a1| a0 == add(known, mul(w[0], a1)));
        fixed += usize::from(fits(r0) != fits(neg(r0)));
        u32::from(fits(r0))
    };
    let picked = (0..XI_CANDIDATES).filter(|&j| is_non_residue(range[j][0])).take(N1);
    let xi: Vec<u32> = picked.map(|j| (0..23).map(|i| bit(23 * j + i) << i).sum()).collect();
    let s1 = from_two(&opened[0].psi, &opened[0].c_hat, &xi, &[0; 256]).unwrap();
    format!("{fixed} of {} bits fixed: {}", 23 * N1, key(public.pk(), &s1))
}

#[test]
fn key_files_open_a_recorded_batch() {
    let (all, none) = (format!("29440 of 29440 bits fixed: {KEY}"), "0 of 29440 bits fixed: no key");
    report("h = 1, two lanes, two files, one attempt", &from_batch(2), &all);
    report("h = 1, two lanes, one file, one attempt", &from_batch(1), none);
}
