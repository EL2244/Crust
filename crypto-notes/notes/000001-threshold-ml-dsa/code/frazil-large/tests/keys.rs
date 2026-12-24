//! Key generation: true keys, the key test at its edges, and cheaters beside their twins, in three forms.
mod common;

use common::{Fail, generate_to, generate_with, named};
use frazil_large::key::{CAPS, Share};
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::{BOTH, PLACES, Profile};
use frazil_large::{Abort, dealer, rule};
use harness::meter::{Phase, Silence};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Data, Planes, Q, Small, Wide};
use large_engine::keys::{self, Request};
use large_engine::points;
use large_engine::program::deals;

type Ends = Result<Vec<Result<Share, Silence<Abort>>>, Fail>;

/// Runs each of these tests at 5 of 7, at 9 of 13 (other slots, wires and dealers) and on the programs for absent holders.
macro_rules! in_three_forms {
    ($($name:ident),*) => {
        mod among_seven {
            $(#[test] fn $name() { super::$name(&super::Profile::row(5, 7, 2).unwrap()) })*
        }
        mod among_thirteen {
            $(#[test] #[ignore = "slow"] fn $name() { super::$name(&super::Profile::row(9, 13, 4).unwrap()) })*
        }
        mod with_absent {
            $(#[test] #[ignore = "slow"] fn $name() { super::$name(&super::Profile::row(5, 7, 2).unwrap().with_absent()) })*
        }
    };
}

in_three_forms!(
    a_generated_key_is_short_uniform_and_tested_at_its_edges,
    masks_that_differ_between_the_rings_are_refused,
    a_changed_list_or_request_is_refused,
    other_profiles_holders_and_keys_are_refused,
    a_first_request_has_no_body_and_the_end_tests_keys_and_tr
);

fn run(
    p: &Profile,
    change: impl Fn(usize, &mut Keygen) + Sync,
    mut lie: impl FnMut(usize, &mut Vec<Vec<u8>>),
) -> Ends {
    let (keys, kems) = named(keys::deal(&p.terms, &[5; 64]));
    generate_with(&mut Meter::new(keys.len()), (p, &kems, &keys), (Seeds::Run(1), 0), (&change, &mut lie))
}

fn shares(ends: Ends) -> Vec<Share> {
    ends.unwrap().into_iter().map(|x| x.ok().unwrap()).collect()
}

fn refused(ends: &Ends, why: Abort) -> bool {
    matches!(ends, Err(Fail::Party(_, Silence::Aborted(x))) if *x == why)
}

/// The slots from the points of the holders from first on, as many as the degree asks.
fn slots<B: Base>(p: &Profile, all: &[&Planes<B>], first: usize, degree: usize) -> Planes<B> {
    let nodes: Vec<_> = (first..first + degree + 1).map(|j| p.terms.point::<B>(j)).collect();
    let at: Vec<_> = (0..p.terms.slots).map(|s| p.terms.slot::<B>(s)).collect();
    let mut known = Planes::<B>::new(nodes.len() * all[0].planes, all[0].count);
    known.data = all[first..first + degree + 1].iter().flat_map(|x| x.data.clone()).collect();
    points::expand::<B>(&points::lagrange::<B>(&nodes, &at), nodes.len()).times(&known)
}

/// What open gives for absent holders, from single wires: it reads all n - f panels, with s_1 for the turns.
fn open_single(p: &Profile, shares: &[Share]) -> (Vec<i64>, bool) {
    let (all, f, mut good, mut key) = (shares.iter().map(Share::points), p.terms.f, true, Vec::new());
    for first in 0..p.terms.n - f {
        let ring = slots::<Small>(p, &all.clone().map(|s| &s.ring).collect::<Vec<_>>(), first, f);
        let lane = |i: usize| {
            let term =
                |c: usize| points::lane_out::<Small>(i % 4)[c].wrapping_mul(ring.plane(c)[i / 4] as u64);
            (0..8).map(term).fold(0, u64::wrapping_add) as i64
        };
        let before = std::mem::replace(&mut key, (0..BOTH).map(|i| lane(i) << 47 >> 47).collect());
        good &= first == 0 || before == key;
        let gamma = slots::<Wide>(p, &all.clone().map(|s| &s.gamma).collect::<Vec<_>>(), first, f);
        good &= gamma.plane(0).iter().map(|x| *x as i64).eq(dealer::correlation(&key));
        let long = slots::<Q>(p, &all.clone().map(|s| &s.turns).collect::<Vec<_>>(), first, f);
        good &= (0..PLACES[0]).all(|i| long.plane(0)[i] == mldsa::ring::from_signed(key[i] as i32));
    }
    (key, good)
}

/// The key modulo 2^17, and whether Gamma and the turns fit it on two panels, if no holder may be absent.
fn open(shares: &[Share]) -> (Vec<i64>, bool) {
    let p = *shares[0].group().profile();
    if p.absent {
        return open_single(&p, shares);
    }
    let (d, each, mut good, mut key) = (p.terms.degree(), p.bundles(), true, Vec::new());
    for first in [0, p.terms.n - d - 1] {
        let ring = slots::<Small>(&p, &shares.iter().map(|s| &s.points().ring).collect::<Vec<_>>(), first, d);
        key = ring.plane(0).iter().map(|x| ((*x as i32) << 15 >> 15) as i64).collect();
        let want = |c: usize, i: usize| if c.is_multiple_of(8) { key[i] as u32 } else { 0 };
        good &= (0..ring.planes * BOTH).all(|k| (ring.data[k] ^ want(k / BOTH, k % BOTH)) & 0x1ffff == 0);
        let gamma = slots::<Wide>(
            &p,
            &shares.iter().map(|s| &s.points().gamma).collect::<Vec<_>>(),
            first,
            p.terms.f,
        );
        good &= gamma.plane(0).iter().map(|x| *x as i64).eq(dealer::correlation(&key));
        let turns = slots::<Q>(&p, &shares.iter().map(|s| &s.points().turns).collect::<Vec<_>>(), first, d);
        for (s, lane) in (0..p.terms.slots * PLACES[0]).map(|k| (k / PLACES[0], k % PLACES[0])) {
            let (turn, at) = (lane / each, p.turns() * (lane % each) + s);
            let x = if s >= p.turns() {
                0
            } else if at % 256 < turn {
                -key[at + 256 - turn]
            } else {
                key[at - turn]
            };
            good &= turns.plane(s)[lane] == mldsa::ring::from_signed(x as i32);
        }
    }
    (key, good)
}

fn a_generated_key_is_short_uniform_and_tested_at_its_edges(p: &Profile) {
    let (key, good) = open(&shares(run(p, |_, _| {}, |_, _| {})));
    assert!(good && (-4..=4).all(|x| key.iter().filter(|y| **y == x).count().abs_diff(313) < 80));
    assert!(key.iter().all(|x| x.abs() <= 4));
    let gamma = dealer::correlation(&key);
    let edge = [gamma[0] as u64, gamma[1..].iter().map(|x| (x * x) as u64).sum()];
    assert!(run(p, |_, k| k.leave_out(0, edge), |_, _| {}).is_ok());
    for caps in [[edge[0] - 1, edge[1]], [edge[0], edge[1] - 1]] {
        assert!(refused(&run(p, |_, k| k.leave_out(0, caps), |_, _| {}), Abort::Test));
    }
}

#[test]
fn a_refused_key_counts_toward_the_key_that_follows() {
    let p = Profile::row(5, 7, 2).unwrap();
    let count = |caps: [u64; 2]| {
        let mut m = Meter::new(7);
        common::made_with(&mut m, &p, Seeds::Run(3), &|_, k| k.leave_out(0, caps));
        let x = m.of(Phase::Keygen);
        (x.begun, x.rounds, x.sent[0])
    };
    let (once, twice) = (count(CAPS), count([0; 2]));
    assert!(twice.0 == 1 && twice.1 > once.1 + 40 && 10 * twice.2 > 19 * once.2, "{once:?} {twice:?}");
}

fn moved(masks: &mut [Data]) {
    if let Data::Q(r) = &mut masks[2] {
        Q::put(&mut r.data, 0, 1);
    }
}

/// The last mask of a test differs between the rings.
fn late(masks: &mut [Data]) {
    if let Data::Q(m) = &mut masks[6] {
        Q::put(&mut m.data, 11, 1);
    }
}

/// The sums whose masks holder 0 deals wrap modulo 2^64, and its masks modulo q follow the wrap.
fn wrapped(masks: &mut [Data]) {
    if let [_, Data::Wide(m), .., Data::Q(long)] = masks {
        m.data.fill(u64::MAX);
        long.data.fill(mldsa::Q - 1);
    }
}

fn masks_that_differ_between_the_rings_are_refused(p: &Profile) {
    // The cheater is the first dealer of the lane that it changes.
    let cheat = |rules, lane, change: fn(&mut [Data])| {
        let cheater = (0..p.terms.n).find(|j| deals(&p.terms, 1, lane, *j)).unwrap();
        let all = move |j, k: &mut Keygen| {
            k.leave_out(rules, CAPS);
            if j == cheater {
                k.cheat(change);
            }
        };
        run(p, all, |_, _| {})
    };
    assert!(refused(&cheat(0, 0, moved), Abort::Test) && refused(&cheat(0, 11, late), Abort::Test));
    assert!(!open(&shares(cheat(rule::TIE, 0, moved))).1 && open(&shares(cheat(0, 0, wrapped))).1);
}

fn a_changed_list_or_request_is_refused(p: &Profile) {
    let mut sizes = Vec::new();
    shares(run(p, |_, _| {}, |_, replies| sizes.push(replies[0].len())));
    let (last, second) = (sizes.len() - 1, sizes.iter().rposition(|x| *x > 50_000).unwrap());
    for round in [second, last - 2, last - 1] {
        assert!(refused(
            &run(p, |_, _| {}, |r, x| x[3].iter_mut().take((r == round) as usize).for_each(|b| *b ^= 1)),
            Abort::Test
        ));
    }
    let ends =
        run(p, |_, _| {}, |r, x| x[3].iter_mut().take((r == last) as usize).for_each(|b| *b ^= 1)).unwrap();
    assert!(ends.iter().enumerate().all(|(j, end)| end.is_ok() == (j != 3)));
    let body = sizes[second] - p.terms.n * 64 - 1;
    assert!(refused(
        &run(
            p,
            |_, _| {},
            |r, x| x[3].iter_mut().skip(body).take((r == second) as usize).for_each(|b| *b ^= 1)
        ),
        Abort::Order
    ));
}

fn other_profiles_holders_and_keys_are_refused(p: &Profile) {
    let (p, (keys, kems)) = (*p, named(keys::deal(&p.terms, &[5; 64])));
    let new = |p: &Profile, kems: &[Vec<u8>]| Keygen::new(p, kems, &keys[0], &[1; 64]);
    let (mut turned, mut short, mut cut) = (kems.clone(), kems.clone(), kems.clone());
    turned.swap(1, 2);
    short.pop();
    cut[1].pop();
    assert!(new(&Profile::row(17, 25, 8).unwrap(), &kems).is_err());
    for other in [turned, short, cut, vec![keys[0].holders().to_vec()], vec![]] {
        assert_eq!(new(&p, &other).err(), Some(Abort::Order));
    }
    let other = keys::deal(&p.terms, &[6; 64]).swap_remove(0).renamed(keys[0].name());
    assert_eq!(new(&p, &kems).unwrap().0.step(&other, &[], &[2; 64]), Err(Abort::Order));
    let (mut party, _) = new(&p, &kems).unwrap();
    assert_eq!(party.step(&keys[0], &[], &[2; 64]), Err(Abort::Malformed));
    assert_eq!(party.step(&keys[0], &[], &[2; 64]), Err(Abort::Order));
}

/// A constant source ends the run before a message on secrets leaves, and so do zeros.
#[test]
fn the_first_step_takes_other_bytes_than_the_start() {
    let p = Profile::row(5, 7, 2).unwrap();
    let (keys, kems) = named(keys::deal(&p.terms, &[5; 64]));
    for (first, then, why) in
        [(1, 2, None), (1, 1, Some(Abort::Used)), (0, 2, Some(Abort::Order)), (1, 0, Some(Abort::Order))]
    {
        let start = |k| Keygen::new(&p, &kems, k, &[first; 64]).unwrap();
        let (mut all, salts): (Vec<_>, Vec<_>) = keys.iter().map(start).unzip();
        let request = Host::new(&p, &keys[0].name()).unwrap().round(&salts).unwrap();
        assert_eq!(all[0].step(&keys[0], &request[0], &[then; 64]).err(), why);
        assert!(why.is_none() || all[0].step(&keys[0], &request[0], &[3; 64]) == Err(Abort::Order));
    }
}

fn a_first_request_has_no_body_and_the_end_tests_keys_and_tr(p: &Profile) {
    let n = p.terms.n;
    let body = |b: &mut Vec<u8>| *b = Request { body: vec![0], ..Request::decode(b, n).unwrap() }.encode();
    assert!(refused(&run(p, |_, _| {}, |r, x| x.iter_mut().filter(|_| r == 0).for_each(body)), Abort::Order));
    let ((keys, kems), tr) =
        (named(keys::deal(&p.terms, &[5; 64])), [*shares(run(p, |_, _| {}, |_, _| {}))[0].group().tr()]);
    let other = named(keys::deal(&p.terms, &[6; 64])).0.swap_remove(0).renamed(keys[0].name());
    let last =
        |j: usize| (if j == 0 { &other } else { &keys[j] }, if j == 1 { &tr[..] } else { &[[0; 64]][..] });
    let play = (&(|_, _: &mut Keygen| {}) as _, &mut (|_, _: &mut Vec<Vec<u8>>| {}) as _);
    let ends = generate_to(&mut Meter::new(n), (p, &kems, &keys), (Seeds::Run(1), 0), play, &last).unwrap();
    let why: Vec<_> = ends.into_iter().map(|end| end.err()).collect();
    assert_eq!(why[..2], [Some(Silence::Aborted(Abort::Order)), Some(Silence::Aborted(Abort::Used))]);
    assert!(why[2..].iter().all(Option::is_none));
}
