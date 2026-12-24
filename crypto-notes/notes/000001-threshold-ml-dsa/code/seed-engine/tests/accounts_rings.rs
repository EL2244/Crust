//! Accounts, fits and sketches in the rings over 2^n and the large prime.
mod common;

use common::firm::{End, Moves, terms};
use common::ran::{KID, Said, World};
use common::rings_firm::Star;
use mldsa::keccak::Stream;
use seed_engine::firm::account::{self, Record, Sheet};
use seed_engine::firm::claims::Tag;
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::spot::Signed;
use seed_engine::firm::{Data, Lam, certificate, crew, fit, rule, sketch};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Terms};
use seed_engine::large::{self, Six};
use seed_engine::program::{Ring, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, gr, hash};

fn word(s: &mut Stream) -> u64 {
    let mut b = [0; 8];
    s.squeeze(&mut b);
    u64::from_le_bytes(b)
}

/// The points of count random polynomials of degree f at all holders.
fn shared(t: &Terms, ring: Ring, count: usize, s: &mut Stream) -> Vec<Data> {
    let (e, panel) = (t.small(), (1 << (t.f + 1)) - 1);
    let mut draw = |_| match ring {
        Ring::Z(n) => Data::Wide((0..e.m * count).map(|_| word(s) & gr::mask(n)).collect()),
        Ring::L(n) => Data::L((0..count).map(|_| Lam::draw(s, n)).collect()),
        Ring::Large => Data::Wide((0..count).map(|_| large::draw(s)).collect()),
        Ring::K => Data::K((0..count).map(|_| K::draw(s)).collect()),
        _ => Data::Large((0..count).map(|_| Six::draw(s)).collect()),
    };
    let first: Vec<_> = (0..=t.f).map(&mut draw).collect();
    (0..t.n).map(|j| fit::read(t, ring, count, panel, &first, fit::At::Holder(j))).collect()
}

fn bend(x: &mut Data, bit: usize) {
    match x {
        Data::Wide(x) => x[1] ^= 1 << bit,
        Data::L(x) => x[0].0[77] ^= 1 << bit,
        Data::Large(x) => x[0].0[3] ^= 1 << bit,
        Data::K(x) => x[0].0[1] ^= 1 << bit,
        _ => unreachable!(),
    }
}

#[test]
fn false_points_are_found_in_each_bit() {
    let (t, mut s) = (terms(3), hash::oracle("test", &[b"fit"]));
    for ring in [Ring::Z(16), Ring::Z(1), Ring::L(17), Ring::L(22), Ring::Large, Ring::Large6] {
        let top = if let Ring::Z(n) | Ring::L(n) = ring { n - 1 } else { 20 };
        for (silent, liars, joint) in [
            (0, 0b1011, false),
            (0, 0b0111, false),
            (0b100, 0b1000000001, true),
            (0b111, 0, false),
            (0b11, 0b11100, true),
        ] {
            let (mut all, other) = (shared(&t, ring, 2, &mut s), shared(&t, ring, 2, &mut s));
            let holders: Set = 1023 & !silent;
            for (j, x) in other.into_iter().enumerate().filter(|x| (liars >> x.0) & 1 == 1) {
                if joint {
                    all[j] = x;
                } else {
                    bend(&mut all[j], [top, 0, top / 2, top][j % 4]);
                }
            }
            let points: Vec<_> =
                all.into_iter().enumerate().filter(|x| (holders >> x.0) & 1 == 1).map(|x| x.1).collect();
            let want = holders & !liars;
            assert_eq!(fit::agree(&t, ring, 2, holders, &points), (want.count_ones() > 6).then_some(want));
        }
    }
}

type Rows<'a> = &'a dyn Fn(&mut Sheet, Option<usize>);

/// The account of holder j, where rows fills the sheet of a holder or the shadow. It gives the named holders.
fn account(w: &mut World, j: usize, rows: Rows, (own, others): (u64, u64)) -> Result<(Set, Vec<u8>), Abort> {
    let t = w.keys[0].terms;
    fn sheet(t: &Terms, j: usize, keys: Option<&Keys>, rows: Rows, rules: u64) -> Sheet {
        let mut out = Sheet::new(t, j, keys).without(rules, None);
        rows(&mut out, keys.map(|k| k.me));
        out
    }
    let (a, b) = (sheet(&t, j, Some(&w.keys[j]), rows, own), sheet(&t, j, None, rows, others));
    let message = account::prove(&mut w.signers[j], &w.keys[j], &KID, b"rows", a, b)?;
    let held =
        account::summarize(&w.roster, &KID, b"rows", sheet(&t, j, None, rows, others), &message).unwrap();
    let answer = |l: usize| {
        let mine = sheet(&t, j, Some(&w.keys[l]), rows, others);
        (l, account::answer(&w.roster, &w.keys[l], &KID, b"rows", &held.tail, mine).unwrap())
    };
    let all: Vec<_> = (0..t.n).filter(|&l| l != j).map(answer).collect();
    let (end, tail) = (account::decide(&t, &held, &all), &held.tail);
    let seal = |(by, values): &(usize, Vec<u8>)| Signed {
        by: *by,
        values: values.clone(),
        signature: certificate::sign_value(&mut w.signers[*by], &KID, &held.summary, &held.rings, values),
    };
    let signed: Vec<_> = all.iter().map(seal).collect();
    let paper = certificate::of_account(j, &held.summary, &tail[tail.len() - 4627..], &held.rings, &signed);
    Ok((if end.cleared.is_some() { end.named } else { Set::MAX }, paper))
}

fn zero(ring: Ring, count: usize) -> Data {
    match ring {
        Ring::K => Data::K(vec![K::ZERO; count]),
        _ => Data::Large(vec![Six::default(); count]),
    }
}

/// Minus the value of a row at a holder.
fn less(ring: Ring, x: &Data, y: &Data, z: &Data) -> Data {
    match (ring, z) {
        (Ring::K, Data::K(z)) => {
            Data::K(vec![(0..x.k().len()).fold(z[0], |s, i| s.plus(&x.k()[i].times(&y.k()[i])))])
        }
        _ => {
            let term = |s: Six, i: usize| s.plus(&x.large()[i].times(&y.large()[i]));
            Data::Large(vec![Six::default().minus(&(0..x.large().len()).fold(z.large()[0], term))])
        }
    }
}

#[test]
fn a_row_with_products_clears_a_true_prover_and_names_a_false_one() {
    for f in [1, 2] {
        let (t, mut s) = (terms(f), hash::oracle("test", &[b"rows"]));
        let mut w = World::new(&t);
        for (ring, count) in [(Ring::K, 30), (Ring::K, 70), (Ring::Large6, 0), (Ring::Large6, 5)] {
            let [x, y, z] = [count, count, 1].map(|c| shared(&t, ring, c, &mut s));
            for lie in [false, true] {
                let mut claim = less(ring, &x[1], &y[1], &z[1]);
                if lie {
                    bend(&mut claim, 2);
                }
                let rows = |sheet: &mut Sheet, at: Option<usize>| match at {
                    Some(l) => sheet.row(ring, &x[l], &y[l], &z[l]).unwrap(),
                    None => sheet.row(ring, &zero(ring, count), &zero(ring, count), &claim).unwrap(),
                };
                let (named, paper) = account(&mut w, 1, &rows, (rule::TRUE_ROWS, 0)).unwrap();
                assert_eq!(named, 2 * lie as Set, "{ring:?}");
                let judged = certificate::judge(&t, &w.keys[0].name, &w.roster, &paper);
                assert_eq!(judged, if lie { Ok(2) } else { Err(Abort::Test) });
                assert_eq!(account(&mut w, 1, &rows, (0, 0)).is_ok(), !lie);
            }
        }
    }
}

#[test]
fn all_rings_stand_in_one_account() {
    let (t, mut s) = (terms(1), hash::oracle("test", &[b"all"]));
    let (mut w, rings) = (World::new(&t), [Ring::K, Ring::Large6]);
    let wires = rings.map(|ring| [3, 3, 1].map(|c| shared(&t, ring, c, &mut s)));
    let [small, whole, plain] =
        [(Ring::Z(16), 3), (Ring::L(22), 1), (Ring::Large, 4)].map(|x| shared(&t, x.0, x.1, &mut s));
    for lie in 0..6 {
        let rows = |sheet: &mut Sheet, at: Option<usize>| {
            for (i, (ring, [x, y, z])) in rings.iter().zip(&wires).enumerate() {
                let mut claim = less(*ring, &x[0], &y[0], &z[0]);
                if lie == i {
                    bend(&mut claim, 3);
                }
                match at {
                    Some(l) => sheet.row(*ring, &x[l], &y[l], &z[l]).unwrap(),
                    None => sheet.row(*ring, &zero(*ring, 3), &zero(*ring, 3), &claim).unwrap(),
                }
            }
            let claims: Vec<_> =
                small[0].wide().iter().map(|x| ((lie == 2) as u64).wrapping_sub(*x)).collect();
            sheet.plain_in(16, 17, 3, at.map_or(&claims[..], |l| small[l].wide())).unwrap();
            let mut claim = Data::L(vec![Lam::ZERO.minus(&whole[0].l()[0], 22)]);
            (lie == 3).then(|| bend(&mut claim, 21));
            sheet.plain(Ring::L(22), 1, at.map_or(&claim, |l| &whole[l])).unwrap();
            let claims = plain[0].wide().iter().map(|&x| large::sub((lie == 4) as u64, x)).collect();
            sheet.plain(Ring::Large, 4, at.map_or(&Data::Wide(claims), |l| &plain[l])).unwrap();
        };
        assert_eq!(account(&mut w, 0, &rows, (rule::TRUE_ROWS, 0)).unwrap().0, (lie < 5) as Set);
    }
}

#[test]
fn a_point_of_a_smaller_ring_stands_times_its_power() {
    let (t, mut s) = (terms(2), hash::oracle("test", &[b"power"]));
    let mut w = World::new(&t);
    for (held, bits) in [(16, 17), (17, 17), (5, 22)] {
        let x = shared(&t, Ring::Z(held), 40, &mut s);
        for (lie, rules) in [(0, 0), (1 << (held - 1), 0), (0, rule::POWER)] {
            let mut claims: Vec<_> = x[2].wide().iter().map(|x| x.wrapping_neg()).collect();
            claims[45] = claims[45].wrapping_add(lie);
            let rows = |sheet: &mut Sheet, at: Option<usize>| {
                sheet.plain_in(held, bits, 40, at.map_or(&claims[..], |l| x[l].wide())).unwrap()
            };
            let named = account(&mut w, 2, &rows, (rules | rule::TRUE_ROWS, rules)).unwrap().0;
            // With no power the values of true holders show the carries of their points, and fit no polynomial.
            let want = if rules != 0 && held < bits { Set::MAX } else { 4 * (lie != 0) as Set };
            assert_eq!(named, want, "{held} {bits} {lie} {rules}");
        }
    }
    let mut sheet = Sheet::new(&t, 0, None);
    assert_eq!(sheet.plain_in(18, 17, 1, &[0; 4]), Err(Abort::Order));
    assert_eq!(sheet.plain_in(17, 17, 1, &[0; 4]), Ok(()));
    let (one, k) = (Data::L(vec![Lam::ZERO]), Data::K(vec![K::ZERO]));
    let none = Data::L(Vec::new());
    assert_eq!([&one, &none].map(|x| sheet.row(Ring::L(22), x, x, &one)), [Err(Abort::Order); 2]);
    assert!(sheet.row(Ring::K, &k, &k, &k).is_ok() && sheet.plain(Ring::L(17), 1, &one).is_err());
    let word =
        |ring, claim| Sheet::new(&t, 0, None).word(None, (&KID, 1, &KID), (127, &[ring], ring), Some(claim));
    assert!(word(Ring::K, &k).is_ok() && word(Ring::Large6, &zero(Ring::Large6, 1)) == Err(Abort::Order));
}

#[test]
fn the_key_of_a_pair_opens_on_two_signed_sketches() {
    let (t, mut s) = (terms(1), hash::oracle("test", &[b"sketch"]));
    let (mut w, on, pair) = (World::new(&t), [8; 64], 0b0110);
    let mask = shared(&t, Ring::Large6, 1, &mut s);
    let mut sign = |by: usize, tag, on: &[u8; 64], x: u8| {
        let values = vec![x; 37];
        Signed { by, signature: w.signers[by].sign(&KID, tag, on, &values), values }
    };
    let (a, b) = (sign(1, Tag::Sketch, &on, 1), sign(2, Tag::Sketch, &on, 2));
    let bad = [
        [a.clone(), sign(2, Tag::Sketch, &on, 1)],
        [a.clone(), sign(2, Tag::Claim, &on, 2)],
        [a.clone(), sign(2, Tag::Sketch, &[9; 64], 2)],
        [a.clone(), sign(3, Tag::Sketch, &on, 2)],
        [b.clone(), a.clone()],
    ];
    for claims in &bad {
        assert_eq!(sketch::point(&w.keys[0], &w.roster, pair, &on, claims), Err(Abort::Test));
    }
    let outside = sign(3, Tag::Sketch, &on, 2);
    let one = sketch::point_without(&w.keys[0], &w.roster, (pair, &on), &bad[1], rule::TWO_SIGNATURES);
    assert!(one.is_ok());
    let point = |j: usize| {
        let mut out = sketch::point(&w.keys[j], &w.roster, pair, &on, &[a.clone(), b.clone()]).unwrap();
        mask[j].large()[0].encode(&mut out);
        out
    };
    let mut all: Vec<_> = (0..4).map(point).collect();
    all[1][40] ^= 1;
    let opened = sketch::open(&t, Ring::Large6, 15, &all).unwrap();
    let layers = crew::layers(&w.keys[1], &KID);
    assert!(opened.off == 2 && crew::layer(&KID, pair, &opened.key) == layers[2]);
    assert!(layers[2] == crew::layers(&w.keys[2], &KID)[1] && layers[2] != layers[3]);
    assert_eq!(opened.mask.large(), fit::read(&t, Ring::Large6, 1, 15, &mask, fit::At::Slot(0)).large());
    let seal = |j: usize| Signed {
        by: j,
        values: all[j].clone(),
        signature: w.signers[j].sign(&KID, Tag::Point, &on, &all[j]),
    };
    let points: Vec<_> = members(15).into_iter().map(seal).collect();
    let mut paper = sketch::certificate(pair, &on, &a, &points);
    let judged = sketch::judge(&t, &w.roster, Ring::Large6, &paper).unwrap();
    assert!(judged.0 == pair && judged.1 == on && judged.2 == a && judged.3.key == opened.key);
    let swapped = [points[1].clone(), points[0].clone(), points[2].clone(), points[3].clone()];
    let turned = sketch::certificate(pair, &on, &a, &swapped);
    assert_eq!(sketch::judge(&t, &w.roster, Ring::Large6, &turned).err(), Some(Abort::Malformed));
    paper[80] ^= 1;
    assert_eq!(sketch::judge(&t, &w.roster, Ring::Large6, &paper).err(), Some(Abort::Test));
    // A signer outside the pair, and a set of three.
    for (pair, claim) in [(pair, &outside), (0b1110, &a)] {
        let paper = sketch::certificate(pair, &on, claim, &points);
        assert_eq!(sketch::judge(&t, &w.roster, Ring::Large6, &paper).err(), Some(Abort::Test));
    }
}

/// The accounts on the check of a run with stars. It gives the named and the late holders.
fn on_check(w: &mut World, star: &Star, end: &End, liar: usize) -> (Set, Set) {
    let (t, names, done) = (w.keys[0].terms, [common::firm::name(1).1], star.plan.last_tally().0);
    let fill = |mut m: Mirror, at: Option<usize>| {
        for (slot, c) in star.cells.iter().enumerate() {
            for k in 0..3 {
                let x = &star.points[at.unwrap_or(0)][slot][k];
                m.give_wide(c.0[k], if at.is_some() { x.clone() } else { vec![0; x.len()] });
            }
        }
        m
    };
    let record = Record::of_relay(&end.relay, done).unwrap();
    let World { keys, signers, roster, .. } = w;
    let sheet = |j: usize, at: Option<usize>, sent: Said, rules: u64| {
        let mut mirror = match sent {
            Said::Own(run) => fill(Mirror::of_run(run), None),
            Said::Kept(relay) => fill(Mirror::of_relay(relay), None),
            Said::Unread => fill(Mirror::holder(star.plan.clone()), at),
        };
        let own = at.map(|l| &keys[l]);
        let mut out = Sheet::new(&t, j, own).without(rules, None);
        out.check(own, &mut mirror, (&names, &record), &sent, star.check).unwrap();
        out
    };
    let (mut named, mut late) = (0, 0);
    for (i, &j) in end.ids.iter().enumerate() {
        let (rules, kept) = (if j == liar { rule::TRUE_ROWS } else { 0 }, Said::Kept(&end.relay));
        let shadow = sheet(j, None, if j == liar { kept } else { Said::Own(&end.runs[i]) }, 0);
        let Ok(message) = account::prove(
            &mut signers[j],
            &keys[j],
            &KID,
            b"u",
            sheet(j, Some(j), Said::Unread, rules),
            shadow,
        ) else {
            late |= 1 << j;
            continue;
        };
        let held = account::summarize(roster, &KID, b"u", sheet(j, None, kept, 0), &message).unwrap();
        let mut answer = |l| {
            (
                l,
                account::answer(roster, &keys[l], &KID, b"u", &held.tail, sheet(j, Some(l), Said::Unread, 0))
                    .unwrap(),
            )
        };
        let all: Vec<_> = (0..t.n).filter(|&l| l != j).map(&mut answer).collect();
        let end = account::decide(&t, &held, &all);
        named |= end.named | (end.cleared.is_none() as Set) << 31;
    }
    (named, late)
}

#[test]
fn a_lie_in_a_run_with_stars_names_its_sender() {
    for (f, online, groups) in [(1, 0b1111, 3), (1, 0b1101, 5), (2, 0b1111111, 1), (2, 0b1011111, 2)] {
        let mut w = World::new(&terms(f));
        let (star, liar) = (Star::new(&w.keys, online, 3 - f, groups), members(online)[1]);
        let commit = star.plan.last_tally().0;
        for (round, share) in (0..commit + 2).filter(|&r| r != commit).map(|r| (r, 1 + 2 * (r % 2))) {
            let mut lie = |step: usize, sent: &mut [Vec<u8>], runs: &mut [Run]| {
                if step + 1 == commit && round >= commit - 1 {
                    let (by, at) = (if round > commit { 0 } else { 1 }, sent[1].len() - 64);
                    sent[1][at..].copy_from_slice(&runs[1].bend_entry(100 * share, by));
                } else if step == round && round + 1 < commit {
                    let at = share * sent[1].len() / 4;
                    sent[1][at] ^= 16;
                }
            };
            let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut lie, lie: &mut |_, _, _| {} };
            let mut end = star.run(&w.keys, 1, moves);
            assert_eq!((end.fault, end.relay.passed()), (None, Some(round > commit)), "{f} {round}");
            end.runs.iter_mut().for_each(Run::close);
            let want = if round > commit { 0 } else { 1 << liar };
            assert_eq!(on_check(&mut w, &star, &end, liar), (want, 0), "{f} {online:b} {round} {share}");
        }
    }
}
