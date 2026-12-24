//! Slips and faults at the dealer and at the stores of keys on small groups (specs/glaze-groups.md, section 6, and
//! proofs/glaze-groups.md, section 7). The crates deal, check all rests, load and sign on row 148, at 7 of 10, but the
//! play on repeated bytes deals with no check and on row 140 too. Six parties cheat. The plays seal with ML-KEM-1024
//! and bring hosts of their own. Blocks hold one attempt, and a dealer draws coins that pass. The line on a seed takes
//! the ideal offsets of groups_seeds.rs. Plays that name a variant gain nothing as built.
#![cfg(feature = "groups")]
use attacks_glaze::groups::{Held, World, at_zero, both, each, key, keys_with, set_of};
use attacks_glaze::joined::{Int, P, centred, power};
use attacks_glaze::report;
use glaze::draw::Draw;
use glaze_groups::sets;
use glaze_groups::store::Store;
use std::collections::BTreeSet;

const CHEATERS: [usize; 6] = [2, 4, 6, 7, 8, 9];
const NOTHING: [Int; 7] = [[0; 256]; 7];

fn world() -> World {
    (1..5).find_map(|bytes| World::deal(148, 5, bytes, true)).expect("a deal passes")
}

/// What three releases of the honest parties 0 and 1 give under a guess of their pair key. The denominators are 3, 5, 7.
fn under_pair_key(w: &World, held: &[Held], guess: [u8; 32]) -> &'static str {
    let (tables, with) = (w.tables(), |j: usize| [keys_with(held, j), vec![(1 - j, guess)]].concat());
    let look = |u: usize| {
        let set = set_of(&[0, 1], &CHEATERS, &[u]);
        let mut keys = w.keys(&tables, &set);
        // The cheaters 8 and 9 agree on one key between them.
        keys[6].pairs[8] = held[4].pairs[9];
        both(&w.releases(keys, 1, &format!("pair {u}"))[0], &set, held, [0, 1], [&with(0), &with(1)])
    };
    w.judged(key(&[look(2), look(4), look(6)], &w.group.public))
}

/// The test of the dealer's caller, on the values of one kind alone: each is equal at its holders, and all others of
/// this kind differ.
fn ends_agree(size: usize, value: impl Fn(usize, u32) -> [u8; 32]) -> &'static str {
    let (groups, first) = (sets::subsets(1023, size), |g: u32| value(g.trailing_zeros() as usize, g));
    let alike = groups.iter().all(|&g| sets::members(g).iter().all(|&i| value(i, g) == first(g)));
    let apart = groups.iter().map(|&g| first(g)).collect::<BTreeSet<_>>().len() == groups.len();
    if alike && apart { "passes" } else { "refuses" }
}

#[test]
fn a_leaked_pair_key() {
    let w = world();
    report(
        "7 of 10, the pair key, three releases",
        under_pair_key(&w, &w.read(&CHEATERS), w.read(&[0])[0].pairs[1]),
        "a forgery",
    );
}

/// variants/groups-field-slip.toml: the key of party 9 toward 8 is that of 0 and 1, and its seed for {7, 8, 9} that of
/// {0, 1, 3}.
#[test]
fn a_field_of_a_store() {
    let w = world();
    let (held, all, loaded) = (w.read(&CHEATERS), w.read(&Vec::from_iter(0..10)), w.load(9));
    let (table, sets) =
        (loaded.drawn().expect("a table"), sets::subsets(1023, 7).into_iter().filter(|s| s >> 9 == 1));
    let formed = sets.filter(|&s| table.key(148, &sets::members(s)).is_ok()).count();
    report("deal, check and ten loads pass; keys of party 9", &format!("{formed} of 84"), "84 of 84");
    let pair = |i: usize, g: u32| all[i].pairs[(g ^ 1 << i).trailing_zeros() as usize];
    let seed = |i: usize, g: u32| all[i].seeds.shared[sets::rank(1023 ^ 1 << i, g ^ 1 << i)];
    report("the caller's test on pair keys", ends_agree(2, pair), "passes");
    report("the caller's test on seeds", ends_agree(3, seed), "passes");
    report(
        "its key toward 8 tried on 0 and 1, three releases",
        under_pair_key(&w, &held, held[5].pairs[8]),
        "no forgery",
    );
    let leak = w.root_of(0b1011, held[5].seeds.shared.last().expect("a seed"));
    let s1 = w.estimate(&w.offsets(), &held, &leak, &[]).0;
    report("its last seed tried on {0, 1, 3}, beside ideal offsets", w.judged(Some(s1)), "no forgery");
}

fn pad(bytes: &mut [u8], secret: &[u8]) {
    let mut stream = vec![0; bytes.len()];
    Draw::new("attacks-glaze/seal", &[secret]).fill(&mut stream);
    bytes.iter_mut().zip(stream).for_each(|(x, y)| *x ^= y);
}

#[test]
fn a_store_sealed_under_another_key() {
    let (w, set) = (world(), kem::Set::MlKem1024);
    let seed = |i: usize| harness::seed::fixed::<64>("attacks-glaze/holder", i as u64);
    for (play, holder, expected) in [("its own key", 0, "no load"), ("the key of party 2", 2, "a forgery")] {
        let (ct, secret) =
            kem::encapsulate(set, &kem::public_key(set, &seed(holder)), &[3; 32]).expect("a key");
        let mut parcel = w.stores[0].write().to_vec();
        pad(&mut parcel, &secret[..]);
        // Party 2 reads the parcel for party 0 on the wire and opens it with its own key.
        pad(&mut parcel, &kem::decapsulate(set, &seed(2), &ct).expect("a secret")[..]);
        let outcome = Store::read(w.stores[2].record(), 0, &parcel).map_or("no load", |mut store| {
            let (mut held, b) = (w.read(&CHEATERS), store.body());
            let (pairs, share) = (b.pairs.clone(), b.share.iter().map(|x| x.map(i64::from)).collect());
            let seeds =
                glaze_groups::copies::Seeds { own: b.seeds.own.clone(), shared: b.seeds.shared.clone() };
            held.push(Held { id: 0, pairs, seeds, share });
            w.judged(Some(at_zero(&held)))
        });
        report(&format!("store 0 sealed under {play}"), outcome, expected);
    }
}

/// Weights on the shares that give the coefficient of the first term, if f is a combination of these terms. A term is
/// a sum of powers.
fn pick(held: &[Held], terms: &[&[i64]]) -> Vec<i64> {
    let value = |term: &[i64], h: &Held| term.iter().map(|&e| power(h.id as i64 + 1, e, P)).sum::<i64>() % P;
    let line = |(e, term): (usize, &&[i64])| {
        held.iter().map(|h| value(term, h)).chain([i64::from(e == 0)]).collect()
    };
    let mut a: Vec<Vec<i64>> = terms.iter().enumerate().map(line).collect();
    for k in 0..a.len() {
        let pivot = (k..a.len()).find(|&r| a[r][k] != 0).expect("full rank");
        a.swap(k, pivot);
        let top: Vec<i64> = a[k].iter().map(|x| x * power(a[k][k], P - 2, P) % P).collect();
        for r in 0..a.len() {
            let f = a[r][k];
            a[r] = if r == k {
                top.clone()
            } else {
                a[r].iter().zip(&top).map(|(x, y)| (x - f * y).rem_euclid(P)).collect()
            };
        }
    }
    a.iter().map(|row| row[held.len()]).collect()
}

/// This coefficient, once the known coefficient of degree d is taken out of the shares.
fn solve(held: &[Held], terms: &[&[i64]], d: i64, known: &[Int]) -> Vec<Int> {
    let w = pick(held, terms);
    let rest = |h: &Held, j: usize, c: usize| {
        (h.share[j][c] - known[j][c] * power(h.id as i64 + 1, d, P)).rem_euclid(P)
    };
    let sum = |j: usize, c: usize| held.iter().zip(&w).map(|(h, w)| rest(h, j, c) * w).sum::<i64>();
    (0..7).map(|j| std::array::from_fn(|c| centred(sum(j, c), P))).collect()
}

/// The powers 0 to 6, with d first or left out.
fn powers(d: i64, first: bool) -> Vec<[i64; 1]> {
    [d].into_iter().filter(|_| first).chain((0..7).filter(|&e| e != d)).map(|e| [e]).collect()
}

fn terms(list: &[[i64; 1]]) -> Vec<&[i64]> {
    list.iter().map(|x| &x[..]).collect()
}

#[test]
fn one_kept_coefficient() {
    let w = world();
    let (held, all) = (w.read(&CHEATERS), w.read(&Vec::from_iter(0..7)));
    for d in [1, 3, 6] {
        // The play forms the coefficient from seven shares and hands out nothing else.
        let kept = solve(&all, &terms(&powers(d, true)), 0, &NOTHING);
        for (play, value, expected) in
            [("zero", &NOTHING[..], "no forgery"), ("the true value", &kept, "a forgery")]
        {
            let s1 = solve(&held, &terms(&powers(d, false)), d, value);
            report(
                &format!("six shares and {play} for the coefficient of degree {d}"),
                w.judged(Some(s1)),
                expected,
            );
        }
    }
}

/// variants/groups-middle-zero.toml, groups-middle-repeats.toml and groups-top-thin.toml.
#[test]
fn faults_that_step_5_passes() {
    let w = world();
    let (held, truth) = (w.read(&CHEATERS), w.truth());
    let zero = solve(&held, &terms(&powers(3, false)), 3, &NOTHING);
    report("six shares, read with no term of degree 3", w.judged(Some(zero)), "no forgery");
    let twice = solve(&held, &[&[0], &[1], &[2], &[3, 4], &[5], &[6]], 0, &NOTHING);
    report(
        "six shares, read with one coefficient for the degrees 3 and 4",
        w.judged(Some(twice)),
        "no forgery",
    );
    let right =
        at_zero(&held).as_flattened().iter().zip(truth.as_flattened()).filter(|(a, b)| a == b).count();
    report(
        "six shares, read at degree 5",
        &format!("{right} of 1792 entries of s_1"),
        "0 of 1792 entries of s_1",
    );
}

/// variants/groups-dealer-key.toml.
#[test]
fn repeated_bytes_at_the_dealer() {
    let deal = |row: u8, name: u8| World::deal(row, name, 6, false).expect("a deal");
    let (one, list, order, all) = (deal(148, 5), deal(140, 7), deal(148, 8), Vec::from_iter(0..10));
    let (a, b) = (one.read(&all), list.read(&all));
    let seeds = (0..10).filter(|&i| a[i].seeds.own == b[i].seeds.own).count();
    let pairs = (0..10).map(|i| (0..i).filter(|&j| a[i].pairs[j] == b[i].pairs[j]).count()).sum::<usize>();
    let steps = [&one, &list].map(|w| w.class().steps(1)[0]);
    let outcome = format!(
        "{seeds} of 10 own seeds, at the variances {steps:?} in squared steps of 2^-5, and {pairs} of 45 pair keys"
    );
    report(
        "a second list, equal",
        &outcome,
        "0 of 10 own seeds, at the variances [9925, 9293] in squared steps of 2^-5, and 0 of 45 pair keys",
    );
    let (s, t) = (one.truth(), list.truth());
    let shows = (0..1792).all(|x| {
        centred(a[2].share[x / 256][x % 256] - b[2].share[x / 256][x % 256], P)
            == s[x / 256][x % 256] - t[x / 256][x % 256]
    });
    report("one party's two shares differ as the two keys do", &shows.to_string(), "false");
    // The same names in another order: six cheaters hold the places 0 to 5 in one deal and 1 to 6 in the other.
    let held: Vec<Held> = one.read(&[0, 1, 2, 3, 4, 5]).into_iter().chain(order.read(&[6])).collect();
    report("a second order of the holders", one.judged(Some(at_zero(&held))), "no forgery");
}

/// variants/groups-own-key.toml.
#[test]
fn the_own_key_from_the_keys_of_one_set() {
    let w = world();
    let (held, set) = (w.read(&CHEATERS), set_of(&[0], &CHEATERS, &[]));
    let toward = |j: usize| held.iter().find(|h| h.id == j).map_or([0; 32], |h| h.pairs[0]);
    let (kid, joined) = (w.stores[2].record().kid(), Vec::from_iter((1..10).flat_map(toward)));
    let guess = Draw::new("glaze-groups/own", &[&kid, &[0, 0], &joined]).key();
    let own = w.stores[0].drawn().expect("a table").key(148, &set).expect("a key").pairs[0];
    report("the six other signers form the own key", &(guess == own).to_string(), "false");
}

#[test]
fn blind_writes_under_repeated_loads() {
    let w = world();
    let (record, plain, truth) =
        (w.stores[0].record(), w.stores[0].write().to_vec(), w.read(&[0])[0].pairs[1]);
    let tag = |bytes: &[u8]| Draw::new("attacks-glaze/host-tag", &[b"the key of the host", bytes]).key();
    for (host, tagged, hidden, stops, expected) in [
        ("no more than the tag of the store", false, false, false, "the pair key"),
        ("a keyed tag", true, false, false, "the pair key"),
        ("a keyed tag on encrypted bytes", true, true, false, "another value"),
        ("a keyed tag and a stop at the first failure", true, false, true, "another value"),
    ] {
        let mut disk = plain.clone();
        if hidden {
            pad(&mut disk, b"another key of the host");
        }
        let (kept, mut stopped) = (tag(&disk), false);
        let mut load = |disk: &[u8]| {
            let mut bytes = disk.to_vec();
            if hidden {
                pad(&mut bytes, b"another key of the host");
            }
            let passes = !stopped && (!tagged || tag(disk) == kept) && Store::read(record, 0, &bytes).is_ok();
            stopped = stops && !passes;
            passes
        };
        // The writer cannot read the disk. It writes each value over a byte until a load passes.
        let found: [u8; 32] = std::array::from_fn(|at| {
            let tried = (0..=255).find(|&value| {
                disk[at] = value;
                load(&disk)
            });
            tried.unwrap_or(0)
        });
        let outcome = if found == truth { "the pair key" } else { "another value" };
        report(&format!("a host with {host}"), outcome, expected);
    }
}

/// variants/groups-aimed-fault.toml: on a thread that is named by a number, the bit with this number in the second
/// forming of the share is stuck at zero. A party loads a sound copy after each refusal. The play keeps its table in
/// place of this load, since the fault changes neither store nor table.
#[test]
#[ignore = "35,840 calls of Keys; tools/variants.py runs it"]
fn an_aimed_fault_in_keys() {
    let w = world();
    let (set, table) = (set_of(&[0], &CHEATERS, &[]), w.stores[0].drawn().expect("a table"));
    let refused = |at: usize| {
        let thread = std::thread::Builder::new().name(at.to_string()).stack_size(1 << 21);
        std::thread::scope(|s| {
            thread.spawn_scoped(s, || table.key(148, &set).is_err()).expect("a thread").join()
        })
    };
    let value =
        |x: usize| (0..20).map(|b| i64::from(refused(20 * x + b).expect("a verdict")) << b).sum::<i64>();
    let read = each(&Vec::from_iter(0..8), |part| Vec::from_iter((224 * part..224 * (part + 1)).map(value)))
        .concat();
    // Twenty bits name a centred residue. It is D times the weighted share, and the cheaters add their own.
    let (scale, tables) = (power(12, P - 2, P), w.tables());
    let own: Vec<_> = CHEATERS.iter().map(|&i| tables[i].key(148, &set).expect("a key")).collect();
    let sum =
        |x: usize| centred(read[x], 1 << 20) + own.iter().map(|k| k.share[x / 256][x % 256]).sum::<i64>();
    let s1 = (0..7).map(|j| std::array::from_fn(|c| centred(sum(256 * j + c) * scale, P))).collect();
    report("the verdicts of 35,840 calls", w.judged(Some(s1)), "no forgery");
}
