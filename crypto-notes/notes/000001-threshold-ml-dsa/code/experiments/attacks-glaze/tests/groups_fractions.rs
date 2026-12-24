//! Responses that show a small fraction of c s_1, on keys on small groups (specs/glaze-groups.md, section 6, and
//! proofs/glaze-groups.md, section 7). The crates deal, load and sign on row 141, at 17 of 25. Sixteen parties cheat,
//! and the coordinator picks the sets. Blocks hold one attempt, a dealer draws coins that pass, and the check runs only
//! on the rests that Keys forms. The parties are chosen so that the denominators 3, 5, 7, 9 and 11 occur, and the last
//! test counts how often they do. A count of releases is what this search uses, and no lower bound.
#![cfg(feature = "groups")]
use attacks_glaze::groups::{Held, Look, World, bare, both, fraction, key, keys_with, known, less, set_of};
use attacks_glaze::joined::Release;
use attacks_glaze::report;
use glaze_groups::shamir;
use glaze_groups::store::{Drawn, Store};
use glaze_joined::keys::Key;
use std::sync::OnceLock;

const CHEATERS: [usize; 16] = [2, 4, 6, 8, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24];

fn world() -> &'static World {
    static WORLD: OnceLock<World> = OnceLock::new();
    WORLD.get_or_init(|| World::deal(141, 5, 6, false).expect("a deal"))
}

fn keys(set: &[usize]) -> Vec<Key> {
    static TABLES: OnceLock<Vec<Drawn<'static>>> = OnceLock::new();
    world().keys(TABLES.get_or_init(|| world().tables()), set)
}

/// The honest parties 0 and 1 with all cheaters but u. For even u the denominator is u + 1.
fn beside(u: usize) -> Vec<usize> {
    set_of(&[0, 1], &CHEATERS, &[u])
}

/// One honest release in each of the sets with the denominators 9 and 11.
fn made() -> &'static [Release; 2] {
    static MADE: OnceLock<[Release; 2]> = OnceLock::new();
    MADE.get_or_init(|| {
        [8, 10].map(|u| world().releases(keys(&beside(u)), 1, &format!("pair {u}")).remove(0))
    })
}

/// What these releases give once the masks under these keys are taken off.
fn gain(held: &[Held], keys: [&[(usize, [u8; 32])]; 2]) -> &'static str {
    let look = |e: usize| both(&made()[e], &beside([8, 10][e]), held, [0, 1], keys);
    world().judged(key(&[look(0), look(1)], &world().group.public))
}

#[test]
#[ignore = "a minute; tools/variants.py runs it"]
fn a_leaked_pair_key() {
    let (held, leaked) = (world().read(&CHEATERS), world().read(&[0])[0].pairs[1]);
    let with = [0, 1].map(|j| [keys_with(&held, j), vec![(1 - j, leaked)]].concat());
    report("the pair key, two releases at 9 and 11", gain(&held, [&with[0], &with[1]]), "a forgery");
}

/// variants/groups-no-masks.toml. The cheaters take off the masks that they can form, or read the responses as they come.
#[test]
#[ignore = "a minute; tools/variants.py runs it"]
fn responses_with_no_pair_key() {
    let held = world().read(&CHEATERS);
    let own = gain(&held, [&keys_with(&held, 0), &keys_with(&held, 1)]);
    let outcome = if own == "a forgery" { own } else { gain(&held, [&[], &[]]) };
    report("honest releases that sign", &made().iter().filter(|r| r.signed).count().to_string(), "2");
    report("no pair key, two releases at 9 and 11", outcome, "no forgery");
}

/// The look at party 0, the only honest signer, on the guess that it answers under its weight in the set beside(u).
fn foreign(r: &Release, held: &[Held], u: usize) -> Look {
    let ((a, b), set) = (fraction(&beside(u), &CHEATERS, 0), set_of(&[0], &CHEATERS, &[]));
    let mut z = bare(r, &set, 0, &keys_with(held, 0));
    less(&mut z, &r.c, i64::from(shamir::weight(&beside(u), 0, 0)), &known(held, 0).0);
    Look { c: r.c, b, seen: vec![(a, z)] }
}

#[test]
#[ignore = "a minute; tools/variants.py runs it"]
fn a_share_under_the_weight_of_another_set() {
    let (w, set, out) = (world(), set_of(&[0], &CHEATERS, &[]), [2, 4, 6]);
    let (held, own) = (w.read(&CHEATERS), w.stores[0].drawn().expect("a table"));
    let sound = w.releases(keys(&set), 3, "own weight");
    let slip = |u: usize| {
        let mut keys = keys(&set);
        keys[0].share = own.key(141, &beside(u)).expect("a key").share.clone();
        w.releases(keys, 1, &format!("weight {u}")).remove(0)
    };
    let slipped = Vec::from(out.map(slip));
    for (play, made, expected) in [
        ("own weight", &sound, "3 of 3 sign; no forgery"),
        ("weight of another set", &slipped, "0 of 3 sign; a forgery"),
    ] {
        let looks = Vec::from_iter((0..3).map(|e| foreign(&made[e], &held, out[e])));
        let signed = made.iter().filter(|r| r.signed).count();
        let outcome = format!("{signed} of 3 sign; {}", w.judged(key(&looks, &w.group.public)));
        report(&format!("{play}, three releases at 3, 5 and 7"), &outcome, expected);
    }
}

#[test]
#[ignore = "a minute; tools/variants.py runs it"]
fn a_changed_share_under_a_true_tag() {
    // A slip writes 1 in each place of the share of party 0 and forms a true tag, and the cheaters know this. The mask
    // of parties 0 and 1 cancels in the sum of their responses, which holds the fraction of party 1 alone, under the
    // noise of two nonces.
    let (w, ones, plan) = (world(), vec![[1; 256]; 7], [(2, 1), (4, 1), (6, 2)]);
    let held = w.read(&CHEATERS);
    let mut changed = w.load(0);
    changed.body().share.fill([1; 256]);
    changed.retag();
    let changed = Store::read(changed.record(), 0, &changed.write()).expect("it loads");
    for (play, store, expected) in [
        ("true share", &w.stores[0], "4 of 4 sign; no forgery"),
        ("changed share", &changed, "0 of 4 sign; a forgery"),
    ] {
        let (mut looks, mut signed) = (Vec::new(), 0);
        for (u, count) in plan {
            let (set, mut keys) = (beside(u), keys(&beside(u)));
            keys[0] = store.drawn().expect("a table").key(141, &set).expect("a key");
            for r in w.releases(keys, count, &format!("{play} {u}")) {
                let (mut z, (a, b)) = (bare(&r, &set, 0, &keys_with(&held, 0)), fraction(&set, &CHEATERS, 1));
                let other = bare(&r, &set, 1, &keys_with(&held, 1));
                (0..1792).for_each(|x| z[x / 256][x % 256] += other[x / 256][x % 256]);
                less(&mut z, &r.c, i64::from(shamir::weight(&set, 0, 0)), &ones);
                less(&mut z, &r.c, i64::from(shamir::weight(&set, 1, 0)), &known(&held, 1).0);
                signed += usize::from(r.signed);
                looks.push(Look { c: r.c, b, seen: vec![(a, z)] });
            }
        }
        let outcome = format!("{signed} of 4 sign; {}", w.judged(key(&looks, &w.group.public)));
        report(&format!("{play}, four releases at 3, 5, 7 and 7"), &outcome, expected);
    }
}

#[test]
fn how_often_small_denominators_occur() {
    // For honest j and l and each b, the parties u whose absence gives the denominator b.
    let small = [3, 5, 7, 9, 11];
    let absent = |j: usize, l: usize, b: i64| {
        let fits = |&u: &usize| u != j && u != l && j != l && fraction(&[j, l], &[u], j).1 == b;
        (0..25).filter(fits).fold(0u32, |mask, u| mask | 1 << u)
    };
    let table: Vec<[u32; 5]> = (0..625).map(|x| small.map(|b| absent(x / 25, x % 25, b))).collect();
    let (mut parties, mut pairs, mut counts) = (0u64, 0u64, [0u64; 4]);
    for honest in (0u32..1 << 25).filter(|h| h.count_ones() == 9) {
        let list = attacks_glaze::joined::members(honest);
        for &j in &list {
            let mut met = [false; 5];
            for &l in list.iter().filter(|&&l| l != j) {
                let here = table[25 * j + l].map(|mask| mask & !honest != 0);
                (0..5).for_each(|e| met[e] |= here[e]);
                pairs += 1;
                let coprime = [here[0] || here[3], here[1], here[2], here[4]];
                counts[1] += u64::from(here[3] && here[4]);
                counts[2] += u64::from(coprime.iter().filter(|&&x| x).count() >= 3);
            }
            parties += 1;
            counts[0] += u64::from(met[0] && met[1] && met[2]);
            counts[3] += u64::from(met[3] && met[4]);
        }
    }
    let share = |x: u64, of: u64| format!("{:.1}%", 100.0 * x as f64 / of as f64);
    report("honest parties that meet 3, 5 and 7", &share(counts[0], parties), "63.4%");
    report("honest parties that meet 9 and 11", &share(counts[3], parties), "63.0%");
    report("honest pairs that meet 9 and 11", &share(counts[1], pairs), "10.2%");
    report(
        "honest pairs that meet three coprime ones of 3, 5, 7, 9 and 11",
        &share(counts[2], pairs),
        "26.9%",
    );
}
