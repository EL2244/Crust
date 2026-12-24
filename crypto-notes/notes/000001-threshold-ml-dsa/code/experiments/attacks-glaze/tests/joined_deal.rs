//! Slips of a dealer of joined Glaze (specs/glaze-joined.md, sections 3 and 8), on the crate at full size. The crate
//! deals at N = T alone and holds no handing and no seal. Above that size the play deals as the crate's tests do, on
//! any listed sets and under a fixed seed of the matrix, and runs the crate's tests of dealer and load. It moves
//! entries itself and seals shares with ML-KEM-1024. Sets sign with no test of the file, on dealt coins that let each
//! attempt pass. Cheaters read only the shares that they were handed, and public values. A line that finds no
//! combination of these shares has not tried the rests.
use attacks_glaze::joined::honest::keys::Listed;
use attacks_glaze::joined::{Deal, Int, P, Q, centred, desk, forges, members, power, release};
use attacks_glaze::report;
use glaze::draw::Draw;
use glaze_joined::form::Form;
use glaze_joined::keys::{self, List};

/// A share in the hands of the cheaters, with the party and the set for which it was formed.
type Held = (usize, u32, Vec<Int>);

/// Weights modulo p' under which the held shares add up to D times the sum of all pieces, if there are any. A piece has
/// m holders, and a share splits it among its holders in the set. Pieces with the same holders among the parties of
/// the listed sets enter all shares alike, so they take one column.
fn weights(d: &Deal, held: &[Held]) -> Option<Vec<i64>> {
    let (class, scale) = (d.row.core, d.members[0][0].scale);
    let (m, seen) = (class.n - class.t + 1, d.list.sets().iter().fold(0, |all, s| all | s));
    let fits =
        |a: &u32| a & !seen == 0 && a.count_ones() as usize + class.n >= m + seen.count_ones() as usize;
    let columns: Vec<u32> = (0..=seen).filter(|a| a.count_ones() as usize <= m).filter(fits).collect();
    let form = |i: usize, s: u32| {
        let part = move |a: &u32| if a >> i & 1 == 1 { scale / i64::from((a & s).count_ones()) } else { 0 };
        columns.iter().map(part)
    };
    let width = columns.len();
    let mut target: Vec<i64> = vec![scale; width].into_iter().chain(vec![0; held.len()]).collect();
    let mut pivots: Vec<(usize, Vec<i64>)> = Vec::new();
    let reduce = |row: &mut Vec<i64>, at: usize, by: &[i64]| {
        let f = row[at];
        row.iter_mut().zip(by).for_each(|(x, y)| *x = (*x - f * y).rem_euclid(P));
    };
    for (r, (i, s, _)) in held.iter().enumerate() {
        let mut row: Vec<i64> = form(*i, *s).chain((0..held.len()).map(|x| i64::from(x == r))).collect();
        pivots.iter().for_each(|(at, by)| reduce(&mut row, *at, by));
        if let Some(at) = row[..width].iter().position(|&x| x != 0) {
            let by = power(row[at], P - 2, P);
            row.iter_mut().for_each(|x| *x = *x * by % P);
            reduce(&mut target, at, &row);
            pivots.push((at, row));
        }
    }
    target[..width].iter().all(|&x| x == 0).then(|| target[width..].iter().map(|x| P - x).collect())
}

/// What the cheaters gain from these shares.
fn gain(d: &Deal, held: &[Held]) -> &'static str {
    let Some(w) = weights(d, held) else { return "the key is no combination of their shares" };
    let by = power(d.members[0][0].scale, P - 2, P);
    let sum =
        |j: usize, i: usize| held.iter().zip(&w).fold(0, |x, (h, w)| (x + w * h.2[j][i].rem_euclid(P)) % P);
    let less = |j: usize, i: usize| d.centre.as_ref().map_or(0, |u| u[j][i]);
    let poly = |j: usize| std::array::from_fn(|i| centred(sum(j, i) * by - less(j, i), P));
    let s1: Vec<Int> = (0..d.row.core.format.l()).map(poly).collect();
    if forges(&d.public.pk, &s1) { "a forgery" } else { "no forgery" }
}

/// The stored shares of these parties in all listed sets, each under the name of the party for which it was formed.
fn handed(d: &Deal, to: u32, formed_for: impl Fn(usize, u32) -> usize) -> Vec<Held> {
    let mut out = Vec::new();
    for (x, &s) in d.list.sets().iter().enumerate() {
        for key in d.keys(x).expect("entries pass and load").iter().filter(|k| to >> k.id & 1 == 1) {
            out.push((formed_for(key.id, s), s, key.share.clone()));
        }
    }
    out
}

const ALL: &str = "a forgery";
const NONE: &str = "the key is no combination of their shares";

/// All sets of seven among ten, the ten cyclic runs, and one set.
fn lists() -> [(&'static str, Vec<u32>); 3] {
    let run = |a: u32| (0..7).fold(0, |s, b| s | 1 << ((a + b) % 10));
    let all = (0u32..1 << 10).filter(|s| s.count_ones() == 7).collect();
    [("all sets", all), ("ten cyclic sets", (0..10).map(run).collect()), ("one set", vec![127])]
}

#[test]
fn a_handing_carries_an_honest_entry() {
    // Parties 0 to 5 cheat and party 6 is honest. The handing to party 0 holds the entry of party 6 for the set
    // {0, .., 6} in place of one of its own.
    for ((name, sets), same) in lists().into_iter().zip([ALL, NONE, NONE]) {
        let d = Deal::passing(Form::PLAIN, 211, &sets, 1);
        let (own, honest) = (handed(&d, 63, |i, _| i), handed(&d, 64, |i, _| i));
        let slipped = |lost: u32| {
            let kept = own.iter().filter(|h| (h.0, h.1) != (0, lost));
            kept.chain(honest.iter().filter(|h| h.1 == 127)).cloned().collect::<Vec<Held>>()
        };
        report(&format!("7 of 10, {name}, no slip"), gain(&d, &own), NONE);
        report(
            &format!("7 of 10, {name}, in place of the entry for this set"),
            gain(&d, &slipped(127)),
            same,
        );
        if let Some(other) = own.iter().find(|h| h.0 == 0 && h.1 != 127) {
            let play = format!("7 of 10, {name}, in place of the entry for another set");
            report(&play, gain(&d, &slipped(other.1)), ALL);
        }
    }
}

#[test]
fn a_seal_under_another_key() {
    let d = Deal::passing(Form::PLAIN, 211, &[127], 2);
    let (set, entries) = (kem::Set::MlKem1024, handed(&d, 127, |i, _| i));
    let seed = |i: usize| harness::seed::fixed::<64>("attacks-glaze/holder", i as u64);
    let pad = |bytes: &mut [u8], secret: &[u8]| {
        let mut stream = vec![0; bytes.len()];
        Draw::new("attacks-glaze/seal", &[secret]).fill(&mut stream);
        bytes.iter_mut().zip(stream).for_each(|(x, y)| *x ^= y);
    };
    let seal = |share: &[Int], holder: usize, coins: usize| {
        let coins = harness::seed::fixed("attacks-glaze/coins", coins as u64);
        let (ct, secret) =
            kem::encapsulate(set, &kem::public_key(set, &seed(holder)), &coins).expect("a key");
        let mut body: Vec<u8> = share.as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect();
        pad(&mut body, &secret[..]);
        (ct, body)
    };
    for (play, holder, expected) in [("its own key", 6, "no forgery"), ("the key of party 0", 0, ALL)] {
        let (ct, mut body) = seal(&entries[6].2, holder, 6);
        let second = seal(&entries[6].2, 6, 6) == (ct.clone(), body.clone());
        // Party 0 reads the parcel for party 6 on the wire and opens it with its own key.
        pad(&mut body, &kem::decapsulate(set, &seed(0), &ct).expect("a secret")[..]);
        let word = |x: &[u8]| i64::from_le_bytes(x.try_into().expect("eight bytes"));
        let opened = body.chunks(2048).map(|p| std::array::from_fn(|i| word(&p[8 * i..8 * i + 8]))).collect();
        let held: Vec<Held> = entries[..6].iter().cloned().chain([(6, 127, opened)]).collect();
        report(&format!("7 of 10, one set, party 6 sealed under {play}"), gain(&d, &held), expected);
        let found = if second { "equal" } else { "unequal" };
        let expected = if holder == 6 { "equal" } else { "unequal" };
        report(&format!("a second seal from the dealer's record, beside one under {play}"), found, expected);
    }
}

/// Parties 0 to T - 2 cheat. Each listed set is {0, .., T} less one party, and in {0, .., T - 1} the dealer swaps the
/// shares of party 0 and the honest party T - 1. The cheaters can try each guess of the swap against the public key,
/// and the play takes the true guess. A second seal would read the same swapped entry under the same key, so it could
/// not differ. The call gives the gains without and with the swap, and the deal.
fn swapped(row: u8, t: usize, left_out: &[usize]) -> ([&'static str; 2], Deal) {
    let sets: Vec<u32> = left_out.iter().map(|&x| ((1 << (t + 1)) - 1) ^ 1 << x).collect();
    let (mut d, first, cheaters) =
        (Deal::passing(Form::PLAIN, row, &sets, 3), (1 << t) - 1, (1 << (t - 1)) - 1);
    let sound = gain(&d, &handed(&d, cheaters, |i, _| i));
    let (low, high) = d.members[0].split_at_mut(t - 1);
    std::mem::swap(&mut low[0].share, &mut high[0].share);
    let held = handed(&d, cheaters, |i, s| if (i, s) == (0, first) { t - 1 } else { i });
    ([sound, gain(&d, &held)], d)
}

fn swaps(row: u8, t: usize, n: usize) -> Deal {
    let ([sound, moved], d) = swapped(row, t, &[t, 0, t - 1, 3]);
    report(&format!("{t} of {n}, four sets, no swap"), sound, NONE);
    report(&format!("{t} of {n}, four sets, two shares swapped"), moved, ALL);
    d
}

#[test]
fn two_swapped_shares() {
    report("7 of 10, two shares swapped, dealer, load and signing", &tests(&swaps(211, 7, 10)), PASS);
    for list in [&[7, 6, 3][..], &[7, 0, 6], &[7, 0, 3], &[7, 6, 3, 4], &[7, 0, 3, 4]] {
        report(&format!("7 of 10, swapped, sets without {list:?}"), swapped(211, 7, list).0[1], NONE);
    }
}

#[test]
fn two_swapped_shares_at_13_of_19() {
    swaps(202, 13, 19);
}

const MOVED: &str = "41 of 65280 entries change modulo p', and the dealer refuses";

#[test]
#[ignore = "five minutes: a deal on two million pieces"]
fn two_swapped_shares_at_17_of_25() {
    let mut d = swaps(203, 17, 25);
    // At this size some entries of scaled shares pass q/2, so their centred residues modulo q are other integers. The
    // swap above changes neither the count nor the sum that the dealer tests.
    let mut shares: Vec<&mut i64> =
        d.members[0].iter_mut().flat_map(|m| m.share.as_flattened_mut()).collect();
    let (past, all) = (shares.iter().filter(|x| (***x - centred(***x, Q)) % P != 0).count(), shares.len());
    shares.iter_mut().for_each(|x| **x = centred(**x, Q));
    let outcome = format!(
        "{past} of {all} entries change modulo p', and the dealer {}",
        d.entries(0).map_or("refuses", |_| "passes")
    );
    report("17 of 25, the shares of a set as centred residues modulo q", &outcome, MOVED);
}

#[test]
fn repeated_bytes_under_another_order_of_holders() {
    // Four cheaters and the honest holder H, at 5 of 5. The second deal lists the same names in another order.
    let (list, orders) = (List::new(&[207], &[]).expect("a list"), [b"abcdH", b"Habcd"]);
    let rules = [("bare bytes", false, ALL), ("bytes hashed with holders and keys", true, "no forgery")];
    for (play, named, expected) in rules {
        let hashed = |fresh: &[u8], order: &[u8]| {
            let key = |&name: &u8| kem::public_key(kem::Set::MlKem1024, &[name; 64]);
            let listed: Vec<u8> = order.iter().flat_map(key).collect();
            Draw::new("attacks-glaze/deal", &[fresh, b"dealer", order, &listed]).key()
        };
        let seed = |fresh: &[u8; 32], order: &[u8]| if named { hashed(fresh, order) } else { *fresh };
        let both = |s: u8| orders.map(|order| keys::deal(&list, &seed(&[s; 32], order)).ok());
        let passing = (1..9).map(both).find_map(|[one, two]| one.zip(two));
        let (one, two) = passing.expect("both deals pass");
        // Places 0 to 3 of the first deal and place 4 of the second went to cheaters.
        let got: Vec<&keys::Entry> = one.1[0][..4].iter().chain(&two.1[0][4..]).collect();
        let s1: Vec<Int> =
            (0..7).map(|j| std::array::from_fn(|i| got.iter().map(|e| e.share[j][i]).sum())).collect();
        let outcome = if forges(&one.0.pk, &s1) { ALL } else { "no forgery" };
        report(&format!("5 of 5, two deals on {play}"), outcome, expected);
    }
}

const PASS: &str = "pass, and the set signs";

const REFUSED: &str = "the dealer refuses";

fn refusal(d: &Deal) -> &'static str {
    if d.entries(0).is_none() { REFUSED } else { "a load refuses" }
}

/// How the first listed set fares at the dealer, at the load and on three blocks whose attempts pass.
fn tests(d: &Deal) -> String {
    let Some(keys) = d.keys(0) else { return refusal(d).into() };
    let mut desk = desk(&d.group(), keys, 3, "attacks-glaze/deal", true);
    let signed = (0..3).any(|b| release(&mut desk, b, b"m").is_some_and(|r| r.signed));
    if signed { PASS.into() } else { "pass, and no signature forms".into() }
}

#[test]
fn false_rests_of_about_the_true_length() {
    type Slip = fn(&mut [glaze::dealer::Member]);
    let slips: [(&str, Slip, &str); 6] = [
        ("true rests", |_| (), PASS),
        (
            "two rests swapped",
            |m| {
                let (low, high) = m.split_at_mut(1);
                std::mem::swap(&mut low[0].rest, &mut high[0].rest)
            },
            PASS,
        ),
        ("a negated rest", |m| m[2].rest.as_flattened_mut().iter_mut().for_each(|x| *x = -*x), PASS),
        (
            "three quarters of a rest",
            |m| m[2].rest.as_flattened_mut().iter_mut().for_each(|x| *x = *x * 3 / 4),
            PASS,
        ),
        (
            "two thirds of a rest",
            |m| m[2].rest.as_flattened_mut().iter_mut().for_each(|x| *x = *x * 2 / 3),
            REFUSED,
        ),
        ("a rest with no scale", |m| m[2].rest.as_flattened_mut().iter_mut().for_each(|x| *x /= 12), REFUSED),
    ];
    for (play, slip, expected) in slips {
        let mut d = Deal::passing(Form::PLAIN, 201, &[127], 4);
        slip(&mut d.members[0]);
        report(&format!("7 of 10, {play}"), &tests(&d), expected);
    }
}

#[test]
fn shares_kept_modulo_q_with_the_last_by_difference() {
    // Party 0 is honest, and parties 1 to 6 cheat. A negative entry that is kept in [0, q) is larger by q, and the
    // share of party 6 makes up for it. On true shares the cheaters see no multiple of q and call no entry negative.
    for (play, slip, last, expected) in [
        ("true shares", false, false, "pass, and the set signs; 1926 of 3840 signs"),
        ("six shares modulo q and the last as it was", true, false, REFUSED),
        (
            "six shares modulo q and the last by difference",
            true,
            true,
            "pass, and the set signs; 3840 of 3840 signs",
        ),
    ] {
        let mut d = Deal::passing(Form::PLAIN, 201, &[127], 4);
        let (truth, m) = (d.members[0][0].share.clone(), &mut d.members[0]);
        for (j, i, a) in (0..15 * 256 * 6).filter(|_| slip).map(|x| (x / 1536, x / 6 % 256, x % 6)) {
            let up = m[a].share[j][i].rem_euclid(Q) - m[a].share[j][i];
            m[a].share[j][i] += up;
            m[6].share[j][i] -= if last { up } else { 0 };
        }
        let Some(keys) = d.keys(0) else {
            report(&format!("7 of 10, {play}"), refusal(&d), expected);
            continue;
        };
        // Each cheater counts the multiples of q in its own stored residue.
        let wraps =
            |x: i64, sign: i64| (0..7).min_by_key(|m| centred(x + sign * Q * m, P).abs()).expect("a count");
        let negative = |j: usize, i: usize| {
            wraps(keys[6].share[j][i], 1) - (1..6).map(|a| wraps(keys[a].share[j][i], -1)).sum::<i64>() == 1
        };
        let right = (0..3840).filter(|x| negative(x / 256, x % 256) == (truth[x / 256][x % 256] < 0)).count();
        report(&format!("7 of 10, {play}"), &format!("{}; {right} of 3840 signs", tests(&d)), expected);
    }
}

#[test]
fn at_n_equal_t_four_pieces_are_not_the_key() {
    // Each holder gets one entry, so the honest entry in place of an own one leaves the cheaters four pieces of five.
    let key = Listed::passing(&[207], 5, 1);
    let (entries, pk) = (key.entries(207).expect("entries"), key.public().pk);
    for (play, places, expected) in [("four", 0b11110, "no forgery"), ("all five", 0b11111, ALL)] {
        let sum = |j: usize, i: usize| members(places).iter().map(|&x| entries[x].share[j][i]).sum();
        let s1: Vec<Int> = (0..7).map(|j| std::array::from_fn(|i| sum(j, i))).collect();
        report(
            &format!("5 of 5, {play} pieces"),
            if forges(&pk, &s1) { ALL } else { "no forgery" },
            expected,
        );
    }
}
