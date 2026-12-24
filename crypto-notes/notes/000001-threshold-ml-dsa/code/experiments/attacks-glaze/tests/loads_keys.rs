//! A scale, pair keys, a kappa or a rest that load changed (specs/glaze.md, section 11, limit 4), and keys that are
//! dealt narrower than their row (section 5). Sessions are those of the crate, with its block sizes and proofs, on dealt
//! coins. Counts over many releases come from src/loads_many.rs, whose head says what is ideal there.
use attacks_glaze::honest;
use attacks_glaze::loads::*;
use attacks_glaze::loads_many::*;
use attacks_glaze::plain::{World, load};
use glaze::dealer::{self, Member};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::list;
use glaze::params::{self, Row};
use glaze::ring::mul_sparse;
use glaze::session::{self, Key, Signer};
use glaze_proof::Params;
use harness::seed::Seeds;
use mldsa::ring;
use rime_wider::big;
use std::ops::Range;

/// Party 0 of 8 of 8 loads share and rest under this scale. Its response is y + c s / scale. Read at D = 60, the cells
/// give c s_2 modulo 60, which is all of s_2, and t gives s_1.
fn scale(loads: i64) -> String {
    let e = Eight::new("attacks-glaze/loads-scale");
    let (g, k) = (&e.w.group, e.honest());
    let (w, mut s) = match loaded(g, k, &k.share, &k.share, &k.tested.kappa, loads) {
        Ok(key) => e.signers(g, key),
        Err(why) => return format!("the load refuses, {why:?}"),
    };
    let shown = match release(&w, &mut s, &mut 0) {
        Ok(shown) => shown,
        Err(why) => return format!("the pool ends, {why:?}"),
    };
    let read = shown.residues(g.public(), &e.bare(&shown), &shown.images(g, &[0]), (1, 60), &e.t);
    let second: Ints = read[5..].iter().map(|p| p.map(|x| (x + 30) % 60 - 30)).collect();
    let first = first_part(g.public(), &e.t, &second);
    let right = agree(&first, &k.share[..5], 1 << 30);
    format!(
        "{right} of 1280 values of s_1 from 1 release, {}",
        verdict(&g.public().pk, &plus(&first, 1, &e.own))
    )
}

#[test]
fn scale_of_another_row() {
    stored("D = 60 at 8 of 8", &scale(60));
    stored("D = 1, same reading", &scale(1));
}

/// All members of a set at 5 of 7 load these pair keys. The coordinator takes off the masks under the keys that it
/// guesses, and 6 z shows c times the scaled share modulo 6. The set holds parties 1, 2, 4, 5 and 6, and the count runs
/// over the members at the given places.
fn pairs(places: Range<usize>, stored: Keys, guess: Keys) -> String {
    pairs_from(false, places, stored, guess)
}

type Keys<'a> = &'a dyn Fn(usize, usize) -> [u8; 32];

/// The members as a dealer would hand in these keys.
fn handed(keys: &[Key]) -> Vec<Member> {
    let member = |k: &Key| {
        let (share, rest, pairs) = (k.share.clone(), k.tested.rest.x.clone(), k.pairs.clone());
        Member { id: k.id, share, rest, scale: k.scale, pairs }
    };
    keys.iter().map(member).collect()
}

/// The same. With dealt, the keys come from the dealer and pass its tests first.
fn pairs_from(dealt: bool, places: Range<usize>, stored: Keys, guess: Keys) -> String {
    let seeds = Seeds::Fixed("attacks-glaze/loads-pairs");
    let (deal, set) = (Deal::new([1, 101], seeds), 0b111_0110);
    let (group, mut keys) = deal.plain(set);
    for k in keys.iter_mut() {
        let i = k.id;
        (0..7).filter(|&j| j != i).for_each(|j| k.pairs[j] = stored(i.min(j), i.max(j)));
    }
    if dealt {
        match dealer::assemble(deal.row, Params::level192(), deal.public(), None, handed(&keys)) {
            Ok(made) => keys = made.1,
            Err(why) => return format!("the dealer refuses, {why:?}"),
        }
    }
    let mut s: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let w = World { group, stores: Vec::new(), set: members(set), seeds };
    let shown = match release(&w, &mut s, &mut 0) {
        Ok(shown) => shown,
        Err(why) => return format!("the pool ends, {why:?}"),
    };
    let right = |place: usize| {
        let z = shown.bare(&w.set, &[place], &|i, j| Some(guess(i.min(j), i.max(j))));
        let read: Ints = z.iter().map(|p| p.map(|x| ring::centre(ring::mul(x, 6)) as i64)).collect();
        let truth: Ints = deal.share(w.set[place], set).iter().map(|x| mul_sparse(&shown.c, x)).collect();
        agree(&read, &truth[..5], 6)
    };
    let signed = if shown.signed { "a signature" } else { "no signature" };
    let (all, right) = (1280 * places.len(), places.map(right).sum::<usize>());
    format!("{signed}, and {right} of {all} values modulo 6 from its release")
}

fn secret(i: usize, j: usize) -> [u8; 32] {
    harness::seed::fixed("attacks-glaze/secret pairs", (8 * i + j) as u64)
}

#[test]
fn pairs_that_are_zero_or_equal() {
    stored("zero pair keys, 5 of 7", &pairs(0..5, &|_, _| [0; 32], &|_, _| [0; 32]));
    // Party 1 is corrupt and gives the common key.
    stored("one key for all pairs", &pairs(1..5, &|_, _| secret(0, 0), &|_, _| secret(0, 0)));
}

#[test]
fn public_pairs() {
    let recipe = |i: usize, j: usize| {
        Draw::new("glaze/test-pairs", &[&[7], &(i as u64).to_le_bytes(), &(j as u64).to_le_bytes()]).key()
    };
    stored("pair keys from public bytes, 5 of 7", &pairs(0..5, &recipe, &recipe));
    stored("secret pair keys, 5 of 7, same reading", &pairs(0..5, &secret, &recipe));
}

/// Seven keys serve all pairs. Party 1 holds each but number 2, and party 2 each but number 4.
fn seven(i: usize, j: usize) -> [u8; 32] {
    secret(7, (i + j) % 7)
}

/// A pair of party 1 or 2 whose numbers have the same sum modulo 7.
fn corrupt_pair(i: usize, j: usize) -> (usize, usize) {
    match (i, (i + j) % 7) {
        (1 | 2, _) => (i, j),
        (_, 2) => (0, 2),
        (_, sum) => (((sum + 6) % 7).min(1), ((sum + 6) % 7).max(1)),
    }
}

/// The dealer sees the keys of all members of the set.
#[test]
fn dealt_repeats() {
    let guess = |i, j| seven(corrupt_pair(i, j).0, corrupt_pair(i, j).1);
    stored("a dealer whose pair keys repeat across pairs", &pairs_from(true, 2..5, &seven, &guess));
    let e = Eight::new("attacks-glaze/loads-own");
    for (name, place) in [("the own key of party 1", 1), ("the key of parties 1 and 2", 2)] {
        let mut members = handed(&e.w.stores);
        members[0].pairs[0] = members[1].pairs[place];
        let (row, public) = (*e.w.group.row(), again(e.w.group.public()));
        let made = match dealer::assemble(row, Params::level192(), public, None, members) {
            Ok((g, mut keys)) => e.signs(&g, keys.remove(0), 10 * place as u64),
            Err(why) => format!("the dealer refuses, {why:?}"),
        };
        stored(&format!("a dealer who gives party 0 {name} as its own"), &made);
    }
}

/// Repeats in stored keys, which no step of a party sees.
#[test]
fn repeated_keys() {
    let guess = |keys: fn((usize, usize)) -> [u8; 32]| move |i, j| keys(corrupt_pair(i, j));
    stored(
        "pair keys that repeat across pairs",
        &pairs(2..5, &seven, &guess(|(i, j)| secret(7, (i + j) % 7))),
    );
    stored("keys that do not repeat, same guess", &pairs(2..5, &secret, &guess(|(i, j)| secret(i, j))));
    // Party 4 holds toward 5 and 6 its keys toward 0 and 3. These are the keys of party 4 in the stores of 0 to 3.
    let outside = |i: usize, j: usize| match (i, j) {
        (4, 5) => secret(0, 4),
        (4, 6) => secret(3, 4),
        _ => secret(i, j),
    };
    stored("pair keys that repeat those toward outsiders", &pairs(2..3, &outside, &outside));
    stored("keys that do not repeat, same guess for party 4", &pairs(2..3, &secret, &outside));
    let e = Eight::new("attacks-glaze/loads-own");
    for (name, place) in [("the own key of party 1", 1), ("the key of parties 1 and 2", 2)] {
        let mut k = load(&e.w.group, e.honest());
        k.pairs[0] = e.w.stores[1].pairs[place];
        stored(&format!("{name} as the own key of party 0"), &e.signs(&e.w.group, k, 10 * place as u64));
    }
}

/// Party 6 of a key with a list at 5 of 7 gets a zero rest, from the dealer's call or past it. The key check passes it.
fn zero_rest(by_the_call: bool) -> String {
    let seeds = Seeds::Fixed("attacks-glaze/loads-pairs");
    let (deal, set) = (Deal::new([1, 101], seeds), 0b111_0110);
    let (group, mut entries) = deal.listed(set);
    let (name, zero) = (session::group_digest(&group), vec![[0; 256]; 11]);
    if by_the_call {
        let member = |e: &list::Entry| {
            let rest = if e.id == 6 { zero.clone() } else { e.rest.clone() };
            Member { id: e.id, share: e.share.clone(), rest, scale: e.scale, pairs: e.pairs.clone() }
        };
        let handed: Vec<Member> = entries.iter().map(member).collect();
        match dealer::entries(&deal.list, 101, &deal.public(), None, &handed) {
            Ok(made) => entries = made,
            Err(why) => return format!("the dealer refuses, {why:?}"),
        }
    }
    let mut keys: Vec<Key> =
        entries.into_iter().map(|e| list::load(&name, &deal.list, e).expect("it loads")).collect();
    let rest = glaze::key::Rest { x: zero, scale: keys[4].scale };
    keys[4].tested = glaze::key::test(group.row(), group.derived(), rest).expect("the check passes");
    let mut s: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let w = World { group: group.clone(), stores: Vec::new(), set: members(set), seeds };
    match release(&w, &mut s, &mut 50) {
        Ok(shown) => if shown.signed { "signs" } else { "no signature" }.into(),
        Err(why) => format!("the pool ends, {why:?}"),
    }
}

#[test]
fn listed_zero_rest() {
    stored("a zero rest in a listed entry", &zero_rest(true));
    stored("a zero rest past the dealer's call", &zero_rest(false));
}

fn with(e: &Eight, rest: &[[i64; 256]], kappa: &[i64; 256]) -> Result<Key, String> {
    let k = e.honest();
    let run = || {
        loaded(&e.w.group, k, &k.share, rest, kappa, 1).map_err(|why| format!("the load refuses, {why:?}"))
    };
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or(Err("the load panics".into()))
}

fn constant(x: i64) -> [i64; 256] {
    std::array::from_fn(|t| if t == 0 { x } else { 0 })
}

/// Where kappa does not cover the rest, the nonce is wider along the rest.
#[test]
fn kappa_that_does_not_cover_the_rest() {
    let e = Eight::new("attacks-glaze/loads-kappa");
    let (g, x) = (&e.w.group, &e.honest().share);
    let play = |kappa: &[i64; 256], counts, pool| -> Result<String, String> {
        let lines = e.lines(g, &with(&e, x, kappa)?, counts, 0, "kappa");
        Ok(format!("{}; {lines}", e.signs(g, with(&e, x, kappa)?, pool)))
    };
    let words = |r: Result<String, String>| r.unwrap_or_else(|why| why);
    let other = words(play(&e.w.stores[1].tested.kappa, [1, 2000], 0));
    stored("kappa of another party", &other);
    stored("kappa = 3000", &words(play(&constant(3000), [1, 64], 100)));
    stored("kappa = 1500", &words(play(&constant(1500), [1, 64], 200)));
    stored("the dealt kappa", &words(play(&e.honest().tested.kappa, [1, 2000], 300)));
}

/// Under a zero kappa, or a zero or small rest, the score reads nothing of the nonce along the share. Attempts still fail at the usual rate, by E and by values
/// that the nonce does not read, so no rejection depends on the share.
fn untied(e: &Eight, rest: &[[i64; 256]], kappa: &[i64; 256], pool: u64) -> String {
    let play = || -> Result<String, String> {
        let signs = e.signs(&e.w.group, with(e, rest, kappa)?, pool);
        if signs.starts_with("a step refuses") {
            return Err(signs);
        }
        let keeps = e.keeps(&e.w.group, &with(e, rest, kappa)?, &|_| true, 4000, "untied");
        Ok(format!("{signs}; {keeps}"))
    };
    play().unwrap_or_else(|why| why)
}

#[test]
fn blank_kappa_or_rest() {
    let e = Eight::new("attacks-glaze/loads-blank");
    let (x, kappa) = (&e.honest().share, &e.honest().tested.kappa);
    stored("zero kappa", &untied(&e, x, &[0; 256], 0));
    stored("zero rest", &untied(&e, &[[0; 256]; 11], kappa, 100));
}

#[test]
fn small_rest() {
    let e = Eight::new("attacks-glaze/loads-blank");
    let (mut small, kappa) = ([[0; 256]; 11], &e.honest().tested.kappa);
    small[0][0] = 1;
    stored("a rest with one value 1", &untied(&e, &small, kappa, 200));
    let rest = glaze::key::Rest { x: small.to_vec(), scale: 1 };
    let own = glaze::key::design(e.w.group.row(), e.w.group.derived(), &rest).expect("the check passes").0;
    stored("the same rest with the kappa of its check", &untied(&e, &small, &own, 250));
    stored("the dealt rest", &untied(&e, &e.honest().share, kappa, 300));
}

fn deviations(x: &[[i64; 256]], scale: f64) -> String {
    let of = |x: &[[i64; 256]]| {
        (x.as_flattened().iter().map(|&v| (v * v) as f64).sum::<f64>() / (256 * x.len()) as f64).sqrt()
            / scale
    };
    format!("({:.1}, {:.1})", of(&x[..5]), of(&x[5..]))
}

/// The parties build the group of the row, load the keys and sign.
fn sign_at(row: Row, public: Public, keys: &[Key]) -> &'static str {
    let group = dealer::group_plain(row, Params::level192(), public, None).expect("a row of the table");
    let mut s: Vec<Signer> = keys.iter().map(|k| Signer::new(group.clone(), load(&group, k))).collect();
    let (set, seeds) = (keys[0].set.clone(), Seeds::Fixed("attacks-glaze/loads-narrow"));
    let w = World { group, stores: Vec::new(), set, seeds };
    if release(&w, &mut s, &mut 0).expect("all steps pass").signed { "signs" } else { "gives no signature" }
}

fn again(p: &Public) -> Public {
    Public::from_parts(p.format, p.rho, &p.t1.iter().map(|x| x.map(i64::from)).collect::<Ints>(), &p.t0)
}

/// The deal at 8 of 8 on other widths.
fn eight_at(widths: [i64; 2]) -> String {
    let row = params::row(8, 8).expect("a row");
    match dealer::deal_for(Row { widths, ..row }, Params::level192(), &[5; 32]) {
        Ok((g, keys)) => {
            format!(
                "pieces of {} pass, and the key {}",
                deviations(&keys[0].share, 1.0),
                sign_at(row, again(g.public()), &keys)
            )
        }
        Err(why) => format!("the deal refuses, {why:?}"),
    }
}

/// The big deal at 5 of 7 on other widths, with the variance of a piece times a factor in tenths.
fn five_at(widths: [i64; 2], tenths: u64) -> String {
    let row = params::row(5, 7).expect("a row");
    let mut spec = honest::spec(&Row { widths, ..row }).expect("a budget");
    spec.alpha.0 = spec.alpha.0 * tenths / 10;
    let asked: Vec<(u16, u64)> = (1..6).map(|i| (i, 0b11111)).collect();
    let Ok(dealt) = big::deal(&spec, &[5; 64], &asked) else {
        return format!("budget {:.2}, the deal refuses", spec.budget());
    };
    let public = Public::from_parts(row.format, dealt.rho, &dealt.t1, &dealt.t0);
    let member = |(id, x): (usize, big::Rest)| {
        let pairs = (0..7).map(|j| secret(id.min(j), id.max(j))).collect();
        Member { id, share: x.2, rest: x.3, scale: x.4, pairs }
    };
    let members = dealt.rests.into_iter().enumerate().map(member).collect();
    match dealer::assemble(row, Params::level192(), public, None, members) {
        Ok((g, keys)) => {
            let (rests, signs) =
                (deviations(&keys[0].tested.rest.x, 6.0), sign_at(row, again(g.public()), &keys));
            format!("budget {:.2}, rests of {rests} pass, and the key {signs}", spec.budget())
        }
        Err(why) => format!("budget {:.2}, the check refuses, {why:?}", spec.budget()),
    }
}

/// A dealer whose pieces have this factor on their second parts. At zero, t is A s_1, and an outsider solves for s_1.
fn second_parts(by: i64) -> String {
    let e = Eight::new("attacks-glaze/loads-narrow");
    let piece = |k: &Key| plus(&k.share, by - 1, &[&[[0; 256]; 5], &k.share[5..]].concat());
    let member =
        |k: &Key| Member { id: k.id, share: piece(k), rest: piece(k), scale: 1, pairs: k.pairs.clone() };
    let members: Vec<Member> = e.w.stores.iter().map(member).collect();
    let sum = members.iter().fold(vec![[0; 256]; 11], |sum, m| plus(&sum, 1, &m.share));
    let (row, public) =
        (*e.w.group.row(), Public::of_key(e.w.group.row().format, e.w.group.public().rho, &sum));
    let (g, keys) =
        dealer::assemble(row, Params::level192(), public, None, members).expect("the check passes");
    let first = first_part(g.public(), &image_left(g.public(), &[[0; 256]; 11]), &[[0; 256]; 6]);
    format!(
        "the key passes and {}; from t alone, {}",
        sign_at(row, again(g.public()), &keys),
        verdict(&g.public().pk, &first)
    )
}

#[test]
fn narrower_keys() {
    stored("8 of 8 at widths (0.5, 0.5)", &eight_at([500, 500]));
    stored("8 of 8 at 1.3 times the widths", &eight_at([9360, 1918]));
    stored("5 of 7 at widths (0.5, 0.5)", &five_at([500, 500], 10));
    stored("5 of 7 at 1.3 times the widths", &five_at([9360, 1918], 10));
    stored("5 of 7 with pieces at 0.9 of their variance", &five_at(params::WIDTHS_65, 9));
    stored("5 of 7 as the row has it", &five_at(params::WIDTHS_65, 10));
    stored("second parts of width zero", &second_parts(0));
    stored("second parts as dealt", &second_parts(1));
}
