//! Glaze with a centred row: specs/glaze-centred.md, sections 3, 7 and 8, and proofs/glaze-centred.md, section 5.
use attacks_glaze::centred::*;
use attacks_glaze::honest::{Listed, REDUCED};
use attacks_glaze::report;
use glaze::draw::Draw;
use glaze::key::{self, Rest};
use glaze::nonce::{self, Samplers};
use glaze::session::{Group, Key};
use glaze::{centred, dealer, list, params, quick};
use std::sync::Arc;

#[allow(dead_code)]
#[path = "../../../glaze/core/tests/lines/mod.rs"]
mod lines;

const NAMES: &str = "0 names 3, 1 names 3, 2 names 3, 3 names 0, 4 names 3, 5 names 3, 6 names 3, 7 names 3";

/// Eight groups, with another one at place 3.
fn beside(usual: Group, other: Group) -> Vec<Arc<Group>> {
    let both = [Arc::new(usual), Arc::new(other)];
    (0..8).map(|place| both[(place == 3) as usize].clone()).collect()
}

/// All parties are honest. The host of party 3 takes the argument at 228 bits, and the others take it at 192. Their
/// salts have unlike lengths, so a party names the other as it reads the reply to Prove.
#[test]
fn unlike_sets_of_the_argument() {
    let key = deal();
    for row in [17, 112] {
        let mut other = group(&key, row);
        *other.parts().proof = glaze_proof::Params::level228();
        let ended = signatures(&beside(group(&key, row), other), || key.keys(row), 1);
        report(&format!("row {row}, unlike sets"), &ended, NAMES);
        let signed = signatures(&beside(group(&key, row), group(&key, row)), || key.keys(row), 1);
        report(&format!("row {row}, one set"), &signed, "1 of 1 calls sign");
    }
}

/// All parties are honest. The host of party 3 installs the true file and builds its group under a record with -t0.
#[test]
fn tables_of_a_false_record() {
    let key = deal();
    let record = || {
        let mut public = key.public();
        public.t0.iter_mut().flatten().for_each(|x| *x = -*x);
        public
    };
    let tables = || centred::install(&record(), &key.list, 17, REDUCED, key.assumed(17, REDUCED)).ok();
    let built = |public| dealer::group_listed(17, glaze_proof::Params::level192(), public, None, tables());
    let mixed = if built(key.public()).is_ok() { "taken" } else { "refused" };
    report("false tables in a group on the true record", mixed, "refused");
    let (usual, other) = (group(&key, 17), Arc::into_inner(built(record()).unwrap()).unwrap());
    let changed = |number: &u8| {
        let (mu, cells) = lines::attempt(&mut Draw::new("attack/record", &[&[*number]]), usual.row());
        let pick = |g: &Group| glaze::steer::steer(g.steering(), &mu, &cells, 8).map(|p| p.c_tilde);
        pick(&usual) != pick(&other)
    };
    let picks = format!(
        "one name: {}, {} of 256 picks change",
        usual.name() == other.name(),
        (0..=255).filter(changed).count()
    );
    report("false record for tables and group", &picks, "one name: true, 234 of 256 picks change");
    report(
        "false record at party 3",
        &signatures(&beside(usual, other), || key.keys(17), 1),
        "each party names nobody",
    );
}

/// All parties are honest, on a key with no list. The build of party 3 has another B in the row for 8 of 8, and the
/// dealer's values for it come from such a build.
#[test]
fn two_builds_that_differ_in_b() {
    let (row, proof) = (params::row(8, 8).unwrap(), glaze_proof::Params::level192());
    let deal = || (0..8).find_map(|s| dealer::deal_for(row, proof, &[s; 32]).ok()).unwrap();
    for (more, expected) in [(1, NAMES), (0, "1 of 1 calls sign")] {
        let slip = params::Row { b: row.b + more, ..row };
        let derived = params::derive(&slip);
        let keys = || {
            let mut keys = deal().1;
            keys[3].tested = key::test(&slip, &derived, Rest { x: keys[3].share.clone(), scale: 1 }).unwrap();
            keys
        };
        let [usual, other] = [0, 1].map(|_| Arc::into_inner(deal().0).unwrap());
        let mut other = other;
        (*other.parts().row, *other.parts().derived) = (slip, derived);
        let ended = signatures(&beside(usual, other), keys, 1);
        report(&format!("plain row, B higher by {more} in 10,000 at party 3"), &ended, expected);
    }
}

/// The same slip on the centred row, where the name hashes the record. The second case leaves the slip out of the name.
#[test]
fn two_builds_that_differ_in_b_on_a_centred_row() {
    let (key, row) = (deal(), list::row(17).unwrap());
    let slip = params::Row { b: row.b + 1, ..row };
    let (derived, pass) = (params::derive(&slip), key.assumed(17, REDUCED).unwrap());
    let keys = || {
        let mut keys = key.keys(17);
        keys[3].tested = key::test(&slip, &derived, Rest { x: keys[3].share.clone(), scale: 1 }).unwrap();
        keys
    };
    for (named, text, expected) in [(slip, "two names", "the pool ends, Nobody"), (row, "one name", NAMES)] {
        let name = Some(centred::name(&named, &pass.bd, &pass.pd));
        let mut other = group(&key, 17);
        (*other.parts().row, *other.parts().derived, *other.parts().name) = (slip, derived, name);
        let ended = signatures(&beside(group(&key, 17), other), keys, 1);
        report(&format!("row 17, B higher by 1 in 10,000 at party 3, {text}"), &ended, expected);
    }
}

/// The keys of a pool, with the values of party 0 from another row.
fn mixed(key: &Listed, tested: u8, pool: u8) -> Vec<Key> {
    let mut keys = key.keys(pool);
    keys[0] = key.keys(tested).remove(0);
    keys
}

/// The share off both estimates after 1,500 and 10,000 bare releases.
fn shares(g: &Group, keys: &[Key]) -> String {
    let mut m = Moments::new(g, &keys[1..]);
    let mut after = |numbers| {
        m.add_bare(g, &keys[0], numbers);
        [m.column(), m.least()].map(|lines| off(g, &lines, &keys[0].tested.rest.x))
    };
    let (few, many) = (after(0..1500), after(1500..10_000));
    format!("column {:.2}, {:.2}; least eigenvector {:.2}, {:.2}", few[0], many[0], few[1], many[1])
}

/// The host of party 0 hands its signer the entry of the other listed row. Bare releases follow if sessions sign.
#[test]
fn values_of_another_row() {
    let key = deal();
    for (tested, pool) in [(112, 17), (17, 112)] {
        let g = Arc::new(group(&key, pool));
        let mut outcome = signatures(&vec![g.clone(); 8], || mixed(&key, tested, pool), 4);
        if outcome.ends_with("sign") {
            outcome += &format!("; off the line: {}", shares(&g, &mixed(&key, tested, pool)));
        }
        report(&format!("tested at row {tested}, pool at row {pool}"), &outcome, "the pool ends, Key");
    }
}

/// The same on 120 releases of whole sessions, read from their messages.
#[test]
#[ignore = "two minutes"]
fn values_of_another_row_in_sessions() {
    let key = deal();
    let g = Arc::new(group(&key, 17));
    for (tested, expected) in
        [(112, "the pool ends, Key"), (17, "117 of 120 calls sign; off the line: column 0.95")]
    {
        let keys = || mixed(&key, tested, 17);
        let run = || {
            let (mut m, mut signed) = (Moments::new(&g, &keys()[1..]), 0);
            for pool in 0..12 {
                let (mut s, mut b) = (Session::start(&vec![g.clone(); 8], keys, pool, 40)?, 0);
                for _ in 0..10 {
                    let (block, called) = s.next(&mut b)?;
                    m.add(&g, &s.release(&block, &called).expect("party 0 answers"));
                    signed += s.signed(&called) as usize;
                }
            }
            let share = off(&g, &m.column(), &keys()[0].tested.rest.x);
            Ok::<_, glaze::session::Abort>(format!(
                "{signed} of 120 calls sign; off the line: column {share:.2}"
            ))
        };
        let outcome = run().unwrap_or_else(|why| format!("the pool ends, {why:?}"));
        report(&format!("sessions, tested at row {tested}, pool at row 17"), &outcome, expected);
    }
}

/// Whether the centres on row 20 are those of section 9 of the specification, and a built nonce lies beside them.
fn vectors() -> bool {
    let mut d = Draw::new("glaze/test-g", &[]);
    let g: Vec<i128> =
        (0..128).flat_map(|_| <[i128; 2]>::from(quick::pair(&mut d))).map(|v| v << 32).collect();
    let row = list::row(20).unwrap();
    let (derived, stream) = (params::derive(&row), || Draw::new("glaze/test-n0", &[]));
    let tested =
        key::test(&row, &derived, Rest { x: lines::test_rest(row.format, [12, 2]), scale: 1 }).unwrap();
    let samplers = Samplers::new(&derived);
    let centres = nonce::centres(&tested, &g, &samplers.draw(&mut stream()));
    let built = nonce::build(&mut stream(), &samplers, &lines::public(row.format), &tested, &g);
    let near = |(y, c): (&i64, &i128)| (*y as i128 - (c >> 64)).abs() <= 225;
    let digest = lines::digest(centres.iter().flatten().map(|&v| (v + (1 << 39)) >> 40));
    lines::printed(&format!("20 {digest}"))
        && built.y.iter().flatten().zip(centres.iter().flatten()).all(near)
}

/// All parties run one build on row 17. The variants miss the third variance at one place.
#[test]
fn the_third_variance() {
    let key = deal();
    let g = Arc::new(group(&key, 17));
    report("the vectors of the nonce", if vectors() { "pass" } else { "fail" }, "pass");
    report("row 17", &signatures(&vec![g.clone(); 8], || key.keys(17), 4), "4 of 4 calls sign");
    let control = "column 0.95, 0.95; least eigenvector 0.96, 0.95";
    report("off the line", &shares(&g, &key.keys(17)), control);
}
