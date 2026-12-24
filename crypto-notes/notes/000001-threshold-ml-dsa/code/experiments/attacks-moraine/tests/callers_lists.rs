//! Intake, lists, salts and loaded systems, through the calls of the verifier alone.
#[path = "callers_kit/near.rs"]
mod near;
#[path = "callers_kit/parties.rs"]
#[allow(dead_code, reason = "the plays on votes run in callers")]
mod parties;

use aggregate_verify::{Id, ListError, Message, Need, PublicKey, Salt, level3, ring, tree, two_layer};
use attacks_moraine::{Pool, report};
use core::num::NonZeroU64;
use mldsa::keccak::Xof;
use parties::{Intake, Party, Rule, copy};

type List = Vec<(PublicKey, NonZeroU64)>;
fn list(keys: &[[u8; 1952]]) -> List {
    keys.iter().map(|k| (PublicKey::new(k), NonZeroU64::MIN)).collect()
}
fn stock(n: usize) -> Vec<[u8; 1952]> {
    (0..n).map(|i| aggregate_vectors::signer(3, i).public_key().try_into().unwrap()).collect()
}
fn told<T>(r: Result<T, ListError>) -> String {
    r.map_or_else(|e| format!("refused, {e:?}"), |_| "passes".into())
}

/// The stored pair: two keys of one maker with one address of 64 bits. The mean of such a search is 2^32.3 calls, and
/// about one search in fifteen takes as long as the stored one.
#[test]
fn two_keys_with_one_address() {
    let (near, pair) = near::stored();
    let keys = pair.map(|x| near.key(x));
    let [a, b] = keys.map(|k| format!("{:016x}", near::address(&k)));
    report("the stored keys differ", &(keys[0] != keys[1]).to_string(), "true");
    report("their addresses", &format!("{a} {b}"), "fd719d8cf7a7515e fd719d8cf7a7515e");
    let signs = |i: usize| harness::stock::verifies(&keys[i], b"", b"m", &near.sign(pair[i], b"", b"m"));
    report("three stock verifiers take a signature under each", &(signs(0) && signs(1)).to_string(), "true");
    let crossed = harness::stock::verifies(&keys[1], b"", b"m", &near.sign(pair[0], b"", b"m"));
    report("a signature under one serves the other", &crossed.to_string(), "false");
    let (honest, salt) = (stock(3), Salt::Drawn([1; 56]));
    for (what, added, want) in [
        ("both stored keys", &keys[..], "refused, SameAddress(3, 4)"),
        ("a copy of the first", &honest[..1], "refused, Duplicate(0, 3)"),
    ] {
        let all = list(&[&honest[..], added].concat());
        let forms = [two_layer::register, ring::register, tree::register, level3::register];
        for (form, register) in ["two layers", "ring", "tree", "near category 3"].iter().zip(forms) {
            report(
                &format!("Register, {form}, three honest keys and {what}"),
                &told(register(&all, salt, &Pool)),
                want,
            )
        }
    }
    let one = list(&[&honest[..], &keys[..1]].concat());
    let outcome = told(two_layer::register(&one, salt, &Pool));
    report("Register, two layers, three honest keys and one stored key", &outcome, "passes");
}

/// The search of the example, on addresses cut short. Its mean is 1.25 times the root of the count of addresses, and
/// the mean of 100 searches spreads by 0.07.
#[test]
fn the_search_follows_the_root() {
    for bits in [32, 36, 40] {
        let calls = |seed| {
            let near = near::Near::new(&[seed; 32]);
            let (a, b, calls) = near.search(bits, rayon::current_num_threads());
            let gap = near::address(&near.key(a)) ^ near::address(&near.key(b));
            assert!(a != b && gap.trailing_zeros() >= bits);
            calls
        };
        let ratio = (0..100).map(calls).sum::<u64>() as f64 / 100.0 / 2f64.powi(bits as i32 / 2);
        println!("play: {bits} bits: the mean of 100 searches is {ratio:.2} times 2^{} calls", bits / 2);
        assert!(ratio > 1.05 && ratio < 1.45)
    }
}

fn owner(listed: bool) -> &'static str {
    if listed { "the owner is listed" } else { "the owner is kept out" }
}

/// x1 enters a copy of the key of h1, before h1 or after it.
#[test]
fn a_copy_at_intake() {
    let [h1, x1] = ["h1", "x1"].map(Party::new);
    let enter = |intake: &mut Intake| intake.enter("h1", &h1.key, &h1.enter(intake.rules, "h1", "here"));
    use Rule::*;
    for (asks, dropped) in [(true, None), (false, None)]
        .into_iter()
        .chain([EntrySender, EntryIntake, EntryReserved, EntryFromBirth].map(|r| (true, Some(r))))
    {
        let mut intake = Intake::new(asks, dropped);
        copy(&mut intake, &h1, &x1);
        let signature = if asks { "a signature" } else { "no signature" };
        let rule = dropped.map_or(String::new(), |r| format!(", {r:?} dropped"));
        let name = format!("a copy that comes first, intake asks for {signature}{rule}");
        report(&name, owner(enter(&mut intake)), owner(asks && dropped.is_none()))
    }
    for (dropped, want) in [(None, "passes"), (Some(Address), "refused, Duplicate(0, 1)")] {
        let mut intake = Intake::new(false, dropped);
        assert!(enter(&mut intake));
        copy(&mut intake, &h1, &x1);
        let outcome = told(two_layer::register(&list(&intake.keys()), Salt::Hashed, &Pool));
        let rule = if dropped.is_none() { "refuses" } else { "takes" };
        report(
            &format!("a later copy, no signature, intake {rule} a taken address, Register"),
            &outcome,
            want,
        )
    }
}

/// An intake that asks for signatures reads addresses of 24 bits. x1 finds a key of its own at the address of h1.
#[test]
fn a_key_at_a_given_address() {
    let (h1, near, mask) = (Party::new("h1"), near::Near::new(&[8; 32]), (1 << 24) - 1);
    let x = near.hit(near::address(&h1.key), mask);
    println!(
        "play: a key at the address of h1, cut to 24 bits: found after 2^{:.1} calls",
        (x as f64).log2()
    );
    let run = |steps: &[&str], keeps: bool| {
        let mut intake = Intake { mask, ..Intake::new(true, None) };
        let (r, entry) = (intake.rules, intake.rules.entry("x1", "here"));
        for step in steps {
            match *step {
                "h1" => drop(intake.enter("h1", &h1.key, &h1.enter(r, "h1", "here"))),
                "x1" => drop(intake.enter("x1", &near.key(x), &near.sign(x, &entry.ctx, &entry.body))),
                _ => intake.lines.retain(|l| keeps || l.0 != "h1"),
            }
        }
        format!("listed: {}", intake.lines.iter().map(|l| l.0).collect::<Vec<_>>().join(", "))
    };
    report("the owner h1 comes first", &run(&["h1", "x1"], true), "listed: h1");
    report("the found key comes first", &run(&["x1", "h1"], true), "listed: x1");
    let again = ["h1", "leaves", "x1", "h1"];
    report("the owner leaves and returns, its address kept", &run(&again, true), "listed: h1");
    report("the owner leaves and returns, its address given up", &run(&again, false), "listed: x1");
}

/// A source calls a salt drawn. An auditor with the keys opens its header and runs Rebuild.
#[test]
fn salts_that_nobody_drew() {
    let keys = stock(3);
    let (all, trs): (_, Vec<_>) = (list(&keys), keys.iter().map(|k| mldsa::hash::tr(k)).collect());
    let hashed = aggregate_reference::oracle::salt_of_list(&trs);
    let mut own = [0; 56];
    Xof::shake256().with(b"a label of the source").with(trs.as_flattened()).finish().squeeze(&mut own);
    let mut turned = hashed;
    turned[0] ^= 1;
    let constant = two_layer::register(&all, Salt::Drawn([0; 56]), &Pool).unwrap();
    let audit = told(two_layer::rebuild(&all, constant.header(), &Pool));
    report("two layers, a constant salt, Rebuild", &audit, "passes");
    let again = two_layer::register(&all, Salt::Hashed, &Pool).unwrap();
    let formed = two_layer::register(&all, Salt::Drawn(hashed), &Pool).unwrap();
    for (what, given, want) in
        [("constant", constant, "another identifier"), ("hashed", formed, "the same identifier")]
    {
        let same =
            if again.header() == given.header() { "the same identifier" } else { "another identifier" };
        report(
            &format!("two layers, a {what} salt, Register by an auditor who expects a hashed one"),
            same,
            want,
        )
    }
    report(
        "near category 3, the kind hashed",
        &told(level3::register(&all, Salt::Hashed, &Pool)),
        "refused, SaltKind",
    );
    for (what, salt, want) in [
        ("the salt hashed from the list under the byte 0x7d", hashed, "refused, OtherHeader"),
        ("that salt with its first bit changed", turned, "passes"),
        ("a hash of the list under another label", own, "passes"),
        ("a constant salt", [0; 56], "passes"),
    ] {
        let made = level3::register(&all, Salt::Drawn(salt), &Pool).unwrap();
        let audit = told(level3::rebuild(&all, made.header(), &Pool));
        report(&format!("near category 3, {what}, Rebuild"), &audit, want)
    }
}

/// The aggregator picks the system byte. Two callers check one published aggregate, and one of them holds a part
/// of the systems.
#[test]
fn verdicts_differ_on_a_part_of_the_systems() {
    let file = |kind, name| aggregate_vectors::file("two-layer", kind, name);
    let header = two_layer::open(&file("header", "256"), &Id::trusted(&file("id", "256")).unwrap()).unwrap();
    let (bytes, m) = (file("aggregate", "16"), Message::new(b"cases", &[0x5e; 32]).unwrap());
    let check = |systems: &two_layer::Systems, waits: bool| match waits && !systems.serves(&header) {
        true => "no check".to_string(),
        false => match two_layer::verify(systems, &header, &m, &bytes, Need::MoreThan(1, 2)) {
            Ok(signers) => format!("accepted, weight {}", signers.weight()),
            Err(e) => format!("refused, {e:?}"),
        },
    };
    let (whole, part) = (two_layer::load_for(&header), two_layer::load(&[18, 20, 22]));
    report("all systems of the class", &check(&whole, true), "accepted, weight 171");
    report("three of four systems, the caller waits for all", &check(&part, true), "no check");
    report("three of four systems, the caller checks", &check(&part, false), "refused, Unsupported");
}
