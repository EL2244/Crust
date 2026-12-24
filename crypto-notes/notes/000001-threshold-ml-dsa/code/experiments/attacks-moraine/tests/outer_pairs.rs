//! A pair list that names an index twice, over a stored aggregate of four signatures on four messages. With no test on
//! the order, verify returns each index once with the message at its place, so the later messages shift by one, and
//! it counts the weight of the repeated index twice. The reference verifier refuses the list at step 5, and returns it
//! as given where that step compares sets.
#[path = "../../../aggregate/verify/tests/common/mod.rs"]
mod common;
use aggregate_reference::{aggregate, register, tables};
use aggregate_vectors::{Text, cases, file, pairs};
use aggregate_verify::{PairList, prover, two_layer};
use attacks_moraine::report;

#[test]
fn twice() {
    let all = cases("two-layer");
    let accepted = |c: &&aggregate_vectors::Json| {
        c.get("aggregate").text() == "zeros" && c.get("verdict").text() == "accept"
    };
    let case = all.get("list_cases").list().iter().find(accepted).unwrap();
    let (signed, bytes) =
        (pairs("two-layer", &case.get("lists").list()[0]), file("two-layer", "aggregate", "zeros"));
    let (header, id) = (file("two-layer", "header", "253"), file("two-layer", "id", "253"));

    let opened = two_layer::open(&header, &common::id("two-layer", "253")).unwrap();
    let systems = two_layer::load(&bytes[..1]);
    let pin = prover::pins_module().iter().find(|p| p.class == bytes[0]).unwrap();
    let tied = [tables::load(&prover::plain_terms(&pin.pin).unwrap()).unwrap()];
    let again = register::open(&header, &id.try_into().unwrap()).unwrap();
    let unsigned = |index: u32, m: &[u8]| !signed.iter().any(|p| p.0 == index && p.1.formatted() == m);

    let judge = |play: &str, list: Vec<(u32, Text)>, as_built: [&str; 2]| {
        let one = match PairList::new(list.iter().map(|p| (p.0, common::message(&p.1)))) {
            Err(e) => format!("{e:?}"),
            Ok(list) => match two_layer::verify_each(&systems, &opened, &[list], &bytes) {
                Err(e) => format!("{e:?}"),
                Ok(s) => {
                    let forged = s[0].pairs().filter(|p| unsigned(p.0, prover::bytes_of(&p.1))).map(|p| p.0);
                    let (all, forged) = (s[0].pairs().count(), forged.collect::<Vec<_>>());
                    format!("{all} pairs of weight {}, not signed at {forged:?}", s[0].weight())
                }
            },
        };
        report(&format!("{play}, verify"), &one, as_built[0]);
        let texts: Vec<_> = list.iter().map(|p| (p.0 as usize, p.1.formatted())).collect();
        let texts: Vec<_> = texts.iter().map(|p| (p.0, &p.1[..])).collect();
        let two = match aggregate::verify_each(&again, &tied, &[&texts], &bytes) {
            Err(e) => format!("{e:?}"),
            Ok(s) => {
                let forged: Vec<_> = s.iter().filter(|p| unsigned(p.0 as u32, p.1)).map(|p| p.0).collect();
                format!("{} pairs, not signed at {forged:?}", s.len())
            }
        };
        report(&format!("{play}, reference"), &two, as_built[1])
    };

    let other = Text { form: "pure".into(), ctx: vec![], body: b"no key signed this".to_vec() };
    let with = |at: usize| [&signed[..at], &[(signed[0].0, other.clone())], &signed[at..]].concat();
    let refused = ["BadPairList", "Unsupported"];
    judge(
        "the signed list",
        signed.clone(),
        ["4 pairs of weight 9, not signed at []", "4 pairs, not signed at []"],
    );
    judge("the first index again, on another message", with(1), refused);
    judge("control, the other message first", with(0), refused)
}
