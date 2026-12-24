//! Altered headers and aggregates cause no panic, and none is accepted.
mod common;
use aggregate_vectors::{Json, cases, entries, file};
use aggregate_verify::*;
use common::*;
use harness::hostile::{Watch, campaign};
use harness::{Meter, To};

#[global_allocator]
static WATCH: Watch = Watch;

/// Each cut within the first 2,800 bytes is refused, and the whole is accepted.
fn bears_cuts<T>(aggregate: &[u8], verify: impl Fn(&[u8]) -> Result<T, Refusal>) {
    assert!(
        (0..aggregate.len().min(2800)).all(|len| verify(&aggregate[..len]).is_err())
            && verify(aggregate).is_ok()
    )
}

/// Delivers a header and then an aggregate to one verifier.
fn bears<S: Sync>(
    form: &str,
    (list, name): (&str, &str),
    open: Open,
    load: fn(&Header) -> S,
    verify: fn(&S, &Header, &Message, &[u8]) -> Result<Signers, Refusal>,
) {
    let (header, aggregate, id) = (file(form, "header", list), file(form, "aggregate", name), id(form, list));
    let (systems, m) = (load(&open(&header, &id).unwrap()), Message::new(b"cases", &[0x5e; 32]).unwrap());
    let honest = open(&header, &id).unwrap();
    bears_cuts(&aggregate, |b| verify(&systems, &honest, &m, b));
    let report = campaign(
        || Meter::new(1),
        |meter, _| {
            let opened = meter.deliver(&[0], &mut [()], To::All(&header), |_, _, b| open(b, &id)).remove(0);
            let h = opened.map_err(|e| format!("{e:?}"))?;
            let check = |_, _: &mut (), b: &[u8]| verify(&systems, &h, &m, b);
            meter.deliver(&[0], &mut [()], To::All(&aggregate), check).remove(0).map_err(|e| format!("{e:?}"))
        },
    );
    report.assert_clean();
    assert!(report.borne.is_empty(), "{:?}", report.borne)
}

/// Delivers bytes to one call.
fn bears_bytes<T: Send>(bytes: &[u8], call: impl Fn(&[u8]) -> Result<T, Refusal> + Sync) {
    bears_cuts(bytes, &call);
    let report = campaign(
        || Meter::new(1),
        |meter, _| meter.deliver(&[0], &mut [()], To::All(bytes), |_, _, b| call(b)).remove(0),
    );
    report.assert_clean();
    assert!(report.borne.is_empty(), "{:?}", report.borne)
}

#[test]
fn two_layer() {
    use aggregate_verify::two_layer::*;
    bears("two-layer", ("256", "16"), open, load_for, |s, h, m, b| verify(s, h, m, b, ANY));
    bears("two-layer", ("253", "four"), open, load_for, |s, h, m, b| verify(s, h, m, b, ANY))
}
#[test]
fn ring() {
    use aggregate_verify::ring::*;
    bears("ring", ("256", "17"), open, load_for, |s, h, m, b| verify(s, h, m, b, ANY))
}
#[test]
fn tree() {
    use aggregate_verify::tree::*;
    bears("tree", ("256", "157"), open, load_for, |s, h, m, b| verify(s, h, m, b, ANY, DEFAULT_DEPTH))
}
#[test]
fn level3() {
    use aggregate_verify::level3::*;
    bears("level3", ("256", "61"), open, load_for, |s, h, m, b| verify(s, h, m, b, ANY))
}
#[test]
fn any_keys() {
    use aggregate_verify::any_keys::{load, verify};
    let (all, systems) = (cases("any-keys"), load());
    for name in ["109", "four"] {
        let valid = |c: &&Json| c.get("aggregate").text() == name && c.get("verdict").text() == "accept";
        let case = all.get("cases").list().iter().find(valid).unwrap();
        let held = entries(all.get("key_seed").number().unwrap(), case.get("entries"));
        let held: Vec<_> = held.iter().map(|(key, t)| entry(key, t).unwrap()).collect();
        let held: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
        bears_bytes(&file("any-keys", "aggregate", name), |b| verify(&systems, &held, b))
    }
}
#[test]
fn pair_lists_of_two_layer() {
    use aggregate_verify::two_layer::*;
    let all = cases("two-layer");
    let valid = |c: &&Json| c.get("aggregate").text() == "pair" && c.get("verdict").text() == "accept";
    let lists = pair_lists("two-layer", all.get("list_cases").list().iter().find(valid).unwrap());
    let h = open(&file("two-layer", "header", "253"), &id("two-layer", "253")).unwrap();
    let systems = load_for(&h);
    bears_bytes(&file("two-layer", "aggregate", "pair"), |b| verify_each(&systems, &h, &lists, b))
}
/// A changed header that comes with its own identifier opens or not, and the aggregate is refused under it.
#[test]
fn headers_under_their_own_identifiers() {
    use aggregate_verify::two_layer::*;
    let (header, aggregate) = (file("two-layer", "header", "253"), file("two-layer", "aggregate", "one"));
    let (systems, m) = (load(&[18]), Message::new(b"cases", &[0x5e; 32]).unwrap());
    bears_bytes(&header, |b| {
        let words: Vec<_> = b.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        let id = Id::trusted(&bytes_of(&aggregate_hash::list_id(&aggregate_hash::One, &words))).unwrap();
        verify(&systems, &open(b, &id).map_err(|_| Refusal::Unsupported)?, &m, &aggregate, ANY)
    })
}
