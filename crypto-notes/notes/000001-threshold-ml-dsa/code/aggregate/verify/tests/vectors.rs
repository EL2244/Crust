//! Each case of the shared vectors gives its verdict, and each refused proof names the check that the case names.
mod common;
use aggregate_vectors::{Json, Text, cases, changed, entries, file, listed_from, pairs, signer};
use aggregate_verify::*;
use common::*;
use core::num::NonZeroU64;
use std::collections::BTreeMap;

fn agrees(case: &Json, verdict: (String, String)) {
    let want = (case.get("verdict").text().to_string(), case.get("failure").text().to_string());
    assert_eq!(verdict, want, "{}", case.get("case").text())
}

/// Runs the cases on one message. Systems are loaded once for each size class.
fn one_message<S>(
    (form, count): (&str, usize),
    open: Open,
    load: fn(&Header) -> S,
    verify: impl Fn(&S, &Header, &Message, &[u8], &Json) -> Result<Signers, Refusal>,
) {
    let mut loaded = BTreeMap::new();
    for c in cases(form).counted("cases", count) {
        let header = match open(&changed(form, "header", c), &id(form, c.get("id").text())) {
            Ok(header) => header,
            Err(e) => {
                agrees(c, (format!("open {e:?}"), String::new()));
                continue;
            }
        };
        let systems = loaded.entry(prover::lc(&header)).or_insert_with(|| load(&header));
        match verify(systems, &header, &message(&Text::of_case(c)), &changed(form, "aggregate", c), c) {
            Err(e) => agrees(c, words(e)),
            Ok(s) => {
                agrees(c, ("accept".into(), String::new()));
                let all: Vec<u64> = s.indices().map(u64::from).collect();
                let got = [all.len() as u64, s.weight(), all[0], all[all.len() - 1], all.iter().sum()];
                assert_eq!(
                    got,
                    ["signers", "weight", "first", "last", "sum"].map(|k| c.get(k).number().unwrap())
                )
            }
        }
    }
}

type Each<S> = fn(&S, &Header, &[PairList], &[u8]) -> Result<Vec<Signers>, Refusal>;

fn on_lists<S>((form, count): (&str, usize), open: Open, load: fn(&Header) -> S, verify: Each<S>) {
    let mut loaded = BTreeMap::new();
    for c in cases(form).counted("list_cases", count) {
        let name = c.get("header").text();
        let header = open(&file(form, "header", name), &id(form, name)).unwrap();
        let systems = loaded.entry(prover::lc(&header)).or_insert_with(|| load(&header));
        match verify(systems, &header, &pair_lists(form, c), &changed(form, "aggregate", c)) {
            Err(e) => agrees(c, words(e)),
            Ok(all) => {
                agrees(c, ("accept".into(), String::new()));
                let numbers = |key| c.get(key).list().iter().map(|x| x.number().unwrap()).collect::<Vec<_>>();
                assert!(all.iter().map(|s| s.indices().count() as u64).eq(numbers("signers")));
                assert!(all.iter().map(Signers::weight).eq(numbers("weights")));
                for (s, l) in all.iter().zip(c.get("lists").list()) {
                    assert!(s.indices().eq(pairs(form, l).iter().map(|p| p.0)));
                    assert!(s.pairs().eq(pairs(form, l).iter().map(|p| (p.0, message(&p.1)))))
                }
            }
        }
    }
}

#[test]
fn two_layer_on_one_message() {
    use two_layer::*;
    one_message(("two-layer", 127), open, load_for, |s, h, m, b, c| verify(s, h, m, b, need(c)))
}
#[test]
fn two_layer_on_pair_lists() {
    on_lists(("two-layer", 45), two_layer::open, two_layer::load_for, two_layer::verify_each)
}
#[test]
fn ring() {
    use aggregate_verify::ring::*;
    one_message(("ring", 25), open, load_for, |s, h, m, b, c| verify(s, h, m, b, need(c)));
    on_lists(("ring", 8), open, load_for, verify_each)
}
#[test]
fn tree() {
    use aggregate_verify::tree::*;
    let depth = |c: &Json| c.get("max_depth").index() as u8;
    one_message(("tree", 43), open, load_for, |s, h, m, b, c| verify(s, h, m, b, need(c), depth(c)))
}
#[test]
fn level3() {
    use aggregate_verify::level3::*;
    one_message(("level3", 36), open, load_for, |s, h, m, b, c| verify(s, h, m, b, need(c)))
}

#[test]
fn any_keys() {
    use aggregate_verify::any_keys::{load, verify};
    let (all, systems) = (cases("any-keys"), load());
    for c in all.counted("cases", 71) {
        let listed = entries(all.get("key_seed").number().unwrap(), c.get("entries"));
        let verdict = match listed.iter().map(|(key, t)| entry(key, t)).collect::<Result<Vec<_>, &str>>() {
            Err(e) => (e.into(), String::new()),
            Ok(held) => {
                let held: Vec<_> = held.iter().map(|x| (&x.0, &x.1)).collect();
                let got = verify(&systems, &held, &changed("any-keys", "aggregate", c));
                got.map_or_else(words, |()| ("accept".into(), String::new()))
            }
        };
        agrees(c, verdict)
    }
}

/// Each list here is refused before any table is built. The tests of registration hold the twins.
#[test]
fn refused_lists() {
    let seeded: Vec<_> = std::thread::scope(|s| {
        let part = |k: usize| {
            move || (k * 2041..(k + 1) * 2041).map(|i| signer(21, i).public_key()).collect::<Vec<_>>()
        };
        let parts: Vec<_> = (0..8).map(|k| s.spawn(part(k))).collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    });
    type Register = fn(&[(PublicKey, NonZeroU64)], Salt, &Threads) -> Result<KeyList, ListError>;
    let calls: [(&str, Register, usize); 3] = [
        ("two-layer", two_layer::register, 20_000),
        ("ring", ring::register, 20_000),
        ("ring", tree::register, 100),
    ];
    for (form, register, below) in calls {
        let all = cases(form);
        assert_eq!(all.get("key_seed").number(), Some(21));
        for c in all.counted("registrations", 12).iter().filter(|c| c.get("n").index() < below) {
            let weight = NonZeroU64::new(c.get("weight").text().parse().unwrap()).unwrap();
            let key = |k: &Vec<u8>| (PublicKey::new(k[..].try_into().unwrap()), weight);
            let list: Vec<_> = listed_from(&seeded, c).iter().map(key).collect();
            let got = register(&list, Salt::Hashed, &Threads).unwrap_err();
            assert_eq!(format!("{got:?}"), c.get("verdict").text(), "{}", c.get("case").text())
        }
    }
}

#[test]
fn pair_lists_rise() {
    let m = Message::new(b"", b"m").unwrap();
    for form in ["two-layer", "ring"] {
        for c in cases(form).counted("index_lists", 7) {
            let list = PairList::new(c.get("signers").list().iter().map(|i| (i.index() as u32, &m)));
            let got = list.map_or_else(|e| format!("{e:?}"), |_| "accept".into());
            assert_eq!(got, c.get("verdict").text(), "{}", c.get("case").text())
        }
    }
}

/// Each header holds the count, the salt and the weights that its entry names. Weights repeat in their order.
#[test]
fn headers_are_as_listed() {
    for ((form, version, _, open), count) in LISTED.into_iter().zip([7, 3, 3, 2]) {
        for c in cases(form).counted("headers", count) {
            let (name, n, w) = (c.get("name").text(), c.get("n").index(), c.get("weights").list());
            let bytes = open(&file(form, "header", name), &id(form, name)).unwrap().to_bytes();
            let weights: Vec<u64> = (0..n).map(|i| w[i % w.len()].number().unwrap()).collect();
            let listed = if weights.iter().all(|&x| x == 1) { &[][..] } else { &weights[..] };
            let want = bytes_of(&header_words(version, n as u64, listed));
            assert!(bytes[..8] == want[..8] && bytes[120..] == want[120..], "{form} {name}");
            assert_eq!(bytes[64..120], c.get("salt_bytes").bytes())
        }
    }
}

/// The message digests md, and the message table MM of one inner proof. The reference verifier also runs Msg.
#[test]
fn answers_on_messages() {
    let point =
        |n: u64, first: u64| (0..n).map(|i| [0, 1, 2, 3].map(|l| 4 * i + first + l)).collect::<Vec<_>>();
    for ((form, version, _, open), count) in LISTED.into_iter().zip([13, 7]) {
        let mut words = header_words(version, 1024, &[]);
        words[8..].copy_from_slice(
            &[0, 1, 2, 3, 4, 5, 6].map(|i| 0x0706_0504_0302_0100 + i * 0x0808_0808_0808_0808),
        );
        let h = opened(open, &words).unwrap();
        for c in cases(form).counted("answers", count) {
            let run = |r: &Json| vec![message(&Text::of(&r.list()[1..])); r.list()[0].index()];
            let list: Vec<_> = c.get("runs").list()[0].list().iter().flat_map(run).collect();
            let got = match c.get("what").text() {
                "md" => prover::message_digest(&h, &list).unwrap().to_vec(),
                "MM" => prover::message_table_value(prover::version(&h), &list, &point(8, 2), &point(20, 82))
                    .unwrap()
                    .to_vec(),
                _ => continue,
            };
            assert_eq!(bytes_of(&got), c.get("value").bytes(), "{form} {}", c.get("case").text())
        }
    }
}

#[test]
fn answers_on_records() {
    use prover::any;
    let all = cases("any-keys");
    for c in all.counted("answers", 8) {
        let list = |l: &Json| {
            let listed = entries(all.get("key_seed").number().unwrap(), l);
            let held: Vec<_> = listed.iter().map(|(key, t)| entry(key, t).unwrap()).collect();
            let rows = any::rows(&held.iter().map(|x| (&x.0, &x.1)).collect::<Vec<_>>());
            let mut order: Vec<_> = rows.iter().zip(&held).collect();
            order.sort_by(|a, b| any::order(a.0, b.0));
            let salt = any::inner_salt(order.iter().map(|x| &x.1.0));
            (order.iter().map(|x| *x.0).collect::<Vec<_>>(), salt)
        };
        let lists: Vec<_> = c.get("lists").list().iter().map(list).collect();
        let (rows, salt) = &lists[0];
        let got = match c.get("what").text() {
            "record" => rows[0].to_vec(),
            "salt" => salt.to_vec(),
            "md" => {
                let cleared = core::array::from_fn(|i| if i == 5 { salt[i] & !31 } else { salt[i] });
                any::message_digest(&cleared, rows).unwrap().to_vec()
            }
            _ => any::named(&lists.iter().map(|l| l.1).collect::<Vec<_>>()).0.to_vec(),
        };
        assert_eq!(bytes_of(&got), c.get("value").bytes(), "{}", c.get("case").text())
    }
}
