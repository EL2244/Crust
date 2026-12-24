//! Verify and VerifyEach on the cases of the vectors: each verdict, and the check that refuses.
mod common;
use aggregate_reference::Refusal;
use aggregate_reference::aggregate::{Need, verify, verify_each};
use aggregate_reference::constants::{SYSTEM_BYTES, system};
use aggregate_reference::field::{E4, Field};
use aggregate_reference::message::{PairList, digest, is_message, is_pair_list, mm, msg, table};
use aggregate_reference::oracle::bytes_of;
use aggregate_reference::outer::{nonce_bits, outer_verify};
use aggregate_reference::register::{Header, open, salt_words};
use aggregate_reference::tables::{Tied, load};
use aggregate_vectors::{Json, Text, cases, changed, pairs};
use common::{FORM, file, header, header_bytes, opened, signed, term_list};
use std::sync::OnceLock;

/// M' of a form (0 pure, 1 SHA-512, 2 SHA3-512, 3 SHAKE256), a context and a body.
fn message(form: usize, ctx: &[u8], body: &[u8]) -> Vec<u8> {
    Text { form: aggregate_vectors::MESSAGE_FORMS[form].into(), ctx: ctx.into(), body: body.into() }
        .formatted()
}

#[test]
fn nonce_block_sizes() {
    let nb = [4462, 4453, 4897, 4892, 4462, 4453, 4894, 4887, 4457, 4457, 4897, 4892];
    for i in 0..12 {
        assert_eq!(nonce_bits(&system(SYSTEM_BYTES[i]).unwrap()), nb[i], "system {}", SYSTEM_BYTES[i]);
    }
    let mut other = system(16).unwrap();
    other.gm += 1;
    assert_ne!(nonce_bits(&other), nb[0], "control: one more bit of grinding");
}

#[test]
fn forms_of_messages() {
    let digest = [7u8; 64];
    assert!(is_message(&message(0, b"", b"")) && is_message(&message(0, b"ab", &[1; 203])));
    assert!(!is_message(&message(0, b"ab", &[1; 204])), "208 bytes");
    assert!(is_message(&[0, 3, 1, 2, 3]) && !is_message(&[0, 4, 1, 2, 3]), "a context past the end");
    assert!(!is_message(&[]) && !is_message(&[0]) && !is_message(&[2, 0]));
    for form in 1..4 {
        assert!(is_message(&message(form, b"ab", &digest)));
        assert!(!is_message(&message(form, b"ab", &digest[..63])), "a short digest");
    }
    let mut other = message(1, b"", &digest);
    other[12] = 0x01;
    assert!(!is_message(&other), "the identifier of SHA-256");
}

/// Step 1 refuses with Unsupported. Each twin passes it and stops at step 2, since it has no byte.
#[test]
fn malformed_arguments() {
    let header = opened(&header_bytes(7, &[])).unwrap();
    let (m, bad): (&[u8], &[u8]) = (&[0, 0], &[2, 0]);
    let one = |message, need| verify(&header, &[], message, &[], need).unwrap_err();
    assert_eq!(one(m, Need::AtLeast(1)), Refusal::Length);
    assert_eq!(one(m, Need::AtLeast(0)), Refusal::Unsupported);
    assert_eq!(one(m, Need::Above(0, 1)), Refusal::Length);
    assert_eq!(one(m, Need::Above(0, 0)), Refusal::Unsupported);
    assert_eq!(one(bad, Need::AtLeast(1)), Refusal::Unsupported);
    let each = |lists: &[PairList]| verify_each(&header, &[], lists, &[]).unwrap_err();
    let list: PairList = &[(0, m), (6, m)];
    assert_eq!(each(&[list; 4]), Refusal::Length);
    assert_eq!(each(&[list; 5]), Refusal::Unsupported);
    assert_eq!(each(&[]), Refusal::Unsupported);
    assert_eq!(each(&[&[]]), Refusal::Unsupported);
    assert_eq!(each(&[&[(0, m), (7, m)]]), Refusal::Unsupported);
    assert_eq!(each(&[&[(3, m), (3, m)]]), Refusal::Unsupported);
    assert_eq!(each(&[&[(4, m), (3, m)]]), Refusal::Unsupported);
    assert_eq!(each(&[&[(3, m), (4, bad)]]), Refusal::Unsupported);
}

/// The bytes of an aggregate with no proof: the system byte, and entries (sh + 16 pl, offsets) with bitmaps of bw bytes.
fn entries(system: u8, bw: usize, list: &[(u8, &[usize])]) -> Vec<u8> {
    let mut b = vec![system];
    for (byte, offsets) in list {
        let mut bitmap = vec![0u8; bw];
        for o in *offsets {
            bitmap[o / 8] |= 1 << (o % 8);
        }
        b.push(*byte);
        b.extend(bitmap);
    }
    b
}

/// Steps 2 to 5. Each twin passes them and stops at step 6, since too few words follow its entries.
#[test]
fn steps_before_the_proof() {
    let (m, passed): (&[u8], _) = (&[0, 0], Refusal::Proof("accumulator words"));
    let header = opened(&header_bytes(250, &[])).unwrap();
    let one = |bytes: &[u8], need| verify(&header, &[], m, bytes, need).unwrap_err();
    let any = Need::AtLeast(1);
    let good = entries(16, 32, &[(0, &[3])]);
    assert_eq!(one(&good, any), passed);
    assert_eq!(one(&entries(24, 32, &[(0, &[3])]), any), Refusal::Proof("system byte"));
    assert_eq!(one(&entries(17, 32, &[(0, &[3])]), any), Refusal::Proof("system byte"));
    assert_eq!(one(&good[..33], any), Refusal::Length);
    assert_eq!(one(&[&good[..], &[0; 7]].concat(), any), Refusal::Length);
    assert_eq!(one(&[&good[..], &[0; 8]].concat(), any), passed);
    assert_eq!(one(&entries(16, 32, &[(1, &[3])]), any), Refusal::Bitmap, "a shard with no key");
    assert_eq!(one(&entries(16, 32, &[(0, &[249])]), any), passed);
    assert_eq!(one(&entries(16, 32, &[(0, &[250])]), any), Refusal::Bitmap, "a bit from n_sh on");
    assert_eq!(one(&entries(16, 32, &[(0, &[])]), any), Refusal::Bitmap, "no bit");
    let many: Vec<usize> = (0..193).collect();
    assert_eq!(one(&entries(16, 32, &[(0, &many[..192])]), any), passed);
    assert_eq!(one(&entries(16, 32, &[(0, &many)]), any), Refusal::Bitmap, "more than Hmax bits");
    assert_eq!(one(&entries(16, 32, &[(16, &[3])]), any), Refusal::Cover, "another pair list");
    let half = entries(16, 32, &[(0, &many[..125])]);
    assert_eq!(one(&half, Need::AtLeast(125)), passed);
    assert_eq!(one(&half, Need::AtLeast(126)), Refusal::BelowNeed);
    assert_eq!(one(&half, Need::Above(1, 2)), Refusal::BelowNeed, "exactly the fraction");
    assert_eq!(one(&entries(16, 32, &[(0, &many[..126])]), Need::Above(1, 2)), passed);
    let each = |lists: &[PairList], bytes: &[u8]| verify_each(&header, &[], lists, bytes).unwrap_err();
    let two = entries(16, 32, &[(0, &[3, 5])]);
    assert_eq!(each(&[&[(3, m), (5, m)]], &two), passed);
    assert_eq!(each(&[&[(3, m)]], &two), Refusal::Cover, "a named index that is not listed");
    assert_eq!(each(&[&[(3, m), (5, m), (6, m)]], &two), Refusal::Cover, "a listed index that is not named");
    assert_eq!(each(&[&[(3, m), (6, m)]], &two), Refusal::Cover, "another index");
    let four = |last| entries(20, 32, &[(0, &[3]), (0, &[3]), (0, &[3]), (last, &[3])]);
    assert_eq!(each(&[&[(3, m)]], &four(0)), passed);
    assert_eq!(each(&[&[(3, m)]], &four(16)), Refusal::Cover, "no such pair list");
}

/// Section 12: at N = 5,000 the entry with sh = 1, pl = 2 and the indices 4,032 and 4,999.
#[test]
fn the_bytes_of_an_entry() {
    let (m, header): (&[u8], _) = (&[0, 0], opened(&header_bytes(5000, &[])).unwrap());
    let mut entry = vec![0u8; 505];
    (entry[0], entry[1], entry[121]) = (0x21, 0x01, 0x80);
    let bytes = [&entries(52, 504, &[(0, &[0]), (16, &[1])])[..], &entry, &entry].concat();
    let with = |last| {
        verify_each(&header, &[], &[&[(0, m)], &[(1, m)], &[(4032, m), (last, m)]], &bytes).unwrap_err()
    };
    assert_eq!(with(4999), Refusal::Proof("accumulator words"));
    assert_eq!(with(4998), Refusal::Cover);
}

/// A list serves its own systems alone, and OuterVerify takes no statement whose word 0 is not 1.
#[test]
fn the_list_and_the_statement() {
    let (tied, unread) = ([load(&term_list(16)).unwrap()], Err(Refusal::Proof("a read past the end")));
    let outer = |byte, stmt: &[u64]| outer_verify(&system(byte).unwrap(), &tied[0], &[0; 64], stmt, &[]);
    assert_eq!(outer(16, &[1, 65535]), unread);
    assert_eq!(outer(16, &[0, 65535]), Err(Refusal::Unsupported));
    assert_eq!(outer(16, &[1; 256]), unread);
    assert_eq!(outer(16, &[1; 257]), Err(Refusal::Unsupported));
    assert_eq!(outer(24, &[1, 65535]), Err(Refusal::Unsupported), "a system with the same MU and MR");
    let with = |n, byte, bw| {
        let bytes = [entries(byte, bw, &[(0, &[3])]), vec![0; 8 * 172]].concat();
        verify(&opened(&header_bytes(n, &[])).unwrap(), &tied, &[0, 0], &bytes, Need::AtLeast(1)).map(|_| ())
    };
    assert_eq!(with(250, 16, 32), unread);
    assert_eq!(with(300, 24, 38), Err(Refusal::Unsupported));
}

/// The longest aggregate of each class passes step 2, and eight more bytes do not.
#[test]
fn the_longest_lengths() {
    for (n, byte, bw, longest) in [(256, 20, 32, 80_261), (1024, 28, 128, 82_597), (4032, 52, 504, 84_165)] {
        let (header, four) = (opened(&header_bytes(n, &[])).unwrap(), entries(byte, bw, &[(0, &[3][..]); 4]));
        let with = |more: usize| {
            let bytes = [&four[..], &vec![0; longest + 4 * bw + more - four.len()]].concat();
            verify(&header, &[], &[0, 0], &bytes, Need::AtLeast(1)).unwrap_err()
        };
        assert_eq!((with(0), with(8)), (Refusal::Unsupported, Refusal::Length), "{n} keys");
    }
}

/// The term lists that the vectors need, each tied to its small and its fast system.
fn term_lists() -> &'static [Tied] {
    static LISTS: OnceLock<Vec<Tied>> = OnceLock::new();
    LISTS.get_or_init(|| [16, 20, 24, 48, 52].map(|b| load(&term_list(b)).unwrap()).into())
}

/// A refusal as a case names it: the verdict, and for a proof the first check that fails.
fn named(r: Refusal) -> String {
    match r {
        Refusal::Proof("words left") => "Proof length".into(),
        Refusal::Proof(test) => format!("Proof {}", test.replace(' ', "")),
        other => format!("{other:?}"),
    }
}

/// Runs the cases on four threads. Each must give its verdict: the text of an acceptance, or the refusal that it names.
fn run(list: &[Json], accepted: fn(&Json) -> String, one: &(dyn Fn(&Json) -> String + Sync)) {
    std::thread::scope(|s| {
        for part in 0..4 {
            s.spawn(move || {
                for c in list.iter().skip(part).step_by(4) {
                    let want = match c.get("verdict").text() {
                        "accept" => accepted(c),
                        "Proof" => format!("Proof {}", c.get("failure").text().to_lowercase()),
                        other => other.into(),
                    };
                    assert_eq!(one(c), want, "{}", c.get("case").text());
                }
            });
        }
    });
}

/// The weight of a set of indices.
fn weight(header: &Header, indices: impl Iterator<Item = usize>) -> usize {
    indices.map(|i| header.weights()[i] as usize).sum()
}

#[test]
fn cases_of_verify() {
    let all = cases(FORM);
    assert_eq!(all.get("cases").list().len(), 127);
    let accepted = |c: &Json| format!("{} {}", c.get("signers").index(), c.get("weight").index());
    run(all.get("cases").list(), accepted, &|c| {
        let id = file("id", c.get("id").text()).try_into().unwrap();
        let header = match open(&changed(FORM, "header", c), &id) {
            Ok(header) => header,
            Err(r) => return format!("open {r:?}"),
        };
        let n = c.get("need").list();
        let part = |i: usize| u32::try_from(n[i].index()).expect("32 bits");
        let need =
            if n.len() == 2 { Need::AtLeast(n[1].index() as u64) } else { Need::Above(part(1), part(2)) };
        let (message, bytes) = (Text::of_case(c).formatted(), changed(FORM, "aggregate", c));
        match verify(&header, term_lists(), &message, &bytes, need) {
            Ok(s) => format!("{} {}", s.len(), weight(&header, s.into_iter())),
            Err(r) => named(r),
        }
    });
}

#[test]
fn cases_of_verify_each() {
    let all = cases(FORM);
    assert_eq!(all.get("list_cases").list().len(), 45);
    let accepted = |c: &Json| {
        let numbers = |key| c.get(key).list().iter().map(Json::index).collect::<Vec<_>>();
        format!("{:?} {:?}", numbers("signers"), numbers("weights"))
    };
    run(all.get("list_cases").list(), accepted, &|c| {
        let header = header(c.get("header").text());
        let owned = |l: &Json| pairs(FORM, l).into_iter().map(|(i, m)| (i as usize, m.formatted())).collect();
        let owned: Vec<Vec<(usize, Vec<u8>)>> = c.get("lists").list().iter().map(owned).collect();
        let pairs: Vec<Vec<(usize, &[u8])>> =
            owned.iter().map(|l| l.iter().map(|(i, m)| (*i, &m[..])).collect()).collect();
        let lists: Vec<PairList> = pairs.iter().map(|l| &l[..]).collect();
        match verify_each(&header, term_lists(), &lists, &changed(FORM, "aggregate", c)) {
            Ok(accepted) => {
                assert_eq!(accepted, pairs.concat());
                let counts: Vec<usize> = pairs.iter().map(Vec::len).collect();
                let weights: Vec<usize> =
                    pairs.iter().map(|l| weight(&header, l.iter().map(|p| p.0))).collect();
                format!("{counts:?} {weights:?}")
            }
            Err(r) => named(r),
        }
    });
}

/// A message of 208 bytes, M' || 1F || zeros of a signed M', is refused, and so is a call without the system's list.
#[test]
fn a_long_message_and_a_missing_list() {
    let (header, bytes) = (header("256"), file("aggregate", "16"));
    let with = |lists, m: &[u8]| verify(&header, lists, m, &bytes, Need::AtLeast(1)).map(|s| s.len());
    let mut long = [signed(), vec![0x1f]].concat();
    long.resize(208, 0);
    assert_eq!(with(term_lists(), &signed()), Ok(171), "the twin");
    assert_eq!(with(term_lists(), &long), Err(Refusal::Unsupported));
    assert_eq!(with(&term_lists()[1..], &signed()), Err(Refusal::Unsupported));
}

/// The lists of indices of the cases: a bad one is refused at step 1, and a good one is a pair list.
#[test]
fn lists_of_indices() {
    let header = opened(&header_bytes(16_128, &[])).unwrap();
    for c in cases(FORM).get("index_lists").list() {
        let list: Vec<(usize, &[u8])> =
            c.get("signers").list().iter().map(|i| (i.index(), &[0, 0][..])).collect();
        match c.get("verdict").text() {
            "accept" => assert!(is_pair_list(&list)),
            _ => assert_eq!(verify_each(&header, &[], &[&list], &[]), Err(Refusal::Unsupported)),
        }
    }
}

/// The answers of the cases, in full: md, Msg and MM, on the salt and the points of the specifications' answers.
#[test]
fn answers_in_full() {
    let bytes: Vec<u8> = (0..56).collect();
    let salt = salt_words(&aggregate_reference::words_of(&bytes).try_into().unwrap());
    let point = |n: u64, first: u64| -> Vec<E4> {
        (0..n).map(|i| E4::from_words(&[0, 1, 2, 3].map(|l| 4 * i + first + l))).collect()
    };
    let all = cases(FORM);
    for c in all.get("answers").list() {
        let runs = |runs: &Json| -> Vec<Vec<u8>> {
            runs.list()
                .iter()
                .flat_map(|r| vec![Text::of(&r.list()[1..]).formatted(); r.list()[0].index()])
                .collect()
        };
        let owned: Vec<Vec<Vec<u8>>> = c.get("runs").list().iter().map(runs).collect();
        let lists: Vec<Vec<&[u8]>> = owned.iter().map(|l| l.iter().map(|m| &m[..]).collect()).collect();
        let words = match c.get("what").text() {
            "md" => digest(&salt, &lists[0]).to_vec(),
            "MM" => {
                let rest = point(20, 82);
                mm(&point(8, 2), &rest[..6], rest[6], &rest[7..], &table(8, &lists[0])).words().to_vec()
            }
            _ => {
                let [nu, mu, mr] = ["nu", "mu", "m"].map(|k| c.get(k).index());
                let mut a = point((mu + mr + 6) as u64, 2);
                a[if nu == 12 { 21 } else { 19 }..mu].fill(E4::ZERO);
                a[mu + 18..mu + mr].fill(E4::ZERO);
                a[mu + mr + 5] = E4::ONE;
                let tables: Vec<_> = lists.iter().map(|l| table(nu as u32, l)).collect();
                msg(&a, mu, mr, nu, &tables).words().to_vec()
            }
        };
        assert_eq!(bytes_of(&words), c.get("value").bytes(), "{}", c.get("case").text());
    }
    assert_eq!(all.get("answers").list().len(), 13);
}
