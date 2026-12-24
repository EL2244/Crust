//! Rules of the interface, each with a twin that passes.
mod common;
use aggregate_vectors::file;
use aggregate_verify::*;
use common::*;
use harness::vectors::Vectors;

fn signed() -> Message {
    Message::new(b"cases", &[0x5e; 32]).unwrap()
}

#[test]
fn a_message_has_at_most_207_bytes() {
    assert!(Message::new(b"ab", &[1; 203]).is_ok() && Message::new(b"ab", &[1; 204]).is_err());
    assert!(Message::new(&[0; 205], b"").is_ok() && Message::new(&[0; 256], b"").is_err());
    let hashed = |ctx: &[u8]| Message::prehashed(ctx, PreHash::Sha512, &[7; 64]);
    assert!(hashed(&[0; 130]).is_ok() && hashed(&[0; 131]).is_err());
    // A string of 208 bytes could hold the padding of a shorter message in its last bytes.
    let short = [9; 100];
    let padded = [&short[..], &[0x1f], &[0; 105]].concat();
    assert!(Message::new(b"", &padded).is_err());
    let words = |body: &[u8]| *prover::words_of(&Message::new(b"", body).unwrap());
    assert_ne!(words(&short), words(&padded[..205]))
}

#[test]
fn a_pair_list_names_an_index_once() {
    let (a, b) = (Message::new(b"", b"a").unwrap(), Message::new(b"", b"b").unwrap());
    assert!(PairList::new([(3, &a), (4, &b)].into_iter()).is_ok());
    assert!(PairList::new([(3, &a), (3, &b)].into_iter()).is_err());
    assert!(PairList::new([(3, &a), (3, &a)].into_iter()).is_err());
    assert!(PairList::new(core::iter::empty::<(u32, &Message)>()).is_err())
}

type Call = Box<dyn Fn(&Header, &[u8]) -> Result<Signers, Refusal>>;
/// A form: its folder, a valid aggregate, the system bytes at 256 keys, and its calls.
struct Form {
    name: &'static str,
    valid: &'static str,
    bytes: &'static [u8],
    open: fn(&[u8], &Id) -> Result<Header, OpenError>,
    verify: Call,
}
fn header(form: &str, open: fn(&[u8], &Id) -> Result<Header, OpenError>) -> Header {
    open(&file(form, "header", "256"), &id(form, "256")).unwrap()
}
fn forms() -> [Form; 4] {
    let m = two_layer::load_for(&header("two-layer", two_layer::open));
    let r = ring::load_for(&header("ring", ring::open));
    let t = tree::load_for(&header("tree", tree::open));
    let l = level3::load_for(&header("level3", level3::open));
    let form = |name, valid, bytes, open, verify| Form { name, valid, bytes, open, verify };
    [
        form(
            "two-layer",
            "16",
            &[16, 18, 20, 22],
            two_layer::open,
            Box::new(move |h, b| two_layer::verify(&m, h, &signed(), b, ANY)),
        ),
        form(
            "ring",
            "17",
            &[17, 19, 21, 23],
            ring::open,
            Box::new(move |h, b| ring::verify(&r, h, &signed(), b, ANY)),
        ),
        form(
            "tree",
            "157",
            &[157, 159, 161, 163, 165, 167],
            tree::open,
            Box::new(move |h, b| tree::verify(&t, h, &signed(), b, ANY, 32)),
        ),
        form(
            "level3",
            "61",
            &[61, 63],
            level3::open,
            Box::new(move |h, b| level3::verify(&l, h, &signed(), b, ANY)),
        ),
    ]
}

#[test]
fn no_form_takes_the_objects_of_another() {
    let all = forms();
    for (i, x) in all.iter().enumerate() {
        let (own, aggregate) = (header(x.name, x.open), file(x.name, "aggregate", x.valid));
        assert!((x.verify)(&own, &aggregate).is_ok(), "{}", x.name);
        for y in all.iter().enumerate().filter(|y| y.0 != i).map(|y| y.1) {
            let opened = (y.open)(&file(x.name, "header", "256"), &id(x.name, "256"));
            assert_eq!(opened.unwrap_err(), OpenError::UnknownVersion);
            assert_eq!((y.verify)(&own, &aggregate).unwrap_err(), Refusal::Unsupported);
            let other = header(y.name, y.open);
            for &first in y.bytes.iter().chain(&aggregate[..1]) {
                let moved = [&[first], &aggregate[1..]].concat();
                assert!((y.verify)(&other, &moved).is_err(), "{} under {}", x.name, y.name)
            }
        }
    }
}

#[test]
fn system_bytes_differ_across_forms() {
    let pins = [
        prover::pins_module(),
        prover::pins_ring(),
        prover::pins_tree(),
        prover::pins(),
        prover::any::pins(),
    ];
    let mut bytes: Vec<u8> = pins.iter().flat_map(|p| p.iter().map(|x| x.class)).collect();
    let count = bytes.len();
    bytes.sort_unstable();
    bytes.dedup();
    assert_eq!(bytes.len(), count)
}

#[test]
fn a_check_needs_its_system() {
    let (h, b) = (header("two-layer", two_layer::open), file("two-layer", "aggregate", "16"));
    let verdict = |wanted: &[u8]| two_layer::verify(&two_layer::load(wanted), &h, &signed(), &b, ANY);
    assert_eq!(verdict(&[18]).unwrap_err(), Refusal::Unsupported);
    assert!(verdict(&[16]).is_ok());
    assert!(!two_layer::load(&[16]).serves(&h) && two_layer::load_for(&h).serves(&h));
    assert_eq!(h.max_len(), 80_261 + 4 * 32)
}

/// The keys, the files and the plain term lists of the pinned systems keep their digests.
#[test]
fn pins_keep_their_digests() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/pins.txt");
    let mut v = Vectors::open(
        path,
        "For each pinned system: its key, its counts and value, and SHAKE256 digests of its files and plain list.",
    );
    let outer = [
        prover::pins_module(),
        prover::pins_ring(),
        prover::pins_tree(),
        prover::pins(),
        prover::any::pins(),
    ];
    let outer = outer.into_iter().flatten().map(|p| (format!("{:x}-c{}", p.pin.version, p.class), &p.pin));
    let middle = prover::pins_middle().iter().map(|p| (format!("{:x}-middle-{}", p.version, p.lc), p));
    for (name, p) in outer.chain(middle) {
        v.bytes(&format!("{name}-key"), &p.key.map(u64::to_le_bytes).concat());
        v.text(&format!("{name}-fields"), &format!("{:x} {} {} {:x?}", p.label, p.nv, p.max_words, p.value));
        v.digest(&format!("{name}-files"), &[p.prefix(), p.terms(), p.pieces()].concat());
        v.digest(&format!("{name}-plain"), &prover::plain_terms(p).unwrap())
    }
    v.finish()
}

#[test]
fn a_pair_list_holds_at_most_16_320_pairs() {
    let m = signed();
    assert!(PairList::new((0..16_320).map(|i| (i, &m))).is_ok());
    assert!(PairList::new((0..16_321).map(|i| (i, &m))).is_err())
}

#[test]
fn systems_serve_headers_of_their_own_form() {
    let (module, ring) = (header("two-layer", two_layer::open), header("ring", ring::open));
    let (tree, level3) = (header("tree", tree::open), header("level3", level3::open));
    let systems = two_layer::load_for(&module);
    assert!(systems.serves(&module) && !systems.serves(&ring));
    let systems = level3::load_for(&level3);
    assert!(systems.serves(&level3) && !systems.serves(&module));
    assert!(!tree::load_for(&tree).serves(&level3))
}

#[test]
fn a_call_serves_its_own_form() {
    let (h, b) = (header("ring", ring::open), file("ring", "aggregate", "17"));
    let systems = ring::load(&[17]);
    assert!(ring::verify(&systems, &h, &signed(), &b, ANY).is_ok());
    assert_eq!(two_layer::verify(&systems, &h, &signed(), &b, ANY).unwrap_err(), Refusal::Unsupported);
    let (h, b) = (header("level3", level3::open), file("level3", "aggregate", "61"));
    let systems = level3::load_for(&h);
    assert!(level3::verify(&systems, &h, &signed(), &b, ANY).is_ok());
    assert_eq!(tree::verify(&systems, &h, &signed(), &b, ANY, 7).unwrap_err(), Refusal::Unsupported)
}

/// The twins fill the slots exactly, and are refused as proofs.
#[test]
fn an_entry_leaves_the_spare_slots_free() {
    let (h, mut b) = (header("two-layer", two_layer::open), file("two-layer", "aggregate", "16"));
    let systems = two_layer::load(&[16]);
    b[2..34].copy_from_slice(&[&[255; 24][..], &[0; 8]].concat());
    assert!(matches!(two_layer::verify(&systems, &h, &signed(), &b, ANY), Err(Refusal::Proof(_))));
    b[26] = 1;
    assert_eq!(two_layer::verify(&systems, &h, &signed(), &b, ANY).unwrap_err(), Refusal::Bitmap);

    let (key, m) = (any_keys::Key::new(&[0; 1952]).unwrap(), any_keys::Message::new(b"", b"").unwrap());
    let (systems, b) = (any_keys::load(), file("any-keys", "aggregate", "109"));
    assert!(matches!(any_keys::verify(&systems, &[(&key, &m); 48], &b), Err(Refusal::Proof(_))));
    let more = [&b[..7], &[1], &b[7..]].concat();
    assert_eq!(any_keys::verify(&systems, &[(&key, &m); 49], &more), Err(Refusal::Bitmap))
}

/// The keys and digests of the pins are those that the specifications print.
#[test]
fn pins_are_those_of_the_specifications() {
    let read =
        |name: &str| std::fs::read_to_string(format!("{}/../../../specs/{name}", env!("CARGO_MANIFEST_DIR")));
    let text = read("aggregate-pinned-values.md").unwrap() + &read("aggregate-proof-system.md").unwrap();
    let text = text + &read("unregistered-keys.md").unwrap();
    let printed = |name: String, words: &[u64]| {
        let words = words.iter().map(|w| format!("{w:016x}")).collect::<Vec<_>>().join(" ");
        text.lines().any(|l| l.replace(':', " ").starts_with(&name) && l.contains(&words))
    };
    let outer = [
        prover::pins_module(),
        prover::pins_ring(),
        prover::pins_tree(),
        prover::pins(),
        prover::any::pins(),
    ];
    for p in outer.into_iter().flatten() {
        assert!(printed(format!("{} ", p.class), &p.pin.key), "system {}", p.class);
        assert!(!printed(format!("{} ", p.class), &p.pin.key.map(|w| w ^ 1)))
    }
    for p in prover::pins_middle() {
        assert!(printed(format!("middle, lc = {}", p.lc), &p.key), "middle system {}", p.lc)
    }
    for (nu, digest) in prover::any::roots() {
        assert!(printed(String::new(), digest), "constant table {nu}")
    }
}
