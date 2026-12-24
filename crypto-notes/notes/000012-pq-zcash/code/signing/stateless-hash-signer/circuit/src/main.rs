//! check | search routed|plain | prove routed|plain SHAPE
mod gadget;
mod signer;
mod statement;
use base::{failed, without, Rng};
use gadget::*;
use prover::{circuit::*, hash::Dg, prove::*, verify};
use signer::*;
use statement::{Witness, *};
use std::time::Instant;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
/// An account with five members, of which those at the given seats sign.
fn example(seed: u64, thr: u64, signers: [usize; 2]) -> Witness {
    let (mut r, id) = (Rng::new(seed), make_id(&chain_id()));
    let members: Vec<(Key, Dg)> = (0..5).map(|_| (Key::new(&r.dg(), 0, &id), r.dg())).collect();
    let leaves: Vec<Dg> = members.iter().map(|m| hash(194, &[m.0.vk, m.1])).collect();
    let tx = r.dg();
    let slots = signers.map(|s| Slot { vk: members[s].0.vk, uw: members[s].1, seat: s as u64, path: seats(&leaves, s).1, signature: members[s].0.sign(0, &message(&tx, 2, 5)).unwrap() });
    Witness { tx, k: 3, before: r.dg(), gamma: r.dg(), blinds: [(); 4].map(|_| r.dg()), rest: r.dg(), lo: 2, hi: 5, thr, root: seats(&leaves, 0).0, hv: r.dg(), slots }
}
/// The signature on w's message by member seat of the account example(seed, ..).
fn example_signature(seed: u64, seat: usize, w: &Witness) -> Signature {
    let (mut r, id) = (Rng::new(seed), make_id(&chain_id()));
    for _ in 0..2 * seat { r.dg(); }
    Key::new(&r.dg(), 0, &id).sign(0, &message(&w.tx, w.lo, w.hi)).unwrap()
}
fn holds(layout: Layout, w: &Witness) -> bool { let mut c = Cx::native(); statement(&mut c, layout, w); c.ok }
fn signature_holds(layout: Layout, id: &Dg, vk: &Dg, m: &Dg, s: &Signature) -> (bool, Count) {
    let mut c = Cx::native();
    let (vk, m) = (c.digest(vk), c.digest(m));
    verify_in(&mut c, layout, id, &vk, &m, s);
    (c.ok, c.n)
}
/// One layer of the routed circuit on a given digest, ends and rows.
fn layer_holds(h: &Hash, y: &Half, ends: &[Half], rows: &[Row]) -> bool {
    let mut c = Cx::native();
    let (cv, al, y) = (c.digest(&h.0), c.word(5), y.map(|w| c.word(w)));
    let ends: Vec<Kv> = ends.concat().iter().map(|w| c.word(*w)).collect();
    sum_is_d(&mut c, &y);
    routed_chains(&mut c, &cv, 3, &al, &y, &ends, rows);
    c.ok
}
fn with_digits(a: &[usize]) -> Half { [0, 1].map(|b| a.iter().enumerate().map(|(i, x)| ((x >> b & 1) as u64) << i).sum()) }

fn check_signer() {
    let bytes = |from: u8| -> Dg { base::words(&(from..from + 32).collect::<Vec<u8>>()).try_into().unwrap() };
    let id = make_id(&chain_id());
    for n in [1usize, 5, 8, 9, 14, 48, 120] {
        let w: Vec<u64> = (0..n as u64).collect();
        assert_eq!(base::bytes(&tail(&first_block(&bytes(0), &id), &w)), blake3::hash(&base::bytes(&[&bytes(0)[..], &id, &w].concat())).as_bytes());
    }
    let (key, m) = (Key::new(&bytes(0), 0, &id), bytes(32));
    let s = key.sign(0, &m).unwrap();
    let wire = s.encode();
    println!("chain {}\nid {}", hex(&base::bytes(&chain_id())), hex(&base::bytes(&id)));
    println!("seed 00..1f, message 20..3f: vk {}\nBLAKE3 of the signature {}", hex(&base::bytes(&key.vk)), blake3::hash(&wire).to_hex());
    let (ok, calls, evals) = counted(|| verify(&id, &key.vk, &m, &s));
    println!("signature {} bytes; verifier accepts {ok} with {evals} evaluations, {calls} calls", wire.len());
    let (mut r, mut total, mut good, n) = (Rng::new(1), 0, 0, 64);
    for _ in 0..n {
        let (k, m) = (Key::new(&r.dg(), 0, &id), r.dg());
        let (s, calls, _) = counted(|| k.sign(0, &m).unwrap());
        total += calls;
        good += (verify(&id, &k.vk, &m, &s) && [Layout::Routed, Layout::Plain].iter().all(|l| signature_holds(*l, &id, &k.vk, &m, &s).0)) as u64;
    }
    println!("{good} of {n} signatures pass the verifier and both circuits; mean calls to sign 2^{:.1}", ((total / n) as f64).log2());
    let mut accepted = [0; 3];
    for i in 0..wire.len() {
        let mut f = wire.clone();
        f[i] ^= 1 << (i % 8);
        let f = Signature::decode(&f).unwrap();
        accepted[0] += verify(&id, &key.vk, &m, &f) as usize;
        accepted[1] += signature_holds(Layout::Routed, &id, &key.vk, &m, &f).0 as usize;
        accepted[2] += signature_holds(Layout::Plain, &id, &key.vk, &m, &f).0 as usize;
    }
    println!("one bit flipped in each of {} bytes: accepted by verifier, routed, plain {accepted:?}", wire.len());
    let mut thief = Key::new(&bytes(64), 0, &id);
    thief.vk = key.vk;
    let outside = key.sign_where(0, &m, |y| !in_d(y)).unwrap();
    for (name, off, f) in [("signed under another tree", "key", thief.sign(0, &m).unwrap()), ("digests outside D", "sum", outside)] {
        let both = || [Layout::Routed, Layout::Plain].map(|l| signature_holds(l, &id, &key.vk, &m, &f).0);
        println!("{name}: verifier {}, routed and plain {:?}; without [{off:?}] {:?}", verify(&id, &key.vk, &m, &f), both(), without(&[off], both));
    }
    for (name, l) in [("routed", Layout::Routed), ("plain", Layout::Plain)] { println!("one signature, {name}: {:?}", signature_holds(l, &id, &key.vk, &m, &s).1); }
}
/// False routings: each is refused, and is accepted once the named constraint is deleted.
fn check_routing() {
    let (mut r, h) = (Rng::new(2), Hash([1, 2, 3, 4]));
    let mut report = |name: &str, off: &[&str], make: &dyn Fn(&[usize], &[Half], &mut Rng) -> Option<(Half, Vec<Row>)>| {
        let (mut tried, mut on, mut deleted) = (0, 0, 0);
        while tried < 100 {
            let y = loop { let d = r.dg(); if windowed(&[d[0], d[1]]) { break [d[0], d[1]]; } };
            let a: Vec<usize> = (0..V).map(|i| digit(&y, i)).collect();
            let values: Vec<Half> = (0..V).map(|_| { let d = r.dg(); [d[0], d[1]] }).collect();
            let ends: Vec<Half> = (0..V).map(|i| h.walk(3, 5, i, a[i], 0, values[i])).collect();
            assert!(layer_holds(&h, &y, &ends, &route(&h, 3, 5, &a, &values)));
            let Some((forged, rows)) = make(&a, &values, &mut r) else { continue };
            tried += 1;
            on += layer_holds(&h, &forged, &ends, &rows) as usize;
            deleted += without(off, || layer_holds(&h, &forged, &ends, &rows)) as usize;
        }
        failed();
        println!("{name}: accepted {on} of {tried}; without {off:?} {deleted}");
    };
    // The honest rows, offered for a digest in which two digits p and p + 1 have changed places.
    for p in 0..3 {
        report(&format!("digits {p} and {} exchanged", p + 1), &[["mask 0", "mask 1", "mask 2"][p]], &|a, values, _| {
            let (i, j) = (a.iter().position(|x| *x == p)?, a.iter().position(|x| *x == p + 1)?);
            let mut b = a.to_vec();
            b.swap(i, j);
            Some((with_digits(&b), route(&h, 3, 5, a, values)))
        });
    }
    // A digit 3 lowered to 1: the two spare rows repeat the last step, and their tags cancel.
    report("digit 3 lowered to 1", &["sum"], &|a, values, r| {
        let i = r.below(V as u64) as usize;
        let (mut rows, j) = (route(&h, 3, 5, a, values), a[..i].iter().sum::<usize>());
        if a[i] != 3 || i < window_base(j + 2) || i >= window_base(j) + WINDOW { return None; }
        for t in j..j + 2 { rows[t] = Row { sel: (i - window_base(t)) as u64, ..rows[j + 2] }; }
        let mut b = a.to_vec();
        b[i] = 1;
        Some((with_digits(&b), rows))
    });
    // A row whose input is not a preimage of what it is linked to.
    report("a row with a false input", &["link"], &|a, values, r| {
        let mut rows = route(&h, 3, 5, a, values);
        rows[r.below(D as u64) as usize].input[0] ^= 1;
        Some((with_digits(a), rows))
    });
}
/// The plain circuit on honest ends, with a false input at the first step of one chain.
fn check_plain() {
    let (mut r, h) = (Rng::new(3), Hash([1, 2, 3, 4]));
    for (a, off) in [(1, "end"), (2, "tie 0"), (3, "tie 1")] {
        let (mut on, mut deleted) = (0, 0);
        for _ in 0..100 {
            let mut digits: Vec<usize> = (0..V).map(|_| r.below(4) as usize).collect();
            let i = r.below(V as u64) as usize;
            digits[i] = a;
            let values: Vec<Half> = (0..V).map(|_| { let d = r.dg(); [d[0], d[1]] }).collect();
            let ends: Vec<u64> = (0..V).flat_map(|i| h.walk(3, 5, i, digits[i], 0, values[i])).collect();
            let holds = |inputs: &[[Half; 3]]| {
                let mut c = Cx::native();
                let (cv, al, y) = (c.digest(&h.0), c.word(5), with_digits(&digits).map(|w| c.word(w)));
                let ends: Vec<Kv> = ends.iter().map(|w| c.word(*w)).collect();
                plain_chains(&mut c, &cv, 3, &al, &y, &ends, inputs);
                c.ok
            };
            let mut inputs = plain_inputs(&h, 3, 5, &digits, &values);
            assert!(holds(&inputs));
            inputs[i][a - 1][0] ^= 1;
            on += holds(&inputs) as usize;
            deleted += without(&[off], || holds(&inputs)) as usize;
        }
        failed();
        println!("plain, digit {a} from a false value: accepted {on} of 100; without [{off:?}] {deleted}");
    }
}
fn check_statement() {
    let w = example(1, 2, [1, 4]);
    let other = example(2, 2, [1, 4]);
    // A false case names the one constraint that refuses it, where there is one.
    let cases: Vec<(&str, &str, Witness)> = vec![
        ("threshold 2, seats 1 and 4", "", w.clone()),
        ("threshold 1, seat 3 twice", "", example(1, 1, [3, 3])),
        ("threshold 2, seat 3 twice", "seats rise", example(1, 2, [3, 3])),
        ("threshold 2, seats 4 and 1", "seats rise", example(1, 2, [4, 1])),
        ("threshold 3", "threshold", example(1, 3, [1, 4])),
        ("threshold 4, seat 3 twice", "threshold", example(1, 4, [3, 3])),
        ("group above the range", "range", Witness { k: 5, ..w.clone() }),
        ("group below the range", "range", Witness { k: 1, ..w.clone() }),
        ("another range", "", Witness { hi: 6, ..w.clone() }),
        ("another transaction", "", Witness { tx: other.tx, ..w.clone() }),
        ("the keys of another account", "root", Witness { root: w.root, ..other.clone() }),
        ("one key of another account", "root", { let mut x = w.clone(); x.slots[1].vk = other.slots[1].vk; x.slots[1].signature = example_signature(2, 4, &w); x }),
    ];
    for (name, off, x) in &cases {
        let both = || format!("routed {}, plain {}", holds(Layout::Routed, x), holds(Layout::Plain, x));
        println!("{name}: {}{}", both(), if off.is_empty() { String::new() } else { format!("; without [{off:?}] {}", without(&[off], both)) });
    }
}

fn setup(layout: Layout, shape: &Shape, w: &Witness) -> (Circuit, Count) {
    let mut c = Cx::new(Mode::Setup, shape);
    statement(&mut c, layout, w);
    let n = c.n.clone();
    (c.finish().1.unwrap(), n)
}
fn witness(layout: Layout, shape: &Shape, w: &Witness) -> prover::circuit::Witness {
    let mut c = Cx::new(Mode::Witness, shape);
    statement(&mut c, layout, w);
    c.finish().0
}
fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
/// Proves runs statements; returns median bytes, proving and verifying time, and the verifier's calls.
fn measure(layout: Layout, circuit: &Circuit, cases: &[Witness], runs: usize) -> (f64, f64, f64, usize) {
    let (mut bytes, mut tp, mut tv, mut calls) = (vec![], vec![], vec![], 0);
    for i in 0..runs {
        let w = &cases[i % cases.len()];
        let t = Instant::now();
        let table = witness(layout, &circuit.sh, w);
        let x = table.x;
        let Some(proof) = prove(circuit, &circuit.vk, table, &[i as u64; 4], false) else { continue };
        tp.push(t.elapsed().as_secs_f64() * 1e3);
        let t = Instant::now();
        let (ok, n) = verify::verify(circuit, &x, &proof);
        tv.push(t.elapsed().as_secs_f64() * 1e3);
        assert!(ok && x[1..5] == w.item());
        bytes.push(8. * proof.len() as f64);
        calls = n.hash;
    }
    (median(bytes), median(tp), median(tv), calls)
}
fn prove_statement(layout: Layout, shape: &Shape) {
    let cases: Vec<Witness> = (0..4).map(|i| example(10 + i, 1 + i % 2, [0, 2])).collect();
    let (circuit, n) = setup(layout, shape, &cases[0]);
    assert!(setup(layout, shape, &cases[1]).0.vk == circuit.vk, "the circuit does not depend on the witness");
    println!("circuit {n:?}, capacity {}, round error 2^-{:.1}", shape.cap() - shape.zb() - 1, shape.bits());
    let mut bad = cases[0].clone();
    bad.slots[1].signature.layers[6].values[9][0] ^= 1;
    let table = witness(layout, shape, &bad);
    let x = table.x;
    let forced = prove_dbg(&circuit, &circuit.vk, table, &[1; 4], false, &mut Dbg::default()).unwrap();
    println!("proof forced from a false signature accepted: {}", verify::verify(&circuit, &x, &forced).0);
    let (bytes, tp, tv, calls) = measure(layout, &circuit, &cases, 21);
    println!("proof {:.0} kB, checked in {calls} calls", bytes / 1e3);
    println!("time: prove {tp:.0} ms, verify {tv:.1} ms");
}
/// Tries shapes with round error at most 2^-132 and 18 bits of grinding, with the least number of queries.
fn search(layout: Layout) {
    let cases = [example(10, 2, [0, 2])];
    let mut c = Cx::native();
    statement(&mut c, layout, &cases[0]);
    let blocks = c.n.hash + 65;
    let nb = blocks.next_power_of_two().trailing_zeros() as usize;
    std::panic::set_hook(Box::new(|_| ()));
    for (lanes, folds) in [1usize, 2].iter().flat_map(|l| [vec![6, 4], vec![6, 5], vec![6, 3, 3], vec![6, 4, 3], vec![6, 4, 4]].map(|f| (*l, f))) {
        for extra in 0..3 {
            let unit = 1usize << (folds.iter().sum::<usize>() - 8);
            let make = |rows: usize, t: &[usize]| {
                let mut s = format!("{nb},{rows},{lanes},1,8,0,{}", blocks.div_ceil(unit));
                for (l, k) in folds.iter().enumerate() { s += &format!(",{k},{},{},18", nb + extra - l.min(2), t[l]); }
                s
            };
            let mut t = vec![64; folds.len()];
            if Shape::parse(&make(50, &t)).bits() < 132. { continue; }
            for l in 0..t.len() { while { t[l] -= 1; Shape::parse(&make(50, &t)).bits() >= 132. } {} t[l] += 1; }
            let fit = (49..57).find_map(|rows| std::panic::catch_unwind(|| setup(layout, &Shape::parse(&make(rows, &t)), &cases[0]).0).ok().map(|c| (rows, c)));
            if let Some((rows, circuit)) = fit {
                let (bytes, tp, _, calls) = measure(layout, &circuit, &cases, 5);
                println!("{} {:.1} kB {tp:.0} ms {calls} calls", make(rows, &t), bytes / 1e3);
            }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let layout = || if a[2] == "routed" { Layout::Routed } else { Layout::Plain };
    match a[1].as_str() {
        "check" => { check_signer(); check_routing(); check_plain(); check_statement(); }
        "search" => search(layout()),
        _ => prove_statement(layout(), &Shape::parse(&a[3])),
    }
}
