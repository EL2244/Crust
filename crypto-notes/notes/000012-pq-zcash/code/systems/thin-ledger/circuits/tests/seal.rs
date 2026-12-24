use circuits::{hash::*, sample::*, seal::*, *};
use prover::circuit::Cx;

/// A fund part, single parts, a unit of two, two work statements before their part, and parts with 8 and 32 outputs.
fn statements() -> Vec<Vec<u64>> {
    let mut xs: Vec<Vec<u64>> = payments(LOW, 20).into_iter().map(|c| c.2.x).collect();
    for omega in [8u64, 32, 32] {
        let mut x = xs[2].clone();
        x[0] = x[0] & !(63 << 16) | omega << 16;
        x.extend((0..4 * (omega - 1)).map(|i| i + 1));
        x.extend([0; 4]);
        xs.push(x);
    }
    xs[6][20..24].fill(0);
    for x in &mut xs {
        x[4..8].fill(1);
    }
    xs
}
fn run(w: &Wit) -> (Run, Vec<&'static str>) {
    base::failed();
    let mut c = Cx::native();
    let r = seal(&mut c, w);
    let mut f = base::failed();
    f.dedup();
    assert_eq!(c.ok, f.is_empty());
    (r, f)
}
fn is_final(s: &[u64]) -> bool {
    s[2] == 0 && s[3] == 0 && s[13..21] == [0; 8]
}

#[test]
fn matches_the_validators() {
    let xs = statements();
    let w = sealing(&xs);
    let (r, f) = run(&w);
    let p = parts(&xs, &w.context[3]).unwrap();
    let b = batch(&p, w.context[3], &[], false);
    assert!(f.is_empty() && is_final(&r.state) && w.slots.len() == 52);
    assert_eq!(
        (dg(&r.state[9..]), &r.emitted[..52], r.state[0], r.state[1]),
        (theta(&p).unwrap(), &b.state[..], 52, b.credits.len() as u64)
    );
    assert_eq!(r.subroot, b.g_tree().node(4, 0));
    // a part with one more credit (zero, which leaves the chain as it is), with none or of no mode, and a short statement
    let altered = |alter: &dyn Fn(&mut Part)| {
        let mut q = p.clone();
        alter(&mut q[1]);
        theta(&q)
    };
    assert_eq!([altered(&|q| q.credits.push(Z)), altered(&|q| q.credits.clear()), altered(&|q| q.mode = 3)], [None; 3]);
    assert!(parts(&[xs[1][..48].to_vec()], &Z).is_none() && parts(&[vec![]], &Z).is_none());
    // the same run in two proofs, cut inside a part
    let first = run(&Wit { slots: w.slots[..30].to_vec(), ..w.clone() }).0;
    let (second, f) = run(&Wit { state: first.state, slots: w.slots[30..].to_vec(), ..w.clone() });
    assert!(f.is_empty() && second.state == r.state);
}
#[test]
fn a_sealer_cannot_change_a_word() {
    let w = sealing(&statements());
    let mut n = 0;
    let mut refused = |alter: &dyn Fn(&mut Wit)| {
        let mut v = w.clone();
        alter(&mut v);
        let (r, f) = run(&v);
        assert!(!f.is_empty() || !is_final(&r.state));
        n += 1;
    };
    for (s, slot) in w.slots.iter().enumerate() {
        for i in 0..slot.block.len() {
            refused(&|v| v.slots[s].block[i] ^= 2);
        }
        if !slot.head {
            continue;
        }
        for i in 0..4 {
            refused(&|v| v.slots[s].digest[i] ^= 2);
            for k in 0..slot.rho.len() {
                refused(&|v| v.slots[s].rho[k].1[i] ^= 2);
            }
            for k in 0..slot.anchor.len() {
                for j in 0..2 {
                    refused(&|v| v.slots[s].anchor[k].1[j][i] ^= 2);
                }
            }
        }
    }
    println!("{n} altered words refused");
}
#[test]
fn ports_and_units() {
    let xs = statements();
    let without = |i: usize| {
        let mut v = xs.clone();
        v.remove(i);
        run(&sealing(&v)).1
    };
    assert_eq!(without(6), vec!["head.context"]);
    assert_eq!(without(3)[0], "unit.first");
    assert_eq!(without(4)[0], "unit.first");
    let mut v = xs.clone();
    v[4][28] ^= 1;
    assert_eq!(run(&sealing(&v)).1, vec!["unit.chain"]);
    v = xs.clone();
    v[4][40] ^= 1;
    assert_eq!(run(&sealing(&v)).1, vec!["unit.note"]);
    assert!(!is_final(&run(&sealing(&xs[..8])).0.state));
}

/// The named check refuses the run, and no other does, natively and in the rows of the circuit.
fn only(w: &Wit, name: &'static str, hints: &[(&'static str, Vec<u64>)]) {
    base::set_hints(hints.to_vec());
    assert_eq!(run(w).1, vec![name]);
    assert!(base::without(&[name], || run(w).1).is_empty(), "{name}");
    let rows = || rows_hold(|c| drop(seal(c, &Wit::default())), |c| drop(seal(c, w)));
    assert!(!rows() && base::without(&[name], rows), "{name}: rows");
    base::set_hints(vec![]);
    println!("{name}: refused, and accepted without the check");
}
#[test]
fn one_forgery_for_each_check() {
    let xs = statements();
    let altered = |from: usize, to: usize, alter: &dyn Fn(&mut [Vec<u64>])| {
        let mut v = xs[from..to].to_vec();
        alter(&mut v);
        sealing(&v)
    };
    let with = |w: &Wit, alter: &dyn Fn(&mut Wit)| {
        let mut v = w.clone();
        alter(&mut v);
        v
    };
    // statements 1 and 2 stand alone, with two outputs and one; 3 and 4 are a unit; 6 is a work statement
    let (w, single) = (sealing(&xs[1..3]), sealing(&xs[2..3]));
    only(&with(&w, &|v| v.slots.clear()), "slot.order", &[]);
    only(&with(&w, &|v| v.slots.insert(1, Slot::default())), "slot.order", &[]);
    only(&with(&w, &|v| drop(v.slots.remove(1))), "slot.kind", &[]);
    only(&with(&w, &|v| v.slots[0].rho[0].1[0] ^= 1), "head.paths", &[]);
    only(&with(&w, &|v| v.slots[0].anchor[0].1[0][0] ^= 1), "head.paths", &[]);
    only(&altered(1, 3, &|v| v[1][4] ^= 1), "head.context", &[]);
    only(&altered(1, 3, &|v| v[1][20] ^= 1), "head.context", &[]);
    only(&altered(2, 3, &|v| v[0][0] |= 3 << 8), "head.mode", &[]);
    only(&altered(2, 3, &|v| v[0][0] |= 1 << 29), "bits", &[]);
    only(&altered(2, 3, &|v| v[0][24] = 1), "unit.group", &[]);
    only(&altered(3, 4, &|v| v[0][24..28].fill(0)), "unit.group", &[]);
    only(&altered(3, 5, &|v| v[0][24] ^= 1), "unit.group", &[]);
    only(&altered(3, 5, &|v| v[1][28] ^= 1), "unit.chain", &[]);
    only(&altered(3, 5, &|v| v[1][40] ^= 1), "unit.note", &[]);
    only(&altered(1, 3, &|v| v[1].splice(40..44, xs[1][36..40].to_vec()).for_each(drop)), "unit.note", &[]);
    only(&sealing(&[xs[3].clone(), xs[2].clone()]), "unit.first", &[]);
    only(&altered(1, 2, &|v| v[0][52] = 1), "more.two", &[]);
    only(&altered(2, 3, &|v| v[0][0] &= !(63 << 16)), "more.left", &[]);
    only(&with(&w, &|v| v.slots[1].block[0] ^= 1), "statement.digest", &[]);
    only(&with(&sealing(&xs[6..7]), &|v| v.slots[0].block[16] ^= 1), "statement.digest", &[]);
    only(&with(&single, &|v| v.slots[0].block[1] ^= 1), "part.done", &[("part.done", vec![0])]);
    let head = run(&with(&w, &|v| v.slots.truncate(1))).0.state[29..33].to_vec();
    let early = with(&w, &|v| {
        v.slots.truncate(1);
        (v.slots[0].digest, v.slots[0].rho, v.context[2]) = (dg(&head), vec![], dg(&head));
    });
    only(&early, "part.done", &[("part.done", vec![1])]);
    only(&with(&single, &|v| v.state[2] = 512), "work.count", &[]);
    for i in [0, 1] {
        only(&with(&single, &|v| v.state[i] = 1 << 16), "tweak.range", &[]);
    }
    // a continuation that leaves the statement's chain
    let start = run(&with(&w, &|v| v.slots.truncate(1))).0.state;
    let input = cat(&[&[9; 4], &w.slots[1].block]);
    let mut state = start.clone();
    state[33..37].copy_from_slice(&hw(more(1), &input));
    only(&Wit { state, slots: w.slots[1..2].to_vec(), ..w.clone() }, "slot.block", &[("slot.block", input)]);
}
