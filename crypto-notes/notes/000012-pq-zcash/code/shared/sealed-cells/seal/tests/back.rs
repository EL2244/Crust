//! Layers, batching and the commitment on random calls.
use sc_seal::{batch, field::*, format::*, kernels::*, layers, layout::*, levels, oracle::*};
#[test]
fn random_calls() {
    let f = Format::parse(&std::env::var("FORMAT").unwrap_or("1,2,1,4:(1,48,20,14)(4,2,20,12)(3,2,18,10)".into()));
    let lay = Layout { g: f.g, a: f.a, c: [3, 5], h: [2, 3] };
    let p = levels(&f, &lay).unwrap();
    println!("{:?} bits {}", p, p.bits());
    let mut x = 1u64;
    let mut rnd = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let ct: Vec<[u32; 8]> = (0..128 * 8)
        .map(|i| {
            if i % 128 > 120 {
                [0; 8]
            } else {
                let iv = prover::hash::IV;
                [iv[0], iv[1], iv[2], iv[3], i % 3, 0, 64, 27]
            }
        })
        .collect();
    let tb = Table::new(&f, lay, &p, ct.clone());
    for lane in 0..2 {
        for ah in 0..f.a[lane] {
            for al in 0..1 << f.g {
                for t in 0..lay.c[lane] {
                    for (i, v) in tb.inputs(lay.tile(lane, ah, t), al).iter_mut().enumerate() {
                        for (j, w) in v.iter_mut().enumerate() {
                            let c = &ct[128 * (lane * lay.c[0] + t) + 2 * (i / 32) + j % 2];
                            *w = if (8..16).contains(&(i % 32)) {
                                c[i % 32 - 8]
                            } else if c[0] == 0 {
                                0
                            } else {
                                rnd() as u32
                            };
                        }
                    }
                }
                for q in 0..lay.h[lane] {
                    for v in tb.block(lay.auxiliary(lane, ah, q), al) {
                        *v = std::array::from_fn(|_| rnd());
                    }
                }
            }
        }
    }
    tb.trace();
    let g = Oracle::new(&Head::default(), &[7; 32]);
    let mut w = Writer::new(&g);
    tb.commit(&mut w);
    let ly = tb.layers(&mut w);
    let wt = Weight {
        low: vec![K(5); f.g],
        inner: Inner::Eq((0..9).map(|i| K(77 + i)).collect()),
        top: Top::List(vec![(lay.auxiliary(1, 0, 1), K(9)), (lay.quarter(0, 1, 1, 1), K(11))]),
    };
    let d = Dense::of(&lay, &wt);
    let (u, s): (Vec<K>, _) = ((0..CUBE).map(|i| K(i as u128 * 3 + 1)).collect(), tb.fold(&d));
    let extra = Pending { v: dot(&u, &s), terms: vec![Term { u: u.clone(), w: wt }] };
    let (mut ds, mut cl) = (vec![d], vec![vec![(u, s)]]);
    for (d, u, s) in ly {
        ds.push(d);
        cl.push(vec![(u, s)]);
    }
    let (nu, xi, s) = batch::prove(&mut w, cl, |_| None);
    tb.open(&mut w, ds, nu, xi, &s);
    let proof = w.finish();
    println!("{} bytes", proof.len());
    let mut t = Reader::new(&g, &proof, f.x);
    let com = levels::commitment(&mut t, &p, 0, 0);
    let mut cl = vec![extra];
    cl.extend(
        layers::check(&mut t, &lay, &layers::Constants::new(ct)).unwrap_or_else(|| panic!("{:?}", base::failed())),
    );
    let sw = batch::check(&mut t, cl).unwrap_or_else(|| panic!("{:?}", base::failed()));
    assert!(levels::check(&mut t, &p, &lay, com, &sw), "{:?}", base::failed());
    assert!(t.ok && t.done());
}

/// The circuit that the checker's weights define: given a call's inputs, its constraints fix every other bit that they read (Lemma B7(c)).
#[test]
fn constraints_fix_the_wires() {
    use rayon::prelude::*;
    // nodes: committed bits 64 * lane + z, then the gates of layers 0 to 3; alpha = x keeps the forms C, A, B and the set O apart
    let gate = |l: usize, g: usize| 8192 * (l + 1) + g;
    let forms: Vec<([Vec<usize>; 3], bool, Vec<usize>)> = (0..4 * 8192)
        .into_par_iter()
        .map(|i| {
            let (l, g) = (i / 8192, i % 8192);
            let at: Vec<K> = (0..13).rev().map(|b| K((g >> b & 1) as u128)).collect();
            let (u, below, constants) = layers::pull_back(l, &at, K(2));
            let terms = |k: usize| -> Vec<usize> {
                let on = |w: &[[K; 64]], first: usize| -> Vec<usize> {
                    w.iter().flatten().enumerate().filter(|x| x.1 .0 >> k & 1 == 1).map(|x| first + x.0).collect()
                };
                [on(&u, 0), if l > 0 { on(&below, gate(l - 1, 0)) } else { vec![] }].concat()
            };
            let empty = |k: usize| terms(k).is_empty() && constants.iter().flatten().all(|x| x.0 >> k & 1 == 0);
            ([terms(0), terms(1), terms(2)], empty(1) || empty(2), terms(3))
        })
        .collect();
    let mut zero = vec![false; 5 * 8192];
    for i in (gate(3, 0)..gate(4, 0)).chain(forms.iter().flat_map(|f| f.2.clone())) {
        zero[i] = true;
    }
    let (mut known, mut read) = (vec![false; 5 * 8192], vec![false; 8192]);
    for (half, i, b) in (0..2).flat_map(|h| (0..24).flat_map(move |i| (0..32).map(move |b| (h, i, b)))) {
        let (s, z) = call_bit(half, i, b);
        known[CUBE * s + z] = true;
    }
    let mut readers = vec![vec![]; 5 * 8192];
    for (i, f) in forms.iter().enumerate() {
        for x in f.0.iter().flatten() {
            readers[*x].push(i);
            if *x < 8192 {
                read[*x] = true;
            }
        }
    }
    let mut todo: Vec<usize> = (0..forms.len()).collect();
    while let Some(i) = todo.pop() {
        let ([c, a, b], linear, _) = &forms[i];
        if known[8192 + i] || !linear && !a.iter().chain(b).all(|x| known[*x]) {
            continue;
        }
        let mut open = c.iter().filter(|x| !known[**x]);
        let new = match (open.next(), open.next()) {
            (None, _) => 8192 + i,
            (Some(x), None) if zero[8192 + i] && *x < 8192 => *x,
            _ => continue,
        };
        known[new] = true;
        todo.extend(&readers[new]);
    }
    let state = (0..2).flat_map(|h| (24..40).flat_map(move |i| (0..32).map(move |b| call_bit(h, i, b))));
    assert!(state.map(|(s, z)| CUBE * s + z).all(|x| known[x] && read[x]));
    assert!((0..8192).all(|x| known[x] || !read[x]));
    println!("layers: a pair of calls has {} committed bits, all fixed by its inputs, or the layers refuse", read.iter().filter(|x| **x).count());
}
