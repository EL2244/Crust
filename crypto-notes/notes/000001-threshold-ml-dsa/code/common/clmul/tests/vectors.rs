//! Both forms against the schoolbook rule.
use clmul::{Words, soft};

fn plain(a: &Words, b: &Words) -> [u64; 8] {
    let mut out = [0u64; 8];
    for i in (0..256).filter(|i| a[i / 64] >> (i % 64) & 1 == 1) {
        for j in (0..256).filter(|j| b[j / 64] >> (j % 64) & 1 == 1) {
            out[(i + j) / 64] ^= 1 << ((i + j) % 64);
        }
    }
    out
}

/// Bit by bit from the top.
fn lowered(mut p: [u64; 8]) -> Words {
    for i in (256..512).rev() {
        if p[i / 64] >> (i % 64) & 1 == 1 {
            [256, 10, 5, 2, 0].iter().for_each(|t| p[(i - 256 + t) / 64] ^= 1 << ((i - 256 + t) % 64));
        }
    }
    p[..4].try_into().unwrap()
}

#[derive(Clone, PartialEq)]
struct Element(Words);

impl AsRef<Words> for Element {
    fn as_ref(&self) -> &Words {
        &self.0
    }
}

impl AsMut<Words> for Element {
    fn as_mut(&mut self) -> &mut Words {
        &mut self.0
    }
}

fn samples() -> Vec<Words> {
    let draw = |i| {
        let s: [u8; 32] = harness::seed::fixed("clmul", i);
        core::array::from_fn(|w| u64::from_le_bytes(s[8 * w..8 * w + 8].try_into().unwrap()))
    };
    let mut all = vec![[0; 4], [1, 0, 0, 0], [u64::MAX; 4], [15, 15, 15, 15], [0, 0, 0, 1 << 63]];
    all.extend((0..20).map(draw));
    all
}

#[test]
fn products_match_the_plain_rule() {
    for a in &samples() {
        for b in &samples() {
            let want = plain(a, b);
            assert!(clmul::product(a, b) == want && soft::product(a, b) == want);
            let want = lowered(want);
            assert!(clmul::times(a, b) == want && soft::times(a, b) == want);
        }
        let want = lowered(plain(a, a));
        assert!(clmul::square(a) == want && soft::square(a) == want);
    }
    assert_eq!(clmul::reduce(&[u64::MAX; 8]), lowered([u64::MAX; 8]));
}

#[test]
fn sums_of_products_match_the_plain_rule() {
    let a: Vec<Element> = samples().into_iter().map(Element).collect();
    let b: Vec<Element> = samples().into_iter().rev().map(Element).collect();
    for n in 0..a.len() {
        let mut want = [0; 8];
        for i in 0..n {
            (0..8).for_each(|w| want[w] ^= plain(&a[i].0, &b[i].0)[w]);
        }
        let (a, b) = (&a[..n], &b[..n]);
        assert!(clmul::dot(a, b) == want && soft::dot(a, b) == want);
        assert!(clmul::inner(a, b) == lowered(want) && soft::inner(a, b) == lowered(want));
    }
}

#[test]
fn lists_of_unequal_length_panic() {
    let a: Vec<Element> = samples().into_iter().map(Element).collect();
    type Call = fn(&[Element], &[Element]);
    let calls: [Call; 6] = [
        |a, b| _ = clmul::dot(a, b),
        |a, b| _ = clmul::inner(a, b),
        |a, b| clmul::times_into(&mut a.to_vec(), a, b),
        |a, b| clmul::times_each(&mut a.to_vec(), b),
        |a, b| clmul::square_into(&mut a.to_vec(), b),
        |a, b| clmul::scale_add(&mut a.to_vec(), b, &[1; 4]),
    ];
    for call in calls {
        call(&a[..20], &a[..20]);
        for (x, y) in [(20, 3), (3, 20), (20, 21)] {
            assert!(std::panic::catch_unwind(|| call(&a[..x], &a[..y])).is_err());
        }
    }
}

#[test]
fn lists_match_the_plain_rule() {
    let a: Vec<Element> = samples().into_iter().map(Element).collect();
    let b: Vec<Element> = samples().into_iter().rev().map(Element).collect();
    let s = a[9].0;
    for n in 0..a.len() {
        let (a, b) = (&a[a.len() - n..], &b[..n]);
        let each = |f: &dyn Fn(usize) -> Words| (0..n).map(|i| Element(f(i))).collect::<Vec<_>>();
        let (products, squares) =
            (each(&|i| lowered(plain(&a[i].0, &b[i].0))), each(&|i| lowered(plain(&a[i].0, &a[i].0))));
        let scaled = each(&|i| core::array::from_fn(|w| a[i].0[w] ^ lowered(plain(&b[i].0, &s))[w]));
        for hard in [true, false] {
            let mut out = [b.to_vec(), a.to_vec(), b.to_vec(), a.to_vec()];
            if hard {
                clmul::times_into(&mut out[0], a, b);
                clmul::times_each(&mut out[1], b);
                clmul::square_into(&mut out[2], a);
                clmul::scale_add(&mut out[3], b, &s);
            } else {
                soft::times_into(&mut out[0], a, b);
                soft::times_each(&mut out[1], b);
                soft::square_into(&mut out[2], a);
                soft::scale_add(&mut out[3], b, &s);
            }
            assert!(out[0] == products && out[1] == products && out[2] == squares && out[3] == scaled);
        }
    }
}

#[test]
fn blocks_mix_by_the_plain_rule() {
    let v: Vec<Element> = samples().into_iter().map(Element).collect();
    for (blocks, size, count) in [(1, 25, 25), (2, 13, 12), (3, 9, 7), (4, 6, 6), (8, 3, 3), (5, 5, 0)] {
        let (w, mut want) = (&v[9..9 + blocks], v.clone());
        for i in 0..count {
            let column: Vec<Element> = (0..blocks).map(|m| v[m * size + i].clone()).collect();
            want[i] = Element(soft::inner(w, &column));
        }
        let (mut hard, mut other) = (v.clone(), v.clone());
        clmul::mix(&mut hard, w, size, count);
        soft::mix(&mut other, w, size, count);
        assert!(hard == want && other == want);
    }
}
