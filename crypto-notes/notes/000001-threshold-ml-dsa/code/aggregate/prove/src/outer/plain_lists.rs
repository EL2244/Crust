//! The plain form of a term list (aggregate-proof-system.md section 6, plain file form), and the placement of
//! a circuit as the checks of the relation in Lean read it.
use super::context::Circuit;
use super::terms::Terms;
use crate::outer::field::ED;
use std::collections::BTreeMap;

/// The element 1, which takes value index 0.
const ONE: [u64; ED] = {
    let mut o = [0; ED];
    o[0] = 1;
    o
};

/// Writes a minimal unsigned LEB128 integer.
fn put(o: &mut Vec<u8>, mut x: u64) {
    while x >= 128 {
        o.push(x as u8 | 128);
        x >>= 7
    }
    o.push(x as u8)
}

/// The list in the plain form, each value listed once, in increasing order of its limbs (limb 0 first).
pub fn write(t: &Terms) -> Vec<u8> {
    let used = t.tpls.iter().flat_map(|p| p.ents.iter().map(|e| e.e)).chain(t.terms.iter().map(|x| x.coef));
    let mut vals: BTreeMap<[u64; ED], u64> = used.filter(|v| *v != ONE).map(|v| (v, 0)).collect();
    for (i, v) in vals.values_mut().enumerate() {
        *v = i as u64 + 1
    }
    let ix = |v: &[u64; ED]| if *v == ONE { 0 } else { vals[v] };
    let mut o = b"TRW1".to_vec();
    for x in [t.st.mu, t.st.m, t.st.lty] {
        put(&mut o, x as u64)
    }
    for d in &t.dims {
        for x in [d.mu, d.m, d.rb] {
            put(&mut o, x as u64)
        }
    }
    put(&mut o, vals.len() as u64);
    for v in vals.keys() {
        for &x in v {
            put(&mut o, x)
        }
    }
    put(&mut o, t.tpls.len() as u64);
    for p in &t.tpls {
        put(&mut o, p.rb as u64);
        put(&mut o, p.ents.len() as u64);
        for e in &p.ents {
            put(&mut o, (e.sel as u64) << 12 | (e.r as u64) << 6 | e.c as u64);
            put(&mut o, ix(&e.e))
        }
    }
    put(&mut o, t.terms.len() as u64);
    for x in &t.terms {
        for f in [x.ty, x.tpl, x.run.r0, x.run.sr, x.run.c0, x.run.sc, x.run.len] {
            put(&mut o, f as u64)
        }
        put(&mut o, ix(&x.coef));
    }
    o
}

/// The placement of a circuit as six arrays: free words, calls, AND slots, rows, groups and linear rows. Each
/// array is a count and then its entries, as 64-bit little-endian words. Calls are indexed by the number
/// under which they were opened, with 2^40 for a number that no call ran under.
pub fn placement(c: &Circuit) -> Vec<u8> {
    let wide = |v: &[u32]| v.iter().map(|&x| u64::from(x)).collect::<Vec<u64>>();
    let mut calls = vec![1 << 40; c.run_order.iter().max().map_or(0, |&u| u as usize + 1)];
    for (&u, &n) in c.run_order.iter().zip(&c.place.call) {
        calls[u as usize] = n.into()
    }
    let p = &c.place;
    let arrays = [wide(&p.wire), calls, wide(&p.and), wide(&p.row), wide(&p.group), wide(&p.lin)];
    let words = arrays.iter().flat_map(|a| core::iter::once(a.len() as u64).chain(a.iter().copied()));
    words.flat_map(u64::to_le_bytes).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::layout::Stack;
    use crate::outer::terms::Dim;
    use crate::outer::terms::Ent;
    use crate::outer::terms::Run;
    use crate::outer::terms::Template;
    use crate::outer::terms::Term;

    /// The plain form of aggregate-proof-system.md section 6 for a list of one table, with the element X listed as
    /// value 1.
    #[test]
    fn the_plain_form_is_that_of_the_specification() {
        let mut x = [0; ED];
        x[0] = 2;
        let ents = vec![Ent { sel: 0, r: 1, c: 2, e: ONE }, Ent { sel: 1, r: 0, c: 0, e: x }];
        let t = Terms {
            st: Stack { mu: 6, m: 5, lty: 0 },
            dims: vec![Dim { mu: 6, m: 5, rb: 5 }],
            tpls: vec![Template { rb: 5, ents }],
            terms: vec![Term { ty: 0, tpl: 0, run: Run::point(0, 0), coef: ONE }],
        };
        let mut want = b"TRW1".to_vec();
        want.extend([6, 5, 0, 6, 5, 5, 1]);
        want.extend(x.iter().map(|&w| w as u8));
        want.extend([1, 5, 2, 66, 0, 0x80, 0x20, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0]);
        assert_eq!(write(&t), want);
    }
    /// Calls are listed by the number under which they were opened, and a number with no call holds 2^40.
    #[test]
    fn a_placement_is_six_counted_arrays() {
        let lay = crate::outer::layout::Layout { mu: 12, lu: 4, nb: 1, na: 1, mi: 4, sl: 6, cut: 0 };
        let mut c = Circuit::bare(lay, Default::default());
        let p = &mut c.place;
        (p.wire, p.call, p.and) = (vec![7, 8], vec![3, 4], vec![130]);
        (p.row, p.group, p.lin) = (vec![1], vec![], vec![2, 33]);
        c.run_order = vec![2, 0];
        let want = [2, 7, 8, 3, 4, 1 << 40, 3, 1, 130, 1, 1, 0, 2, 2, 33u64];
        assert_eq!(placement(&c), want.map(u64::to_le_bytes).concat())
    }
}
