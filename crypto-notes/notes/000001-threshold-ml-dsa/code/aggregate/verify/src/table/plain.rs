//! The plain file form of a term list (aggregate-proof-system.md, section 6).
use crate::field::E;
use crate::table::terms::Terms;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

fn put(out: &mut Vec<u8>, numbers: &[u64]) {
    for &number in numbers {
        let mut x = number;
        while x >= 128 {
            out.push(x as u8 | 128);
            x >>= 7
        }
        out.push(x as u8)
    }
}

/// The list in the plain form, with each value listed once, by rising limbs.
pub(crate) fn plain(t: &Terms<4>) -> Vec<u8> {
    let used = t.templates.iter().flat_map(|p| p.entries.iter().map(|e| e.3));
    let used = used.chain(t.terms.iter().map(|x| x.coef)).filter(|v| *v != E::ONE);
    let mut values: BTreeMap<[u64; 4], u64> = used.map(|v| (v.0, 0)).collect();
    for (i, place) in values.values_mut().enumerate() {
        *place = i as u64 + 1
    }
    let place = |v: E<4>| values.get(&v.0).copied().unwrap_or(0);
    let mut out = b"TRW1".to_vec();
    put(&mut out, &[t.mu_max, t.m_max, t.lty].map(u64::from));
    t.types.iter().for_each(|d| put(&mut out, &[d.mu, d.m, d.rb].map(u64::from)));
    put(&mut out, &[values.len() as u64]);
    values.keys().for_each(|v| put(&mut out, v));
    put(&mut out, &[t.templates.len() as u64]);
    for p in &t.templates {
        put(&mut out, &[p.rb.into(), p.entries.len() as u64]);
        for &(sel, r, c, e) in &p.entries {
            put(&mut out, &[u64::from(sel) << 12 | u64::from(r) << 6 | u64::from(c), place(e)])
        }
    }
    put(&mut out, &[t.terms.len() as u64]);
    for x in &t.terms {
        let r = x.run;
        put(&mut out, &[x.ty.into(), x.tpl.into(), r.r0, r.sr, r.c0, r.sc, r.len, place(x.coef)])
    }
    out
}
