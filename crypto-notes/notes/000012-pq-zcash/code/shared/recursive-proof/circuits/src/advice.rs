//! The advice file `a.ID` for the parts of a circuit, as `tools/PartAdvice.lean` reads it: for each part its op list with
//! the columns of its ports and its layout, then the places of the inner verifier's blocks and words.
use crate::compile::Compiled;
use crate::program::*;

/// A repeated part is written once, for copy 0; `first` and `copies` say how to move it.
pub fn write(parts: &[Part], c: &Compiled, (first, copies): (u32, u32)) -> Vec<u64> {
    let mut o = vec![first as u64, copies as u64, parts.len() as u64];
    let form = |o: &mut Vec<u64>, f: &Form| {
        o.push(f.len() as u64);
        o.extend(f.iter().flat_map(|e| [e.0 as u64, e.1]));
    };
    for (p, l) in parts.iter().zip(&c.layouts) {
        o.push(p.name.len() as u64);
        o.extend(p.name.bytes().map(u64::from));
        o.extend(&p.image);
        o.push(2 * p.ports.len() as u64);
        o.extend(p.ports.iter().zip(&l.ports).flat_map(|(q, &c)| [q.0 as u64, c as u64]));
        o.push(l.vars.len() as u64);
        for (i, f) in &l.vars {
            o.push(*i as u64);
            form(&mut o, f);
        }
        o.push(l.blocks.len() as u64);
        o.extend(l.blocks.iter().flat_map(|b| [b.0 as u64, b.1 as u64]));
        o.push(l.fresh.len() as u64);
        for (r, j, f) in &l.fresh {
            o.extend([*r as u64, *j as u64]);
            form(&mut o, f);
        }
    }
    for l in [&c.virtual_blocks, &c.virtual_words] {
        o.push(l.len() as u64);
        o.extend(l.iter().flat_map(|b| [b.0 as u64, b.1 as u64]));
    }
    o
}
