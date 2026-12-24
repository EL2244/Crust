//! What the compiler of op lists (code/shared/recursive-proof/circuits) needs from the builder: raw blocks, words and rows.
pub use crate::circuit::Cx;
use crate::field::F;
use std::collections::HashMap;
pub type Form = Vec<(u32, F)>;
/// sum of products = c
#[derive(Clone)]
pub struct Row {
    pub ps: Vec<(Form, Form)>,
    pub c: Form,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Part {
    Main,
    Copies,
}
/// y^j times a form over K
fn lift(f: &Form, j: usize) -> Form {
    f.iter()
        .map(|e| {
            let mut c = [0; 3];
            c[j] = e.1 .0[0];
            (e.0, F(c))
        })
        .collect()
}
fn join<'a>(fs: impl Iterator<Item = &'a Form>) -> Form {
    fs.enumerate().flat_map(|(j, f)| lift(f, j)).collect()
}
/// Deals rows to the lanes (products, linear rows, sums of products). Three rows over K, weighted by 1, y and y^2, make one over F; products that share a factor need only one product.
pub fn deal(over_f: Vec<Row>, over_k: Vec<Row>, products: usize) -> [Vec<Row>; 3] {
    let mut o: [Vec<Row>; 3] = Default::default();
    for r in over_f {
        o[[1, 0, 2][r.ps.len().min(2)]].push(r);
    }
    let (mut lin, mut one, mut many) = (vec![], vec![], vec![]);
    for r in over_k {
        [&mut lin, &mut one, &mut many][r.ps.len().min(2)].push(r);
    }
    o[1].extend(lin.chunks(3).map(|g| Row { ps: vec![], c: join(g.iter().map(|r| &r.c)) }));
    for side in 0..2 {
        let key = |f: &Form| f.iter().map(|e| (e.0, e.1 .0[0])).collect::<Vec<_>>();
        let mut groups: HashMap<_, Vec<usize>> = HashMap::new();
        let mut taken = vec![false; one.len()];
        for (i, r) in one.iter().enumerate() {
            let s = if side == 0 { &r.ps[0].0 } else { &r.ps[0].1 };
            let g = groups.entry(key(s)).or_default();
            g.push(i);
            if g.len() == 3 {
                let q: Vec<&Row> = g.drain(..).inspect(|&i| taken[i] = true).map(|i| &one[i]).collect();
                let t = join(q.iter().map(|r| if side == 0 { &r.ps[0].1 } else { &r.ps[0].0 }));
                o[0].push(Row {
                    ps: vec![if side == 0 { (s.clone(), t) } else { (t, s.clone()) }],
                    c: join(q.iter().map(|r| &r.c)),
                });
            }
        }
        let mut i = 0;
        one.retain(|_| {
            i += 1;
            !taken[i - 1]
        });
    }
    // the rest go three to a sum of eight products, long ones first, filled up with single products; what is left of these goes to the product lane while it has room
    many.sort_by_key(|r| r.ps.len());
    while let Some(first) = many.pop().or_else(|| {
        while o[0].len() < products {
            o[0].push(one.pop()?);
        }
        one.pop()
    }) {
        let mut g = vec![first];
        while g.len() < 3 {
            let room = 8 - g.iter().map(|r| r.ps.len()).sum::<usize>();
            let fit = many.partition_point(|r| r.ps.len() <= room);
            if fit > 0 {
                g.push(many.remove(fit - 1));
            } else if room > 0 && !one.is_empty() {
                g.push(one.pop().unwrap());
            } else {
                break;
            }
        }
        o[2].push(Row {
            ps: g.iter().enumerate().flat_map(|(j, r)| r.ps.iter().map(move |p| (lift(&p.0, j), p.1.clone()))).collect(),
            c: join(g.iter().map(|r| &r.c)),
        });
    }
    o
}
