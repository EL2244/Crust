//! Forest paths (B.4). In work circuits the same calls can instead prove a tag absent.
use crate::{gadget::*, hash::*, *};
use prover::circuit::*;

/// Which tree the path starts in; at most one gate is set.
pub struct Start<'a> {
    pub debit: &'a Kv,
    pub credit: &'a Kv,
    pub g: &'a Kv,
    pub absent: Option<&'a Kv>,
}
pub struct Read {
    /// inputs of the leaf call and of the call over the batch's three roots
    pub leaf: [Kv; 12],
    pub roots: [Kv; 12],
    pub sigma: Dv,
    pub beta: Dv,
    pub unit: Kv,
    pub epoch: Kv,
    /// the position: 2 bits a digit, the block's place in its epoch from bit 32, the epoch from bit 48
    pub position: Kv,
    pub next: Kv,
    /// the beacon read from the directory, on a proof of absence
    pub dir_beta: Dv,
}
pub struct Roots {
    pub forest: Dv,
    pub dir: Dv,
}
#[derive(Clone, Default)]
pub struct MaskWit {
    pub leaf: [u64; 12],
    pub path: base::Path,
}

/// The mask tree has a 64-bit word for each subtree of 54 state words, and follows the digits of the g tree.
fn mask(x: &mut Gx, on: &Kv, digit: &[(Kv, Kv)], w: &MaskWit) -> Dv {
    let t = x.k(app(MASKTREE, 0));
    let (leaf, mut cur) = x.call(&t, &free(12), &w.leaf);
    let three = |x: &Gx, d: &(Kv, Kv)| vec![x.not(&d.0.xor(&d.1)), d.0.clone(), d.1.clone()];
    let (hi, lo) = (three(x, &digit[5]), three(x, &digit[4]));
    let row = x.pick(&hi, &[leaf[..3].to_vec(), leaf[3..6].to_vec(), leaf[6..9].to_vec()]);
    let word = x.pick(&lo, &row.into_iter().map(|w| vec![w]).collect::<Vec<_>>()).remove(0);
    let factor = |x: &Gx, d: &(Kv, Kv), s: u32| x.k(1).xor(&d.0.scale(1 ^ 1 << s)).xor(&d.1.scale(1 ^ 1 << (2 * s)));
    let mut bit = factor(x, &digit[0], 1);
    for (d, s) in digit[1..4].iter().zip([3, 6, 18]) {
        let f = factor(x, d, s);
        bit = x.mul(&bit, &f);
    }
    let set = base::and(x.c, &word, &bit);
    x.eq_if("load.mask", on, &[set], &[bit]);
    for j in 0..MASK {
        let (s, t) = (w.path.get(j).cloned().unwrap_or_default().1, x.k(app(MASKTREE, j as u64 + 1)));
        cur = x.c.node(&t, &cur, &digit[6 + j].0, &digit[6 + j].1, [&s[0], &s[1]]);
    }
    cur
}

/// Hashes 'cur' up to the forest root or, for a proof of absence in epoch e, a leaf of K_e up to the directory root.
pub fn read(
    x: &mut Gx,
    p: &Params,
    from: Start,
    cur: &Dv,
    e: &Kv,
    path: &base::Path,
    mw: Option<&MaskWit>,
    roots: &Roots,
) -> Read {
    let on = sum(&[from.debit, from.credit, from.g]);
    let (leaf_at, dir_at, idle) = (LOWER + 2 + p.block + EPOCH, p.absent + 1, app(IDLE, 0));
    let (mut cur, mut tree, mut digits, mut inputs) = (cur.clone(), cur.clone(), vec![], vec![]);
    for j in 0..p.forest() {
        let (place, s) = path.get(j).cloned().unwrap_or_default();
        let upper = |j: usize| match j {
            _ if j == LOWER => app(BATCH3, 0),
            _ if j == LOWER + 1 => app(BATCH, 0),
            _ if j == leaf_at => app(EPOCHLEAF, 0),
            _ if j < LOWER + 2 + p.block => app(BLOCKTIER, (j - LOWER - 1) as u64),
            _ if j < leaf_at => app(EPOCHTIER, (j - LOWER - 1 - p.block) as u64),
            _ => app(TOPTIER, (j - leaf_at) as u64),
        };
        let mut t = x.k(idle);
        if j < LOWER {
            for (g, dom) in [(from.debit, DEBIT), (from.credit, CREDIT), (from.g, G)] {
                t = t.xor(&g.scale(app(dom, j as u64) ^ idle));
            }
        } else {
            t = t.xor(&on.scale(upper(j) ^ idle));
        }
        if let Some(a) = from.absent {
            let ta = if j < dir_at {
                app(K, j as u64)
            } else if j == dir_at {
                dir_link(6)
            } else if j <= dir_at + DIR {
                app(DIRTREE, (j - dir_at) as u64)
            } else {
                idle
            };
            t = t.xor(&a.scale(ta ^ idle));
            if j == dir_at {
                t = t.xor(&x.mul(a, e));
            }
        }
        // the calls that join the tiers have a fixed place for the value that comes from below
        let fixed = if j == LOWER {
            Some((from.credit.clone(), from.g.clone()))
        } else if j == LOWER + 1 || j == leaf_at {
            Some((x.k(1), zero()))
        } else {
            None
        };
        let d = match (&fixed, from.absent) {
            (Some(f), None) => f.clone(),
            _ => x.trit(place),
        };
        if let (Some(f), Some(_)) = (&fixed, from.absent) {
            x.eq_if("path.place", &on, &[d.0.clone(), d.1.clone()], &[f.0.clone(), f.1.clone()]);
        }
        if j == 0 {
            x.zero_if("path.place", from.debit, &[d.1.clone()]);
        }
        if j == 1 {
            x.zero_if("path.place", &from.credit.xor(from.g), &[d.1.clone()]);
        }
        if let (true, Some(a)) = (j == dir_at, from.absent) {
            x.implies("path.place", a, &d.0);
        }
        if j == LOWER {
            tree = cur.clone();
            if let Some(w) = mw {
                let m = mask(x, from.g, &digits, w);
                cur = dv(&x.sel(from.g, &cur, &m));
            }
        }
        let (input, out) = x.c.node_iv(&t, &cur, &d.0, &d.1, [&s[0], &s[1]]);
        if j == LOWER + 1 {
            x.eq_if("load.root", from.g, &input[8..], &tree);
        }
        if let (true, Some(a)) = (j == dir_at + DIR, from.absent) {
            x.eq_if("absent.root", a, &out, &roots.dir);
        }
        digits.push(d);
        inputs.push(input);
        cur = out;
    }
    x.eq_if("path.root", &on, &cur, &roots.forest);
    let epoch = inputs[leaf_at][9].clone();
    let mut position = epoch.scale(1 << 48);
    let places = (0..LOWER)
        .map(|j| (j, 2 * j))
        .chain((0..p.block).map(|j| (LOWER + 2 + j, 20 + 2 * j)))
        .chain((0..EPOCH).map(|j| (LOWER + 2 + p.block + j, 32 + 2 * j)));
    for (j, at) in places {
        position = position.xor(&digits[j].0.scale(1 << at)).xor(&digits[j].1.scale(2 << at));
    }
    let next = position.xor(&x.k(1)).xor(&digits[0].0.scale(2));
    Read {
        leaf: inputs[0].clone(),
        roots: inputs[LOWER].clone(),
        sigma: dv(&inputs[LOWER + 1]),
        beta: dv(&inputs[leaf_at]),
        unit: inputs[leaf_at][8].clone(),
        epoch,
        position,
        next,
        dir_beta: dv(&inputs[dir_at][8..]),
    }
}
