//! The slot table (aggregate-inner-proof.md, sections 8 and 10) as tables of a stack: T and Kc as two bare
//! matrices in the stack's coordinates, and the point at which the closing rounds' claim on the slot table is
//! a claim on Tab.
//!
//! T'(rho, x, b) has rho = (b': 6, c, idx: L) and x = (p_j: word bits, p_s: 6). At b = 0 it is T(rho; x), the
//! parity of the terms of expression (c, idx) that put bit x of a word on bit b'. At b = 1 it is Kc(rho) at x
//! = 0, bit b' of the expression's constant, which is zero at the message positions. In the stack b'[0..4] is
//! the template row, b'[4..6] the selector, c row bit 4, idx the rows above, p_s the template column and p_j
//! the columns above, so that each Rot or Spread term of the circuit is one 64 x 64 block of a template. b is
//! the lowest table coordinate.

use crate::boolean::circuit::Circuit as Slot;
use crate::boolean::circuit::Term;
use crate::boolean::circuit::WordExpr;
use crate::boolean::rounds::Prepared;
use crate::boolean::wide;
use crate::det::HashMap;
use crate::forms::boolean_half::TableClaim;
use crate::outer::context::Circuit;
use crate::outer::context::Csr;
use crate::outer::field::E;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;

/// (column bits, row bits) of the slot table: (word bits + 6, 5 + L).
pub fn dims(cir: &Slot) -> (usize, usize) {
    (cir.log_words() + 6, 5 + crate::forms::boolean_half::close_bits(cir))
}

/// Every expression of the slot circuit with its row position (c, idx), and whether it lies at a message
/// position.
fn exprs<'a>(cir: &'a Slot, public: &[(usize, usize)]) -> Vec<(usize, usize, &'a WordExpr, bool)> {
    let nu = cir.units.len();
    let g = cir.gen_rows.iter().enumerate().flat_map(|(g, r)| {
        [&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2]
            .into_iter()
            .enumerate()
            .map(move |(e, x)| (0, 8 * g + e, x, (nu + g, e)))
    });
    let u = cir
        .units
        .iter()
        .enumerate()
        .flat_map(|(u, x)| x.input.iter().enumerate().map(move |(l, x)| (1, 32 * u + l, x, (u, l))));
    g.chain(u)
        .filter(|x| x.2.konst != 0 || !x.2.terms.is_empty())
        .map(|(c, idx, x, p)| (c, idx, x, public.contains(&p)))
        .collect()
}
/// Calls f on each set bit of m, lowest first.
fn bits(mut m: u64, mut f: impl FnMut(usize)) {
    while m != 0 {
        f(m.trailing_zeros() as usize);
        m &= m - 1
    }
}

/// The two bare matrices of T' (b = 0 and b = 1) for a slot of one circuit.
pub(crate) fn slot_table(cir: &Slot, public: &[(usize, usize)]) -> [Circuit; 2] {
    tables(&[(cir, 0)], public, dims(cir))
}
/// dims for the slot of a class. A wide slot's table holds its two small circuits.
pub(crate) fn dims_of(p: &Prepared) -> (usize, usize) {
    if p.wide.is_some() { (wide::WORD_BITS + 6, 5 + wide::IDX) } else { dims(&p.circuit) }
}
/// slot_table for the slot of a class. In a wide slot's table the block circuit's words, and the column of
/// its constants, start at word 2^(WORD_BITS - 1).
pub fn table_of(p: &Prepared) -> [Circuit; 2] {
    match &p.wide {
        Some(w) => tables(&[(&w.sig, 0), (&w.block, 1 << (wide::WORD_BITS - 1))], &[], dims_of(p)),
        None => slot_table(&p.circuit, &p.public),
    }
}
/// The tables of circuits side by side, each from its first word. Each is [Csr; 4] by selector, with rows r +
/// 16 c + 32 idx and columns s + 64 word.
fn tables(parts: &[(&Slot, usize)], public: &[(usize, usize)], (mu, m): (usize, usize)) -> [Circuit; 2] {
    let l = m - 5;
    let lay = Layout { mu, lu: 3, nb: 0, na: 0, mi: l, sl: 6, cut: 0 };
    // (b, selector, row) -> column -> parity.
    let mut acc: HashMap<(usize, usize, u32), HashMap<u32, bool>> = HashMap::default();
    let mut flip = |b: usize, sp: usize, c: usize, idx: usize, y: u32| {
        let row = ((sp & 15) + 16 * c + 32 * idx) as u32;
        let e = acc.entry((b, sp >> 4, row)).or_default().entry(y).or_insert(false);
        *e = !*e;
    };
    let all = parts.iter().flat_map(|(cir, first)| exprs(cir, public).into_iter().map(|x| (x, 64 * *first)));
    for ((c, idx, x, public), first) in all {
        assert!(idx < 1 << l);
        for t in &x.terms {
            match *t {
                Term::Rot { word, mask, rot } => bits(mask, |s| {
                    flip(0, (s + rot as usize) & 63, c, idx, (first + s + 64 * word as usize) as u32)
                }),
                Term::Spread { word, bit, mask } => {
                    bits(mask, |sp| flip(0, sp, c, idx, (first + bit as usize + 64 * word as usize) as u32))
                }
            }
        }
        if !public {
            bits(x.konst, |sp| flip(1, sp, c, idx, first as u32))
        }
    }
    let rows = 1usize << m;
    core::array::from_fn(|b| {
        let mats: [Csr<u32>; 4] = core::array::from_fn(|sel| {
            let mut csr = Csr::new();
            for x in 0..rows {
                let mut r: Vec<(u32, E)> = acc
                    .get(&(b, sel, x as u32))
                    .map(|h| h.iter().filter(|(_, v)| **v).map(|(y, _)| (*y, E::ONE)).collect())
                    .unwrap_or_default();
                r.sort_unstable_by_key(|t| t.0);
                csr.push(&r)
            }
            csr
        });
        Circuit::bare(lay, mats)
    })
}

/// The point of the stack at which the slot table's claim is a claim on Tab: column (p_s, p_j, zeros), row
/// (b'[0..4], c, idx, zeros), selector b'[4..6], and table coordinates (lambda, then the bits of ty0 above
/// bit 0). ty0 is even: T is table ty0 and Kc table ty0 + 1.
/// Then Tab(P) = (1 + lambda) T~(rho; p) + lambda eq(p, 0) Kc~(rho), the claim's value, since P is zero above
/// both tables' dimensions.
pub(crate) fn stack_point<V: Clone>(
    t: &TableClaim<V>,
    lj: usize,
    st: &Stack,
    ty0: usize,
    zero: &V,
    one: &V,
) -> Vec<V> {
    let l = t.row.len() - 7;
    assert!(
        t.col.len() == lj + 6
            && lj + 6 <= st.mu
            && 5 + l <= st.m
            && ty0.is_multiple_of(2)
            && ty0 + 1 < 1 << st.lty,
        "the slot table does not fit the stack"
    );
    let mut p: Vec<V> = Vec::with_capacity(st.vars());
    p.extend_from_slice(&t.col[lj..]);
    p.extend_from_slice(&t.col[..lj]);
    p.resize(st.mu, zero.clone());
    p.extend_from_slice(&t.row[..4]);
    p.push(t.row[6].clone());
    p.extend_from_slice(&t.row[7..]);
    p.resize(st.mu + st.m, zero.clone());
    p.extend_from_slice(&t.row[4..6]);
    p.push(t.lambda.clone());
    for k in 1..st.lty {
        p.push(if ty0 >> k & 1 == 1 { one.clone() } else { zero.clone() })
    }
    p
}
