//! The prover's side of the Boolean half of the inner proof, specs/aggregate-inner-proof.md, section 8.
//! It also proves the sample of the slot oracle O1 of section 4.
//! The checked side lives in `circuits::boolean::rounds`, whose items this module re-exports.
pub use circuits::boolean::rounds::*;

use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::linear_check::*;
use crate::boolean::linear_check::{self};
use crate::boolean::transcript::*;
use crate::boolean::zerocheck::ZerocheckOut;
use crate::boolean::zerocheck::{self};

use rayon::prelude::*;

use crate::boolean::link_sums;
use crate::boolean::opening::kernels::eq_table8;
use crate::boolean::simd::Buf;
use crate::boolean::simd::E8;
use crate::boolean::tail::Tail;
/// Draws the slot point and the word point of the sample of the slot oracle O1, and writes its value.
/// Returns the sample and, for each slot, the sum of its words weighted by `eq` at the word point.
/// `t` is the tail of `w` over the circuit's used words.
pub fn prove_sample(p: &Prepared, w: &Witness, t: &Tail, tr: &mut Prover) -> (SlotSample, Vec<E>) {
    let c = &p.circuit;
    let (tau, p_j) = (tr.challenges(w.n), tr.challenges(c.log_words()));
    // Build eq(p_j, .) as the product of the tables of its low and high coordinates.
    let half = p_j.len() / 2 + 1;
    let (lo, hi) = (eq_table8(&p_j[..half], E::ONE), eq_table(&p_j[half..]));
    let mut eq = Buf::<E>::pooled(1 << p_j.len());
    eq.par_chunks_mut(1 << half).zip(hi).for_each(|(to, h)| {
        to.chunks_mut(8)
            .zip(lo.iter())
            .for_each(|(to, l)| to.copy_from_slice(&l.mul(E8::splat(h)).to_array()))
    });
    let g = link_sums::word_sums(w, t, &c.used, &eq);
    let lo = w.n / 2;
    let (a, b) = (eq_table(&tau[..lo]), eq_table(&tau[lo..]));
    let value = g
        .par_chunks(1 << lo)
        .zip(b)
        .map(|(g, b)| {
            let mut t = EAcc::default();
            for (x, y) in g.iter().zip(&a) {
                t.add_prod(*x, *y);
            }
            t.reduce() * b
        })
        .reduce(|| E::ZERO, |x, y| x + y);
    tr.write(value);
    (SlotSample { tau, p_j, value }, g)
}
/// A link claim with the data that the prover needs to prove it.
pub struct ProverLink {
    /// The claim itself.
    pub link: Link,
    /// The weight table; on a wide slot, the weights of the words and then those of the bits.
    pub m: Vec<E>,
    /// The weighted sums of the link for each slot, if the caller has them; otherwise they are computed.
    pub g: Option<Vec<E>>,
}
/// Proves the Boolean half: the zerocheck over the links and the sample of O1, then the linear check.
/// With `closing = Some(s)`, it also runs the closing rounds, over a selector of `s` slots.
/// `t` is the tail of `w` over the circuit's used words.
#[allow(clippy::too_many_arguments)]
pub fn prove_with_tail(
    p: &Prepared,
    w: &Witness,
    t: &Tail,
    bind: Option<(SlotSample, Vec<E>)>,
    mut links: Vec<ProverLink>,
    o: Options,
    closing: Option<usize>,
    tr: &mut Prover,
) -> Final {
    let c = &p.circuit;
    // Words that vary by slot must sit at the public positions, and these need the closing rounds.
    let (at, units) = (w.by_slot.positions(), c.units.len());
    let each = !at.is_empty();
    assert!(!each || (at == p.public && closing.is_some() && at.iter().all(|x| x.0 < units || x.1 % 3 == 2)));
    for l in &links {
        observe_link(&l.link, tr);
    }
    let wide = p.wide.as_deref().map(|x| (x, w, t));
    let sums = |l: &ProverLink| match wide {
        Some(_) => {
            let (words, bits) = l.m.split_at(1 << l.link.log_len);
            link_sums::product_sums(w, t, l.link.base, words, bits)
        }
        None => link_sums::row_sums(w, t, l.link.base, &l.m),
    };
    let mut g: Vec<Vec<E>> = links.par_iter_mut().map(|l| l.g.take().unwrap_or_else(|| sums(l))).collect();
    let (bind, bg) = bind.unzip();
    g.extend(bg);
    let cs = carried(links.iter().map(|l| &l.link), bind.as_ref());
    // On a wide slot the zerocheck keeps no table, and the linear check builds its own.
    let (zc, table) = if wide.is_some() {
        (zerocheck::rounds_tail(c, w, t, o.skip_pow, &cs, g, tr), crate::boolean::simd::Buf::pooled(0))
    } else {
        zerocheck::prove_tail(c, w, t, o.skip_pow, &cs, g, tr)
    };
    let by_slot = if each {
        crate::boolean::partial::contract(&w.by_slot.columns(), &[&zc.rho_out]).remove(0)
    } else {
        vec![]
    };
    let ls: Vec<(Link, &[E])> =
        links.iter().enumerate().map(|(q, l)| (moved(&l.link, &zc, q), &l.m[..])).collect();
    let (claim, col_table) = linear_check::prove_in(
        c,
        &p.plan,
        &linear_input(&zc, bind),
        &table,
        &ls,
        o.log_row,
        closing.map(|s| (&p.public[..], s, &by_slot[..])),
        wide,
        tr,
    );
    Final { claim, col_table, table }
}

/// Builds the linear check's input from the zerocheck's output, with the sample of O1 if there is one.
pub fn linear_input(z: &ZerocheckOut, bind: Option<SlotSample>) -> LinearInput {
    LinearInput {
        r_t: z.r_t.clone(),
        kappa: zerocheck::kappa().to_vec(),
        rho: z.rho,
        rho_out: z.rho_out.clone(),
        rho_t: z.rho_t.clone(),
        rho_y: z.rho_y.to_vec(),
        ood: bind.map(|b| Ood { p_j: b.p_j }),
    }
}
/// The result of the Boolean half: the claim on O1 that the opening takes, with the prover's tables.
pub struct Final {
    /// The claim on the bits of O1.
    pub claim: EvalClaim,
    /// The table contracted over the low `log_row` coordinates of the word index.
    pub col_table: Vec<E>,
    /// The full table at the claim's slot point, or an empty buffer on a wide slot.
    pub table: crate::boolean::simd::Buf<E>,
}
/// Settings of the Boolean half.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The proof-of-work setting that the zerocheck takes.
    pub skip_pow: u32,
    /// The count of low coordinates of the word point that lie in the opening's row point.
    pub log_row: usize,
}
/// Returns link `l` at the zerocheck's output point, with the value of carried claim `q`.
pub fn moved(l: &Link, z: &ZerocheckOut, q: usize) -> Link {
    Link { tau: z.rho_out.clone(), value: z.carried[q], base: l.base, log_len: l.log_len }
}
