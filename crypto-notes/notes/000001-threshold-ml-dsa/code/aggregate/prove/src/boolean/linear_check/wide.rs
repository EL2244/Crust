//! The first rounds of the linear check for a slot of unregistered keys (specs/unregistered-keys.md, section
//! 5). These rounds bind the steps of one block. On each side, the weights of the block circuit in a block
//! are a factor on the block's index times the weights of one block. So the rounds run on three parts: the
//! sum of the blocks under each side's factors, and the signature circuit's blocks together with the links
//! and the sample of `O1`.
use super::*;
use crate::boolean::tail::Tail;
use crate::boolean::wide::{BL, POLYS, SIG_AT, TL, Wide, sig_word};
use crate::boolean::zerocheck::table::zhat_blocks;

/// Gives each term its sums against the table `z`, which has `2^tl` steps a lane.
/// All terms must share the lanes and steps of the first term.
fn with_sums(mut terms: Vec<Dense>, z: &[E], tl: usize) -> Vec<Dense> {
    let Some(&Dense { lane, from, .. }) = terms.first() else { return terms };
    let (lanes, steps) = (terms[0].w.len(), terms[0].f.len());
    let w: Vec<Vec<[V; KARA]>> =
        terms.iter().map(|d| d.w.iter().flatten().map(|x| kara(*x)).collect()).collect();
    let one = |t: usize| {
        let (mut a, word) = (vec![Dot::new(); w.len()], |l: usize| &z[(((lane + l) << tl) + t) << 6..][..64]);
        for l in 0..lanes {
            for (g, (y, next)) in word(l).chunks(8).zip(word((l + 1) % lanes).chunks(8)).enumerate() {
                next.chunks(2).for_each(|x| _mm_prefetch::<_MM_HINT_T0>(x.as_ptr().cast()));
                let y = kara(load_aos(y));
                a.iter_mut().zip(&w).for_each(|(a, w)| a.add(&y, &w[8 * l + g]))
            }
        }
        a.into_iter().map(Dot::sum).collect()
    };
    let sums: Vec<Vec<E>> = (from..from + steps).into_par_iter().with_min_len(2).map(one).collect();
    terms.iter_mut().enumerate().for_each(|(i, d)| d.z = sums.iter().map(|x| x[i]).collect());
    terms
}
/// Sends the rounds over the steps of a block and returns the weights and the table over blocks, lanes and
/// bits. Each link comes with its factor in the batched claim, and `sel` multiplies the constants.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn first_rounds(
    (x, w, t): (&Wide, &Witness, &Tail),
    inp: &LinearInput,
    al: &[E; 6],
    lag: &[E; 64],
    v: &[Vec<Word>],
    vo: &[Word],
    links: Vec<(&(Link, &[E]), E)>,
    sel: E,
    out: &mut Rounds,
) -> Pair {
    let [by, low] = [BL..TL, 0..BL].map(|at| [&inp.r_t, &inp.rho_t].map(|r| eq_table(&r[at.clone()])));
    // A link gives one term for each lane that it weighs, over the blocks from its first live word there to
    // its last.
    let mut rows = vec![];
    for ((l, m), by) in links {
        assert!(l.log_len >= TL && m.len() == 64 + (1 << l.log_len));
        let (words, bits) = m.split_at(1 << l.log_len);
        for (f, lane) in words.chunks(1 << TL).zip(l.base >> TL..) {
            let live = |x: &[E]| x.iter().any(|e| !e.is_zero());
            let Some(last) = f.chunks(1 << BL).rposition(live) else { continue };
            let steps = f.chunks(1 << BL).position(live).unwrap_or(last) << BL..(last + 1) << BL;
            rows.push((lane, word_soa(bits), steps.start, &f[steps], by))
        }
    }
    // Part `p` without its table: side `p` of the blocks for `p` below 2, else the signature.
    // The last entry of the result is the part's constant.
    let weights = |p: usize| {
        let (c, plan) = ([&x.block, &x.sig][p / 2], &x.plans[p / 2]);
        let cut = |r: &[E]| r[..c.tl].to_vec();
        let mut sd = sides(c, &LinearInput { r_t: cut(&inp.r_t), rho_t: cut(&inp.rho_t), ..inp.clone() }, al);
        for (k, s) in sd.iter_mut().enumerate() {
            s.eq_t = match p {
                2 => by[k][POLYS..].iter().flat_map(|b| low[k].iter().map(move |t| *b * *t)).collect(),
                _ if p == k => low[k].clone(),
                _ => vec![E::ZERO; 1 << BL],
            }
        }
        let (from, blocks) = if p < 2 { (0, by[p][..POLYS].iter().copied().sum()) } else { (SIG_AT, E::ONE) };
        let terms = [&v[0][..], vo, &v[1][..]]
            .into_iter()
            .zip(unit_steps(c, &sd))
            .filter(|d| d.1.iter().any(|f| !f.is_zero()));
        let terms: Vec<Dense> =
            terms.map(|(w, f)| Dense { lane: 0, w: w.to_vec(), from, f, z: vec![] }).collect();
        let (mut sparse, konst) =
            rayon::join(|| build_sparse(c, plan, &sd, lag, v, &[]), || constants(c, &sd, lag));
        sparse.keys.iter_mut().filter(|_| p == 2).for_each(|j| *j = sig_word(*j));
        (sparse, terms, konst * blocks)
    };
    let weights = || -> (Vec<_>, _) {
        let sample = || inp.ood.as_ref().map(|o| (eq_table(&o.p_j[TL..]), sample_term(o, TL, al[5])));
        rayon::join(|| (0..3usize).into_par_iter().map(weights).collect(), sample)
    };
    let read = rows.iter().filter(|x| x.2 < SIG_AT).map(|x| x.0).min().unwrap_or(32);
    let table = || zhat_blocks(&x.full, w, t, &inp.rho_out, by.each_ref().map(|b| &b[..POLYS]), read);
    let ((parts, sample), tab) = rayon::join(weights, table);
    let used = |l: usize, steps: core::ops::Range<usize>| {
        steps.step_by(1 << BL).all(|t| tab.used[32 * l + (t >> BL)])
    };
    // The table must hold every block that the signature or a link reads.
    assert!(
        (0..25).all(|l| used(l, SIG_AT..1 << TL)) && rows.iter().all(|x| used(x.0, x.2..x.2 + x.3.len()))
    );
    out.konst = sel * parts.iter().map(|p| p.2).sum::<E>();
    let part = |(p, (sparse, terms, _)): (usize, (Sparse, Vec<Dense>, E))| {
        let (z, tl, used) =
            if p < 2 { (&tab.sums[p], BL, vec![true; 32]) } else { (&tab.z, TL, tab.used.clone()) };
        Part { sparse, zt: ZTab::new(z, used, BL, tl), dense: with_sums(terms, z, tl), pairs: vec![] }
    };
    let row = |(lane, bits, from, f, by): (usize, Word, usize, &[E], E)| {
        with_sums(
            vec![Dense { lane, w: vec![bits], from, f: f.iter().map(|e| *e * by).collect(), z: vec![] }],
            &tab.z,
            TL,
        )
    };
    let sample = || {
        let (el, d) = sample?;
        let one = |t: usize| {
            let mut acc = [Acc8::new(); 4];
            for (l, e) in el.iter().enumerate() {
                let blocks = tab.in_k[32 * ((l << BL) + t)..][..32].chunks(8);
                acc.iter_mut().zip(blocks).for_each(|(a, y)| a.add_prod(load_aos(y), E8::splat(*e)))
            }
            crate::boolean::arr::map(acc, |a| a.reduce().to_array())
        };
        let sums: Vec<_> = (0..1usize << BL).into_par_iter().map(one).collect();
        Some(Dense { z: (0..1 << TL).map(|t| sums[t % (1 << BL)].as_flattened()[t >> BL]).collect(), ..d })
    };
    let others = || rayon::join(|| rows.into_par_iter().flat_map_iter(row).collect::<Vec<_>>(), sample);
    let (mut parts, others): (Vec<_>, _) =
        rayon::join(|| parts.into_par_iter().enumerate().map(part).collect(), others);
    // The links and the sample weigh the full table, so they join the signature's part.
    parts[2].dense.extend(others.0.into_iter().chain(others.1));
    for _ in 0..BL {
        let r = out.send(parts.par_iter_mut().map(Part::round).reduce(|| (E::ZERO, E::ZERO), add));
        parts.par_iter_mut().for_each(|p| p.fold(r))
    }
    let mut all = parts.pop().expect("three parts");
    // Each side's part of the blocks joins the last part as one term, under that side's factors on the
    // blocks.
    for (p, by) in parts.iter().zip(&by) {
        all.dense.push(Dense { lane: 0, w: p.weights(), from: 0, f: by[..POLYS].to_vec(), z: vec![] })
    }
    all.pair(|| tab.bound(&out.point))
}
