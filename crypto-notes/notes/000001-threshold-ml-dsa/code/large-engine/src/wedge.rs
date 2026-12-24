//! The wedge dealing on points, on keys of three holders, and the list that aims the slots of its words.
use crate::Abort;
use crate::base::Base;
use crate::base::Matrix;
use crate::base::Planes;
use crate::base::Ring;
use crate::groups;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::points;
use crate::points::Element;
use crate::points::Terms;
use crate::supply;
use crate::supply::Dealt;
use crate::supply::Kind;
use crate::text::Text;
use mldsa::keccak::Stream;

/// The degree of a wire, and the words s of a deal.
fn sizes(terms: &Terms, kind: Kind) -> (usize, usize) {
    let degree = terms.f + kind.slots(terms) - 1;
    (degree, terms.n - degree - 2)
}

/// Whether a wire of which each dealer deals this many words takes the wedge.
pub(crate) fn serves(terms: &Terms, kind: Kind, words: usize) -> bool {
    let s = sizes(terms, kind).1;
    let plain = matches!(kind, Kind::Wire(crate::program::Shape::Plain | crate::program::Shape::Level));
    matches!(kind, Kind::Wire(_) | Kind::Gate) && !plain && s >= 2 && 2 * words >= s
}

/// The s receivers with a correction: the holders above the degree, but for the dealer or else the first of them.
fn tied(terms: &Terms, degree: usize, p: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(terms.n);
    for j in degree + 1..terms.n {
        if j != p.max(degree + 1) {
            out.push(j);
        }
    }
    out
}

/// One stream for each key of three.
pub(crate) fn streams(keys: &[Key], terms: &Terms, me: usize, rid: &Digest) -> Vec<Stream> {
    let (all, mut out) = (groups::of(terms.n, me), Vec::with_capacity(keys.len()));
    for i in 0..keys.len() {
        let (low, top) =
            (terms.ends(all[i][0] as usize, all[i][1] as usize), terms.number(all[i][2] as usize));
        out.push(hash::prf(&keys[i], "large-engine/wedge", &[rid, &low, &[top as u8]]));
    }
    out
}

/// The values at the holders above the degree, and then at further points, of the polynomials through the first holders.
/// In a span of lanes whose dealer is one of these, the next holder takes its place, and x gets the dealer's point.
fn extend<B: Base>(
    x: &mut Planes<B>,
    weights: &[Element],
    nodes: usize,
    spans: &[(usize, usize, usize)],
) -> Planes<B> {
    let w = B::RING.planes();
    let mut gap = x.rows(nodes * w, w);
    gap.add_scaled(&points::expand::<B>(&weights[..nodes], nodes).times(&x.rows(0, nodes * w)), B::neg(1));
    for i in 0..spans.len() {
        let (from, len, p) = spans[i];
        if p < nodes {
            let point =
                points::expand::<B>(&[points::inverse::<B>(&weights[p])], 1).times(&gap.part(from, len));
            for c in 0..w {
                B::add_lanes(x.plane_mut(p * w + c), from, point.plane(c), 0, len);
            }
        }
    }
    points::expand::<B>(weights, nodes).times(&x.rows(0, nodes * w))
}

/// Row a of the values of dealer p, for the own row of each other dealer and then all rows of the own deals.
fn rows<B: Base>(
    (terms, me): (&Terms, usize),
    streams: &mut [Stream],
    dealt: &Dealt<B>,
    deals: usize,
) -> (Planes<B>, Vec<(usize, usize)>) {
    let (n, w, all, mut blocks, mut at) =
        (terms.n, B::RING.planes(), groups::of(terms.n, me), Vec::new(), vec![0; 2 * terms.n]);
    for k in 0..2 * n {
        if k % n != me && dealt.deals(terms, if k < n { k } else { me }) {
            let first = blocks.len() * deals;
            at[k] = first;
            blocks.push(if k < n { (k, me) } else { (me, k - n) });
        }
    }
    let mut up = Planes::<B>::new(n * w, blocks.len() * deals);
    let (mut down, mut one) = (up.clone(), Planes::<B>::new(1, w * deals));
    for i in 0..3 * streams.len() {
        let g = all[i / 3];
        let (p, a, b) =
            (g[i % 3] as usize, g[(i % 3 == 0) as usize] as usize, g[2 - (i % 3 == 2) as usize] as usize);
        if dealt.deals(terms, p) {
            B::draw(&mut streams[i / 3], &mut one.data, w * deals, B::RING.bits());
            for c in 0..w {
                if b != me {
                    let to = at[if p == me { n + a } else { p }];
                    B::add_lanes(up.plane_mut(b * w + c), to, &one.data, c * deals, deals);
                }
                if a != me {
                    let to = at[if p == me { n + b } else { p }];
                    B::add_lanes(down.plane_mut(a * w + c), to, &one.data, c * deals, deals);
                }
            }
        }
    }
    up.add_scaled(&down, B::neg(1));
    (up, blocks)
}

/// Forms the drafts on the words of all dealers. A dealer appends its list, and gets the slots of its words.
pub(crate) fn deal<B: Base>(
    (terms, me): (&Terms, usize),
    streams: &mut [Stream],
    (kind, dealt): (Kind, &mut Dealt<B>),
    out: &mut Text,
) -> Option<Planes<B>> {
    let ((degree, s), w, words) = (sizes(terms, kind), B::RING.planes(), dealt.words());
    let (nodes, deals, mut first, mut rest) = (degree + 1, words.div_ceil(s), Vec::new(), Vec::new());
    for j in 0..terms.n + kind.slots(terms) {
        let point = if j < terms.n { terms.point::<B>(j) } else { terms.slot::<B>(j - terms.n) };
        if j < nodes { first.push(point) } else { rest.push(point) }
    }
    let (weights, (mut x, blocks), mut spans) =
        (points::lagrange::<B>(&first, &rest), rows((terms, me), streams, dealt, deals), Vec::new());
    for k in 0..blocks.len() {
        spans.push((k * deals, deals, blocks[k].0));
    }
    let met = extend(&mut x, &weights[..(s + 1) * nodes], nodes, &spans);
    let (mut drafts, mut all) = (x.rows(nodes * w, (s + 1) * w), Planes::<B>::new(terms.n * w, words));
    drafts.add_scaled(&met, B::neg(1));
    for k in 0..blocks.len() {
        let ((p, a), tied) = (blocks[k], tied(terms, degree, blocks[k].0));
        for c in 0..w {
            let plane = all.plane_mut(a * w + c);
            for q in 0..words {
                B::put(plane, q, B::get(drafts.plane((tied[q % s] - nodes) * w + c), k * deals + q / s));
            }
            if p != me {
                dealt.add(terms, p, c, plane);
                plane.fill(B::Word::default());
            }
        }
    }
    if !dealt.deals(terms, me) {
        return None;
    }
    let (mut met, tied) = (extend(&mut all, &weights, nodes, &[(0, words, me)]), tied(terms, degree, me));
    for c in 0..w {
        let own = if me < nodes { all.plane(me * w + c) } else { met.plane((me - nodes) * w + c) };
        dealt.add(terms, me, c, own);
    }
    for k in w..s * w {
        let (i, j, c) = (k / w, tied[k / w], k % w);
        let (mut gap, mut list) = (all.rows(j * w + c, 1), Planes::<B>::new(1, listed(words, s, i)));
        B::add_scaled(&mut gap.data, met.plane_mut((j - nodes) * w + c), B::neg(1));
        for d in 0..deals {
            B::add_lanes(&mut list.data, d * i, &gap.data, d * s, i.min(words - d * s));
        }
        out.put_all(&list, B::RING.bits());
    }
    Some(met.rows((s + 1) * w, kind.slots(terms) * w))
}

/// The values that a dealer lists on one column of receiver number i: those of the words before the i-th of each deal.
fn listed(words: usize, s: usize, i: usize) -> usize {
    words / s * i + i.min(words % s)
}

/// The unknowns on the coordinates of the slots, and the first coordinates that fix them. Those past the slots name the
/// cover of a gate.
fn aim<B: Base>(terms: &Terms, kind: Kind, p: usize) -> (Matrix, Vec<usize>) {
    let last = if kind == Kind::Gate { supply::weights::<B>(terms, p) } else { Vec::new() };
    let (w, unknowns) = (B::RING.planes(), kind.unknowns::<B>(terms, &last));
    let (mut map, mut base, mut taken) =
        (Matrix::new(kind.slots(terms) * w, unknowns.len()), Vec::new(), Vec::new());
    for u in 0..map.cols {
        for k in 0..unknowns[u].len() * w {
            let (s, x) = unknowns[u][k / w];
            map.at[(s * w + k % w) * map.cols + u] = x[k % w];
        }
    }
    for r in 0..map.rows + map.cols {
        let mut row = vec![0u64; map.cols.div_ceil(64)];
        for u in 0..map.cols {
            let bit = if r < map.rows { map.row(r)[u] & 1 } else { (r - map.rows == u) as u64 };
            row[u / 64] |= bit << (u % 64);
        }
        if taken.len() < map.cols && (B::RING == Ring::Q || supply::independent(&mut base, row)) {
            taken.push(r);
        }
    }
    (map, taken)
}

/// Lists the slots less those that the word should have, and gives the unknowns. At a gate, cover holds the values that
/// the points of the others give, and the stream for the own point.
pub(crate) fn list<B: Base>(
    (terms, me): (&Terms, usize),
    (kind, mut slots): (Kind, Planes<B>),
    cover: Option<(&Planes<B>, &Planes<B>)>,
    out: &mut Text,
) -> Planes<B> {
    let (map, taken) = aim::<B>(terms, kind, me);
    let (mut square, mut known) = (Matrix::new(map.cols, map.cols), Planes::<B>::new(map.cols, slots.count));
    if let Some((values, _)) = cover {
        let lanes = aim::<B>(terms, Kind::Wire(crate::program::Shape::Lanes), me).0;
        slots.add_scaled(&lanes.times(values), B::neg(1));
    }
    for i in 0..taken.len() {
        if taken[i] < map.rows {
            square.at[i * map.cols..(i + 1) * map.cols].copy_from_slice(map.row(taken[i]));
            known.plane_mut(i).copy_from_slice(slots.plane(taken[i]));
        } else if let Some((_, own)) = cover {
            square.at[i * map.cols + taken[i] - map.rows] = 1;
            known.plane_mut(i).copy_from_slice(own.plane(taken[i] - map.rows));
        }
    }
    let unknowns = square.inverse::<B>().expect("an information set").times(&known);
    slots.add_scaled(&map.times(&unknowns), B::neg(1));
    for r in 0..map.rows {
        if !taken.contains(&r) {
            out.put_all(&slots.rows(r, 1), B::RING.bits());
        }
    }
    unknowns
}

/// Reads column c of receiver number i in the first list, and adds it with its mirror image.
fn take_column<B: Base>(
    (tied, s, words): (&[usize], usize, usize),
    (i, c): (usize, usize),
    text: &mut Text,
    out: &mut Planes<B>,
) -> Result<(), Abort> {
    let w = B::RING.planes();
    let list = text.take_all::<B>(1, listed(words, s, i), B::RING.bits())?;
    for d in 0..words.div_ceil(s) {
        B::add_lanes(out.plane_mut(tied[i] * w + c), d * s, &list.data, d * i, i.min(words - d * s));
        for t in 0..if d * s + i < words { i } else { 0 } {
            B::put(out.plane_mut(tied[t] * w + c), d * s + i, B::neg(B::get(&list.data, d * i + t)));
        }
    }
    Ok(())
}

/// Reads both lists of dealer p: the corrections at all holders, and then those of the slots.
pub(crate) fn take<B: Base>(
    terms: &Terms,
    (kind, p, words): (Kind, usize, usize),
    text: &mut Text,
) -> Result<Planes<B>, Abort> {
    let ((degree, s), w, bits) = (sizes(terms, kind), B::RING.planes(), B::RING.bits());
    let (tied, mut out, mut good) =
        (tied(terms, degree, p), Planes::<B>::new((terms.n + kind.slots(terms)) * w, words), Ok(()));
    for k in w..s * w {
        if good.is_ok() {
            good = take_column((&tied, s, words), (k / w, k % w), text, &mut out);
        }
    }
    good?;
    let taken = aim::<B>(terms, kind, p).1;
    for r in 0..kind.slots(terms) * w {
        if good.is_ok() && !taken.contains(&r) {
            good = text.take::<B>(out.plane_mut(terms.n * w + r), 0, words, bits);
        }
    }
    good?;
    Ok(out)
}
