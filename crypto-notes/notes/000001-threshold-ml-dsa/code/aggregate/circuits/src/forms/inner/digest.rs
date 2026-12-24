//! The link of the digest words on O1 (link 1 of aggregate-inner-proof.md, section 8): its point, its value
//! from the digest words, and the closed form of its weights' extension, which the closing rounds read. The
//! digest words are the spare slots' runs of the plane block (section 2).

use crate::lattice::inner::arithmetic::SPARE_LOG;
use crate::lattice::inner::digest::BLOCKS_1;
use crate::lattice::inner::digest::BLOCKS_2;
use crate::lattice::inner::digest::HOLDERS;
use crate::lattice::inner::digest::LOG_LEN;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::digest::first_run;
use crate::outer::context::Ctx;
use crate::outer::field::E;
use crate::outer::opening::eq_wires;
use crate::outer::opening::fold_list;
/// The link's slot point and word point, with eq tables over the 16 words of a block and over the blocks.
pub struct Point<V> {
    /// The slot point: the coordinates after the word point's, with zeros up to the count of slot bits.
    pub pl: Vec<V>,
    /// The word point.
    cw: Vec<V>,
    /// The eq table of the word point over the 16 words of a block.
    lo: Vec<V>,
    /// The eq table of the word point over the blocks.
    blk: Vec<V>,
}
/// The points from the challenge u, for 2^n slots: the word point and then the slot point are u and its
/// repeated squares.
pub fn point<C: Ctx>(c: &mut C, u: &C::V, n: usize) -> Point<C::V> {
    let mut cw = vec![u.clone()];
    while cw.len() < LOG_LEN + SPARE_LOG {
        let x = c.sq(&cw[cw.len() - 1]);
        cw.push(x)
    }
    let mut pl = cw.split_off(LOG_LEN);
    pl.resize(n, c.zero());
    Point { pl, lo: eq_wires(c, &cw[..4], 16), blk: eq_wires(c, &cw[4..], BLOCKS_2.end), cw }
}
/// The link's value, sum_(k, x) eq(pl, k) eq(cw, x) g_k[x] over the digest words g: one dot a block, one a
/// slot, then the fold over the spare slots.
pub fn value<C: Ctx>(c: &mut C, g: &[C::V], p: &Point<C::V>) -> C::V {
    let ([firsts, seconds], n) = (HOLDERS, [BLOCKS_1.len(), BLOCKS_2.len()]);
    assert_eq!(g.len(), 16 * (firsts * n[0] + seconds * n[1]));
    let d = c.each("digest block", g.len() / 16, |c, b| c.dot(&g[16 * b..][..16], &p.lo));
    let runs = |k: usize, sum: usize| &d[first_run(k, sum)..][..n[sum]];
    let both = [&p.blk[BLOCKS_1], &p.blk[BLOCKS_2]].concat();
    let mut s = c.each("digest slot", seconds, |c, k| c.dot(&[runs(k, 0), runs(k, 1)].concat(), &both));
    // A spare slot with no second sum adds nothing from its second runs, while the weight reads those blocks.
    // So the link ties them to zero.
    s.extend(
        c.each("digest slot of c1", firsts - seconds, |c, k| c.dot(runs(seconds + k, 0), &p.blk[BLOCKS_1])),
    );
    s.resize(SPARE, c.zero());
    fold_list(c, &s, &p.pl[..SPARE_LOG])
}
/// Pushes link 0 on the plane block, then link 1 on the digest words, whose point it draws and returns for
/// link_eval.
pub(crate) fn push_links<C: Ctx>(
    c: &mut C,
    ses: &mut crate::forms::boolean_half::Session<C>,
    l: &super::rounds::BitClaim<C::V>,
    plane_base: usize,
    words: &[C::V],
    n: usize,
) -> Point<C::V> {
    use crate::forms::boolean_half::Link;
    ses.links.push(Link { tau: l.row.clone(), base: plane_base, log_len: 10, value: l.value.clone() });
    let u = ses.tr.chal(c);
    let p = point(c, &u, n);
    let value = value(c, words, &p);
    ses.links.push(Link {
        tau: p.pl.clone(),
        base: crate::lattice::inner::digest::BASE,
        log_len: LOG_LEN,
        value,
    });
    p
}
/// The weights of links 0 and 1 at the linear check's point: link 0's eq(at, (ps, pj)), at being the bit and
/// word points of its claim, and link 1's closed form. The length of pj names the link: 10 word coordinates
/// for link 0, LOG_LEN for link 1.
pub(crate) fn link_eval<C: Ctx>(c: &mut C, p: &Point<C::V>, at: &[C::V], ps: &[C::V], pj: &[C::V]) -> C::V {
    if pj.len() == 10 { c.eq_eval(at, &[ps, pj].concat()) } else { weight(c, p, ps, pj) }
}
/// The extension of link 1's weights at (ps, pj), 6 bit coordinates and LOG_LEN word coordinates: bit b of
/// word x weighs eq(cw, x) X^b in the digest words' blocks, and zero elsewhere.
pub fn weight<C: Ctx>(c: &mut C, p: &Point<C::V>, ps: &[C::V], pj: &[C::V]) -> C::V {
    assert!(ps.len() == 6 && pj.len() == LOG_LEN);
    // The extension of b -> X^b, one factor for each bit of b.
    let mut f: Vec<_> =
        (0..6).map(|k| c.add(&c.one(), &c.scale(&ps[k], E::from_k(1 ^ 1 << (1 << k))))).collect();
    let at = eq_wires(c, &pj[4..], BLOCKS_2.end);
    let pick = |v: &[C::V]| [&v[BLOCKS_1], &v[BLOCKS_2]].concat();
    f.push(c.eq_eval(&p.cw[..4], &pj[..4]));
    f.push(c.dot(&pick(&p.blk), &pick(&at)));
    c.prod(&f)
}
