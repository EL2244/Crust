//! The inner verifier (aggregate-inner-proof.md), generic over the context: on native values it is the native
//! verifier, and a recording context gives the circuit with which the wrap and the outer systems verify inner
//! proofs.
//!
//! verify takes the message words, com and the bitmap, the count s as a hint, and the proof's words, and
//! returns the claims that leave (section 10): on the slot table, and on the wirings gamma, beta, alpha and
//! omega. verify_native also holds each of these claims against its table, which an outer system folds
//! instead.
//!
//! The submodules follow the specification: ring_check (section 5), arithmetic and cells (section 6), link
//! (section 7), rounds (the round forms and product trees of section 1), slot_table and wirings (section 10),
//! digest (the link of the digest words) and key_links (unregistered-keys.md, section 5). The Boolean half,
//! the closing rounds and the opening (sections 8 and 9) are forms::boolean_half.

pub mod ring_check;

pub mod cells;
pub mod link;
pub mod rounds;
pub(crate) mod slot_table;
pub mod wirings;

pub mod arithmetic;
pub mod digest;
#[cfg(not(feature = "module"))]
pub(crate) mod key_links;

use crate::boolean::opening::Claim;
use crate::boolean::opening::GroupClaims;
use crate::boolean::opening::Weights;
use crate::forms::boolean_half::MessageClaim;
use crate::forms::boolean_half::Session;
use crate::forms::boolean_half::TableClaim;
use crate::lattice::inner::key_table::Draw;
use crate::lattice::inner::link::Shape;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::field::E;
use crate::outer::keccak::HW;
use crate::outer::transcript::Verifier;
use rayon::prelude::*;

/// The claims that leave the inner verifier (aggregate-inner-proof.md, section 10), and the count of proof
/// words read.
#[must_use = "each claim must be held against its table"]
pub struct Leaving<V> {
    /// The claim on the slot table.
    pub table: TableClaim<V>,
    /// The claims on the wirings gamma, beta, alpha and omega, with their names.
    pub wires: Vec<(&'static str, arithmetic::Wire<V>)>,
    /// The count of proof words read.
    pub used: usize,
}
/// Sample(o) of aggregate-inner-proof.md, section 4: the cap of oracle o of group 1 (O2 or O3) and the claim
/// of its sample.
pub(crate) fn read_oracle<C: Ctx>(
    s: &InnerSystem,
    o: usize,
    c: &mut C,
    tr: &mut Verifier<C>,
) -> (Vec<C::V>, Claim<C::V>) {
    let (p, g) = (&s.setup.params, &s.setup.params.groups[1]);
    let cap = tr.read_digests(c, p.com_words(&g.shape(o), g.queries) / HW).into_iter().flatten().collect();
    let m = g.log_msg;
    let pt = tr.chals(c, m + 6 + g.kappa - 1);
    let top = c.ck(o as u64);
    (
        cap,
        Claim {
            p_row: pt[..m].to_vec(),
            w_bit: Weights::Eq(pt[m..m + 6].to_vec()),
            w_col: Weights::Eq([&pt[m + 6..], &[top][..]].concat()),
            value: tr.read_e(c),
        },
    )
}
/// Verifies an inner proof on one message (two-layer-variants.md, section 3): on the message words, com and
/// the bitmap, with the count s, SPARE plus the bitmap's weight, as a hint. It returns the claims that leave,
/// the digest words as the transcript absorbed them, and s as a word, which the rank check ties to the
/// bitmap. A wrap builds its digest sum and its count of indices from them.
pub fn verify<C: Ctx>(
    s: &InnerSystem,
    c: &mut C,
    lanes: &[C::V],
    com: &[C::V],
    bitmap: &[C::V],
    count: u64,
    proof: &[u64],
) -> (Leaving<C::V>, Vec<C::V>, C::V) {
    let (leaves, clear, count, _) =
        run(s, c, [lanes, &[]], com, bitmap, count, proof, None::<fn(&[E], &[E]) -> E>);
    (leaves, clear, count)
}
/// Verifies an inner proof whose slots each have a message of their own: the digest of the messages ends the
/// statement, no message word is absorbed, and a claim on the message table leaves too. mv gives its value as
/// a hint.
#[allow(clippy::too_many_arguments)]
pub fn verify_each<C: Ctx>(
    s: &InnerSystem,
    c: &mut C,
    digest: &[C::V],
    com: &[C::V],
    bitmap: &[C::V],
    count: u64,
    proof: &[u64],
    mv: impl FnOnce(&[E], &[E]) -> E,
) -> (Leaving<C::V>, MessageClaim<C::V>) {
    assert_eq!(digest.len(), HW);
    let (leaves, _, _, message) = run(s, c, [&[], digest], com, bitmap, count, proof, Some(mv));
    (leaves, message.expect("the closing rounds leave the claim"))
}
/// The verifier's steps, on the message words or on the messages' digest.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn run<C: Ctx>(
    s: &InnerSystem,
    c: &mut C,
    [lanes, digest]: [&[C::V]; 2],
    com: &[C::V],
    bitmap: &[C::V],
    count: u64,
    proof: &[u64],
    mv: Option<impl FnOnce(&[E], &[E]) -> E>,
) -> (Leaving<C::V>, Vec<C::V>, C::V, Option<MessageClaim<C::V>>) {
    let n = s.p.log_keys;
    assert!(com.len() == 1 + (HW << s.p.cap_log) && bitmap.len() == (1 << n) / 64);
    // The n + 1 bits of s, and the bitmap's bits.
    let s_bits: Vec<C::V> = c.scope("inner count", |c| {
        let b: Vec<_> = (0..=n).map(|k| c.hint_k_as(count >> k & 1, "signer count bit")).collect();
        c.assert_bits(&b);
        b
    });
    let cnt = c.comb_k(&s_bits, &(0..=n).map(|k| 1u64 << k).collect::<Vec<_>>());
    let bits: Vec<C::V> =
        c.each("inner bitmap", bitmap.len(), |c, i| c.bits(&bitmap[i])).into_iter().flatten().collect();
    // The statement (aggregate-inner-proof.md, section 4), its pad, then the digest words.
    let mut st: Vec<C::V> = s
        .stmt_prefix()
        .iter()
        .map(|x| c.ck(*x))
        .chain(com.iter().cloned())
        .chain(bitmap.iter().cloned())
        .chain([cnt.clone()])
        .chain(digest.iter().cloned())
        .collect();
    st.resize(st.len() + s.pad(lanes.len(), st.len()), c.zero());
    let (mut ses, cw) = Session::start(c, &s.setup, proof, lanes, &st, s.digest_words());
    let Lattice { lo, wires, coms, claims } = lattice(s, c, &mut ses, com, &s_bits, &bits);
    // Links 0 and 1, then the Boolean half, the closing rounds and the opening (sections 8 and 9).
    let p = digest::push_links(c, &mut ses, &lo.l, s.layout.plane_base, &cw, n);
    let at = [&lo.l.bit[..], &lo.l.word[..]].concat();
    let (used, table, message) = ses.finish_in(
        c,
        cnt.clone(),
        &mut |c, _, ps, pj| digest::link_eval(c, &p, &at, ps, pj),
        vec![GroupClaims { coms, claims: &claims, aligned: false, shared: 0 }],
        mv,
    );
    (Leaving { table, wires, used }, cw, cnt, message)
}
/// What the lattice half leaves: the link's claims, the claims on the four wirings, and group 1's caps and
/// claims.
pub(super) struct Lattice<V> {
    /// The link's claims.
    pub lo: link::Out<V>,
    /// The claims on the wirings gamma, beta, alpha and omega.
    pub wires: Vec<(&'static str, arithmetic::Wire<V>)>,
    /// The caps of O2 and O3.
    pub(crate) coms: Vec<Vec<V>>,
    /// Group 1's claims.
    pub claims: Vec<Claim<V>>,
}
/// The lattice half, which inner proofs over a key table and over the slots' own keys share: the ring check,
/// the arithmetic table and the link (aggregate-inner-proof.md, sections 5 to 7). bits are the bitmap's;
/// there are none where the slots hold their own keys.
pub(super) fn lattice<C: Ctx>(
    s: &InnerSystem,
    c: &mut C,
    ses: &mut Session<C>,
    com: &[C::V],
    s_bits: &[C::V],
    bits: &[C::V],
) -> Lattice<C::V> {
    let n = s.p.log_keys;
    let cap: Vec<[C::V; HW]> = com[1..].chunks(HW).map(|d| core::array::from_fn(|i| d[i].clone())).collect();
    // The ring check in both halves, which reads the sample of O2 at its place in the transcript.
    let mut o2 = None;
    let cl = c.scope("ring check", |c| {
        ring_check::verify(c, &mut ses.tr, &s.p, s_bits, &cap, |c, tr| o2 = Some(read_oracle(s, 0, c, tr)))
    });
    // Sample(O3).
    let (cap3, smp3) = read_oracle(s, 1, c, &mut ses.tr);
    let (cap2, smp2) = o2.expect("the ring check reads O2");
    let sh = &s.shape;
    // Each half's CLEAR: the clear items at clear_at and zeros up to the constants. The halves share clear_at
    // and the constants' offsets.
    let end = s.konsts[0].iter().map(|x| x.0).min().unwrap_or(sh.nclear).min(sh.nclear);
    let clear: Vec<Vec<C::V>> = cl
        .iter()
        .map(|h| {
            let mut v = vec![c.zero(); end];
            assert_eq!(h.len(), s.clear_at.len());
            for (it, at) in h.iter().zip(&s.clear_at) {
                v[*at..*at + it.len()].clone_from_slice(it)
            }
            v
        })
        .collect();
    let tr = &mut ses.tr;
    // R0, R1, the link and R2 to R8, each over both halves (sections 6 and 7).
    ring_check::grind(c, tr, Draw::r0(s.p.log_keys));
    let ch = arithmetic::draw(c, tr, sh);
    let row_claims = c.scope("row check", |c| arithmetic::verify_rows(c, tr, sh, &ch));
    let shape = if s.p.keyless { Shape::any(n) } else { Shape::registered(n) };
    let xi = [&row_claims.pt[..shape.form().lk()], &row_claims.pt[sh.lr..]].concat();
    let lo = c.scope("link", |c| link::verify(c, tr, shape, &xi, &row_claims.ll, &row_claims.nl));
    let g = arithmetic::GClaims {
        g: (lo.g_pt.clone(), lo.g_value.clone()),
        gk: (lo.gk_pt.clone(), lo.gk_value.clone()),
        ga: lo.ga.clone(),
    };
    let out = c.scope("arithmetic table", |c| {
        arithmetic::verify_after_link(
            c,
            tr,
            sh,
            &ch,
            &row_claims,
            &g,
            [&clear[0], &clear[1]],
            [&s.konsts[0], &s.konsts[1]],
            bits,
            s_bits,
            s.lay.hc,
        )
    });
    // Group 1's claims. A claim on O2 or O3 has the half coordinate first in p_row.
    let h = 1usize << s.half();
    let kp = s.pi_rows();
    let mut col = lo.k_pi[kp..].to_vec();
    col.resize(s.half() + 1, c.zero());
    let on_fold = Claim {
        w_col: Weights::Eq(col),
        w_bit: Weights::Eq(lo.k_key[..6].to_vec()),
        p_row: [&[lo.k_half.clone()][..], &lo.k_key[6..], &lo.k_u[..], &lo.k_pi[..kp]].concat(),
        value: lo.k_value.clone(),
    };
    let claims: Vec<Claim<C::V>> = [smp2, smp3, on_fold]
        .into_iter()
        .chain(out.on_table.iter().map(|x| {
            let mut w = vec![c.zero(); 2 * h];
            for (i, j) in s.kept.iter().enumerate() {
                w[h + i] = x.wcol[*j].clone()
            }
            Claim {
                w_col: Weights::Table(w),
                w_bit: Weights::Table(x.wbit.clone()),
                p_row: x.prow.clone(),
                value: x.value.clone(),
            }
        }))
        .collect();
    let wires = out.wires.into_iter().chain([("omega", lo.omega.clone())]).collect();
    Lattice { lo, wires, coms: vec![cap2, cap3], claims }
}
/// A wiring's extension at a claim's point, from the class's arithmetic table (aggregate-inner-proof.md,
/// section 10).
pub(crate) fn wire_at(t: &crate::outer::exponent::XTab, name: &str, w: &arithmetic::Wire<E>) -> E {
    use crate::outer::exponent::DFP;
    use crate::outer::exponent::LG;
    use crate::outer::exponent::NONE;
    use crate::outer::field::eq_table;
    if name == "omega" {
        use crate::forms::boolean_half::b;
        use crate::forms::boolean_half::e;
        let v = |x: &[E]| x.iter().map(|y| b(*y)).collect::<Vec<_>>();
        let form = crate::lattice::inner::link::Form::of(t);
        return e(crate::lattice::inner::link::omega_at_of(form, &v(&w.row), &v(&w.col)));
    }
    let gm = &t.gamma[t.mc.0 << LG..(t.mc.0 + (1 << t.mc.1)) << LG];
    let (v, l, n) = match name {
        "gamma" => (gm, t.mc.1, 1 << LG),
        "beta" => (&t.beta[..], t.lc, DFP),
        "alpha" => (&t.alpha[..], t.lc, DFP),
        _ => panic!("no wiring {name}"),
    };
    // Entry i of run r has the row r + 2^l i. The eq tables are cut in two, since whole ones would have more
    // entries than v.
    let cut = w.col.len() / 2;
    let [runs, places, low, high] = [&w.row[..l], &w.row[l..], &w.col[..cut], &w.col[cut..]].map(eq_table);
    let entry = |(x, p): (&u32, &E)| *p * low[*x as usize & ((1 << cut) - 1)] * high[*x as usize >> cut];
    let run = |(x, r): (&[u32], &E)| {
        *r * x.iter().zip(&places).filter(|x| *x.0 != NONE).map(entry).fold(E::ZERO, |a, b| a + b)
    };
    v.par_chunks(n)
        .zip(&runs)
        .filter(|x| x.0.iter().any(|y| *y != NONE))
        .map(run)
        .reduce(|| E::ZERO, |a, b| a + b)
}
/// The native verifier of an inner proof on one message, under the caller's salt. It also holds each claim
/// that leaves against its table.
pub fn verify_native(
    s: &InnerSystem,
    salt: &crate::outer::hash::Salt,
    lanes: &[u64],
    com: &[u64],
    bitmap: &[u64],
    count: u64,
    proof: &[u64],
) -> Result<(), &'static str> {
    let named = (lanes, s.setup.prep.public.len());
    native(s, salt, named, com, bitmap, count, proof, |c, l, m, t| {
        (verify(s, c, l, m, t, count, proof).0, ())
    })
}
/// The native verifier of an inner proof whose slots each have a message of their own. table gives the value
/// of the message table at a point (slot, row); the caller computes it and the digest from one list. The
/// result is that value. A value that came with the proof would make the check void.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_native_each(
    s: &InnerSystem,
    salt: &crate::outer::hash::Salt,
    digest: &[u64],
    com: &[u64],
    bitmap: &[u64],
    count: u64,
    proof: &[u64],
    table: impl FnOnce(&[E], &[E]) -> E,
) -> Result<E, &'static str> {
    native(s, salt, (digest, HW), com, bitmap, count, proof, |c, l, m, t| {
        let (o, x) = verify_each(s, c, l, m, t, count, proof, table);
        (o, x.value)
    })
}
/// The native check around run, which gives the claims that leave and the result. lanes names the messages
/// and must have the given length.
#[allow(clippy::too_many_arguments)]
fn native<T>(
    s: &InnerSystem,
    salt: &crate::outer::hash::Salt,
    (lanes, len): (&[u64], usize),
    com: &[u64],
    bitmap: &[u64],
    count: u64,
    proof: &[u64],
    run: impl FnOnce(&mut crate::outer::context::Native, &[E], &[E], &[E]) -> (Leaving<E>, T),
) -> Result<T, &'static str> {
    use crate::forms::boolean_half::b;
    use crate::forms::boolean_half::e;
    // verify takes the count as n + 1 bits and itself refuses 0 and values above 2^n; a wider count has no
    // such bits.
    if count >> (s.p.log_keys + 1) != 0 {
        return Err("signer count");
    }
    // Lengths that arrive are refused here and not asserted below, so that a verifier given words of another
    // length returns an error and does not panic.
    if lanes.len() != len {
        return Err("message words");
    }
    if com.len() != 1 + (HW << s.p.cap_log) {
        return Err("com length");
    }
    if bitmap.len() != (1 << s.p.log_keys) / 64 {
        return Err("bitmap length");
    }
    let mut c = crate::outer::context::Native::new();
    let k = |c: &crate::outer::context::Native, x: &[u64]| x.iter().map(|w| c.ck(*w)).collect::<Vec<_>>();
    let (l, m, t) = (k(&c, lanes), k(&c, com), k(&c, bitmap));
    let salt = salt.map(|w| c.ck(w));
    c.set_salt(salt);
    let (o, out) = run(&mut c, &l, &m, &t);
    c.result()?;
    if o.used != proof.len() {
        return Err("proof length");
    }
    let v = |x: &[E]| x.iter().map(|y| b(*y)).collect::<Vec<_>>();
    if e(crate::boolean::linear_check::closing::table_at(
        &s.setup.prep.circuit,
        &s.setup.prep.public,
        &v(&o.table.row),
        &v(&o.table.col),
        b(o.table.lambda),
    )) != o.table.value
    {
        return Err("slot table");
    }
    for (n, w) in &o.wires {
        if wire_at(&s.shape, n, w) != w.value {
            return Err(n);
        }
    }
    Ok(out)
}
