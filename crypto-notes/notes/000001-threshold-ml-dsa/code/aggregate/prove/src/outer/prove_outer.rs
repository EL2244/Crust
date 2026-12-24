//! The prover of the outer proof (aggregate-proof-system.md, section 7). The circuit's rows and matrices lie over E_4,
//! and every draw lies in E_2, so the transcript, the Keccak layers and the opening run in the build over E_2.
use super::context::Trace;
use super::params::Params;
use super::rows::RowRound;
use super::system::Kind;
use super::system::System;
use super::system::SystemProve;
use super::system::type_weight;
use super::tower::Lam;
use super::tower::iota;
use super::tower::iota_all;
use crate::outer::field::E;
use e2::field::E as E2;
use e2::simd::E8 as E28;
use e2::transcript::Prover;
use e2::transcript::ProverGrind;
use e2::weight_outer;
use gf128::outer as e2;

/// The parameters in the build over E_2.
pub fn two_params(p: &Params) -> e2::params::Params {
    let (l, f) = (&p.lay, p.frame().expect("the outer format"));
    let level = |l: &super::params::Level| e2::params::Level {
        k: l.k,
        rate: l.rate,
        fam: l.fam.clone(),
        grind: l.grind,
        ecap: l.ecap,
    };
    e2::params::Params {
        lay: e2::layout::Layout { mu: l.mu, lu: l.lu, nb: l.nb, na: l.na, mi: l.mi, sl: l.sl, cut: l.cut },
        levels: p.levels.iter().map(level).collect(),
        format: e2::params::ProofFormat::Outer(e2::params::Frame { class: f.class, gm: f.gm }),
    }
}

/// The rows' rounds over E_4 at the embedded draws: each message leaves through lam, which is linear over E_2.
struct Through<'a> {
    tr: &'a mut Prover,
    lam: Lam,
    // The draws, in their order.
    drawn: Vec<E2>,
}
impl RowRound for Through<'_> {
    fn round(&mut self, message: &[E], deg: usize) -> E {
        let sent: Vec<E2> = message.iter().map(|&e| self.lam.of(e)).collect();
        self.tr.send_e(&sent);
        let r = self.tr.chal_d(deg);
        self.drawn.push(r);
        iota(r)
    }
}

/// The words of a proof of the trace t in kind k. first holds the words of message 0 that the verifier knows: the id,
/// the word of type and kind, and the statement from word 1. After an error the caller tries another counter word.
pub fn prove(
    sys: &System,
    k: &Kind,
    ty: usize,
    t: &Trace,
    first: &[u64],
    counter: u64,
) -> Result<Vec<u64>, &'static str> {
    if sys.circs()[ty].lay != k.params.lay {
        return Err("the kind has another layout than the type");
    }
    let p = two_params(&k.params);
    let (frame, lay, w) = (p.frame().expect("the outer format"), p.lay, &t.w[..]);
    let mut tr = Prover::keyed(frame.class, false, first);
    tr.send(&[counter]);
    let com = e2::opening::commit(&p, w, &mut tr);
    let samples = e2::open_outer::first(&p, w, &mut tr);
    let states = e2::trace::States::new(&lay, w);
    let (rp, ..) = e2::keccak_layers::front::prove_slices(&lay, w, &states, &mut tr);
    drop(states);
    tr.pow(lay.m() + weight_outer::SWITCH_COINS + 1);
    let (delta, tau, rho) = (tr.chals(weight_outer::SWITCH_COINS), tr.chals(lay.m()), tr.chal());
    if tau.iter().any(|&x| x == E2::ZERO || x == E2::ONE) {
        return Err("a row weight is zero");
    }
    let inv: Vec<E> = tau.iter().map(|x| iota(x.inv())).collect();
    let mut through = Through { tr: &mut tr, lam: Lam::new(rho), drawn: Vec::new() };
    let (_, values) = super::rows::rounds(t.row_values(), &t.occ, &iota_all(&tau), &inv, &mut through);
    let rx: Vec<E2> = through.drawn.into_iter().rev().collect();
    values.iter().for_each(|v| tr.send(&v.0));
    tr.nonce(frame.gm);
    let (rs, rh, ts, m) = (tr.chals(2), tr.chal(), tr.chals(lay.sl), tr.chals(2));
    let mut om = e2::pool::Buf::<E28>::pooled(1 << (lay.mu - 3));
    weight_outer::switch(&rp, &delta, &mut om);
    type_weight(sys, ty).add_two(sys.pairs(), &rx, &rs, m[0], &Lam::new(rh), &mut om);
    weight_outer::add_statement(&lay, &ts, m[1], &mut om);
    e2::open_outer::open(&p, com, w, &mut om, samples, &mut tr);
    if tr.failed {
        return Err(
            "a nonce was not found, a fold drew r = 1 or two points were equal; try another counter word",
        );
    }
    Ok(tr.into_outer_words())
}
