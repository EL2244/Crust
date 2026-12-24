//! The false aggregator of the form near category 3.
use super::super::forge::*;
use super::*;
use crate::forms::level3::circuit;
use crate::forms::systems::OUTER_CODE;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::fold::Begun;
use crate::outer::params::LEVEL3_DIGEST_WORDS;
use crate::outer::system::Claim;
use crate::outer::system::SystemProve;
use crate::outer::system::prove_keyed;
use crate::outer::transcript::cheat;
use gf192::outer::transcript::cheat as layers;

/// The words before the Keccak layers: the counter, the root and the sample.
const BEFORE: usize = 1 + LEVEL3_DIGEST_WORDS + ED;
/// The words of the slices, which end the Keccak layers.
const SLICES: usize = 64 * gf192::outer::field::ED;

impl Aggregator {
    /// Aggregate under a lie.
    pub fn forge(&self, inner: &InnerProof, param_set: ParamSet, lie: Lie) -> Vec<u8> {
        let (c, q) = (&self.header, &self.q);
        let (form, kind, key) = q.at(param_set).unwrap();
        let w = Witness {
            lanes: read::words_of(inner.message()).to_vec(),
            salt: salt_of(&read::sigma(c)),
            inner: inner.witness().clone(),
        };
        let traced = |on: &Level3Prover| {
            let fold = |x: &[Claim<E>], mut b: Begun| {
                if let Lie::Accumulator = lie {
                    return any_claims(&q.sys.st, x, b);
                }
                q.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
                b.tr.out
            };
            let run = |x: &mut _| circuit(&q.sys.st, x, &kind.fmt, &q.base, key, &w, fold);
            // SAFETY: as in Level3Prover::prove. The circuit of 'on' was recorded under the rules that hold here.
            unsafe { trace(&on.sys, &kind.fmt, run, |_| ()) }
        };
        let make = || {
            if let Lie::Table = lie {
                let left_out = || {
                    let loose = Level3Prover::build(form, q.sys.st, kind.params.clone()).unwrap();
                    prove_keyed(&loose.sys, kind, OUTER_CODE, &traced(&loose), read::id_words(c), 0)
                };
                return cheat::without(cheat::Rule::FirstClaim, left_out);
            }
            let t = traced(q);
            let prove = || prove_keyed(&q.sys, kind, OUTER_CODE, &t, read::id_words(c), 0);
            // The Keccak layers run in the build over the smaller field, which counts its words and nonces apart.
            let (edge, short) = (matches!(lie, Lie::Edge), matches!(lie, Lie::ShortQueries));
            let layer = matches!(lie, Lie::Layer).then(|| {
                layers::change_word(None);
                let nonces = layers::with_nonces(|_| 63, |_| None, prove).1.places;
                ((layers::sent() - SLICES) / 2..).find(|n| !nonces.contains(n)).unwrap()
            });
            let word = match lie {
                Lie::RowRound => Some(BEFORE),
                Lie::OpeningRound => Some(BEFORE + ED * (2 * (kind.params.lay.m() - 5) + 3 * 5 + 3)),
                _ => None,
            };
            let level = move |i| match (edge, short && i == 0) {
                (_, true) => Some(cheat::Nonce::Short),
                (edge, _) => edge.then_some(cheat::Nonce::Eighth),
            };
            layers::change_word(layer);
            cheat::change_word(word);
            let levels = || cheat::with_nonces(|_| 63, level, prove).0;
            let pf =
                layers::with_nonces(|_| 63, move |_| (edge || short).then_some(layers::Nonce::Bit), levels).0;
            layers::change_word(None);
            cheat::change_word(None);
            pf
        };
        let pf = self.threads.call(|| "a panic", |pool| pool.install(make)).unwrap();
        aggregate_bytes(form.class(), q, read::indices(c) as usize, &pf)
    }
}
