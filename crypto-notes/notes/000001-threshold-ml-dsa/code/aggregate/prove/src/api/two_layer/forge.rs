//! The false aggregator of the two-layer form.
use super::super::forge::*;
use super::*;
use crate::forms::two_layer::accumulator;
use crate::forms::two_layer::circuit;
use crate::forms::two_layer::message_table;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::fold::Begun;
use crate::outer::keccak::HW;
use crate::outer::system::Claim;
use crate::outer::system::SystemProve;

impl Aggregator {
    /// Aggregate under a lie. The entries follow the statement.
    pub fn forge(&self, proofs: &[(&InnerProof, u8)], param_set: ParamSet, lie: Lie) -> Vec<u8> {
        let (c, last) = (&self.header, proofs.len() - 1);
        let q = self.systems.iter().find(|q| q.form.k >= proofs.len()).unwrap();
        let ((form, kind, key), small) = (q.at(param_set).unwrap(), q.at(ParamSet::Small).unwrap().0.byte());
        let inner = proofs.iter().map(|x| x.0.witness().clone()).collect();
        let w = Witness::filled(form.k, &salt_of(&read::sigma(c)), inner);
        let slots: Vec<_> = proofs.iter().map(|x| slots_of(x.0.listed())).collect();
        let tables: Vec<_> = (0..form.k).map(|i| &slots[i.min(last)][..]).collect();
        let (height, shown) = (form.class.height(), kind.fmt.payload / form.k);
        let part = |e: usize| kind.fmt.payload_at() + e * shown;
        let make = || {
            let fold = |x: &[Claim<E>], mut b: Begun| {
                if let Lie::Accumulator = lie {
                    return any_claims(&q.sys.st, x, b);
                }
                let table = message_table(&q.base.sys, &tables);
                q.sys.fold_plan().prove_with(x, b.fixed, Some(&table), &mut b.tr);
                b.tr.out
            };
            let change = |stmt: &mut [u64]| match lie {
                Lie::Bitmap(bits) => stmt[part(0) + height] ^= bits,
                Lie::Digest(m) => {
                    stmt[part(1) - HW..part(1)].copy_from_slice(&read::message_digest(c, m).unwrap())
                }
                _ => (),
            };
            let run = |x: &mut _| circuit(x, form.class, form.k, &q.base, key, &w, fold);
            // SAFETY: as in TwoLayerProver::prove.
            let t = unsafe { trace(&q.sys, &kind.fmt, run, change) };
            Ok(outer(&q.sys, kind, small, &t, read::id_words(c), lie, |_| ()))
        };
        let pf: Proof = self.threads.call(|| (), |pool| pool.install(make)).unwrap();
        let stated = |(e, x): (usize, &InnerWitness)| InnerWitness {
            shard: x.shard,
            bits: pf.stmt[part(e) + height..part(e + 1) - HW].to_vec(),
            ..InnerWitness::default()
        };
        let stated: Vec<_> = w.proofs.iter().enumerate().map(stated).collect();
        let entries: Vec<_> = stated.iter().enumerate().map(|(i, x)| (x, proofs[i.min(last)].1)).collect();
        aggregate_bytes(q, param_set, c, &entries, &pf).unwrap()
    }
    /// The slot and the row at which the accumulator of an aggregate reads the message tables.
    pub fn message_point(&self, aggregate: &[u8]) -> [Vec<[u64; ED]>; 2] {
        let names = |q: &&TwoLayerProver| {
            [ParamSet::Small, ParamSet::Fast].iter().any(|&s| q.at(s).unwrap().0.byte() == aggregate[0])
        };
        let (c, q) = (&self.header, self.systems.iter().find(names).unwrap());
        let (st, ln) = (q.sys.st, q.form.class.ln);
        let entry = 1 + read::indices(c).min(read::keys_a_shard(c)).div_ceil(8) as usize;
        let mut sent = words(&aggregate[1 + q.form.k * entry..]).into_iter();
        let at = |k| match accumulator(ln).at(&st, k) {
            Some(x) => E::from_k(x).0,
            None => core::array::from_fn(|_| sent.next().unwrap()),
        };
        let mut p: Vec<_> = (0..st.vars()).rev().map(at).collect();
        p.reverse();
        let (slot, rows, matrix) =
            (&p[crate::forms::messages::PROOF_BITS..][..ln], &p[st.mu..], &p[st.mu + st.m..][..2]);
        [slot.to_vec(), [&rows[..4], matrix, &rows[4..18]].concat()]
    }
}
