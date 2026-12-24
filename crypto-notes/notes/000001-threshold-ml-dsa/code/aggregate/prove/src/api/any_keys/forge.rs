//! The false prover and the false aggregator for unregistered keys.
use super::super::forge::*;
use super::*;
use crate::boolean::wide::ADDR;
use crate::forms::any_keys::SHOWN;
use crate::forms::any_keys::circuit;
use crate::outer::field::ED;
use crate::outer::fold::Begun;
use crate::outer::system::Claim;
use crate::outer::system::Proof;
use crate::outer::system::SystemProve;

/// The records of entries in their order, each with the place of its entry.
fn ordered(entries: &[(&Key, &Message)]) -> (Vec<Words>, Vec<usize>) {
    let mut by: Vec<_> = read::rows(entries).into_iter().zip(0..).collect();
    by.sort_by(|a, b| read::order(&a.0, &b.0));
    by.into_iter().unzip()
}
/// The value of the table of these records, in 2^ln slots, at the point that u gives.
pub fn value_at(rows: &[Words], ln: usize, u: [u64; ED]) -> [u64; ED] {
    let p: Vec<_> =
        core::iter::successors(Some(E(u)), |x| Some(x.sq())).take(ADDR + ln).map(|x| x.0).collect();
    read::key_table_value(rows, &p[ADDR..], &p[..ADDR]).unwrap()
}

impl Prover {
    /// An inner proof of what was signed, under the salt and the digest of the named entries, which it lists.
    pub fn forge(&self, signed: &[Signed], named: &[(&Key, &Message)]) -> InnerProof {
        let (base, (listed, places)) = (&self.base, ordered(named));
        let salt = salt_of(&read::inner_salt(places.iter().map(|&i| named[i].0)));
        let digest = read::message_digest(&salt, &listed).unwrap();
        let keys = Key::many(&signed.iter().map(|x| x.pk).collect::<Vec<_>>()).unwrap();
        let (rows, by) = ordered(&keys.iter().zip(signed.iter().map(|x| x.message)).collect::<Vec<_>>());
        let mu = |r: &Words| core::array::from_fn(|i| (r[r.len() - 8 + i / 8] >> (8 * (i % 8))) as u8);
        let mus: Vec<[u8; 64]> = rows.iter().map(mu).collect();
        let entry = |(&i, mu): (&usize, _)| Entry { pk: signed[i].pk, mu, sig: signed[i].sig };
        let entries: Vec<_> = by.iter().zip(&mus).map(entry).collect();
        let make = || {
            let proof = prove_any_keys(base, &salt, &self.table, &entries, &digest, [0; 4]).unwrap();
            let (com, limbs) = (self.table.com_words(), |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>());
            let table =
                |slot: &[E], at: &[E]| E(read::key_table_value(&rows, &limbs(slot), &limbs(at)).unwrap());
            let value = verify_native(base, &salt, &digest, &com, rows.len(), &proof, table).unwrap();
            Ok(any_keys::Inner { com, count: (SPARE + rows.len()) as u64, salt, digest, value, proof })
        };
        let witness = self.threads.call(|| (), |pool| pool.install(make)).unwrap();
        let entries = places.iter().map(|&i| (named[i].0.clone(), named[i].1.clone())).collect();
        InnerProof { ln: base.p.log_keys, entries, rows: listed, witness }
    }
}

impl Aggregator {
    /// Aggregate under a lie, over one or four inner proofs.
    pub fn forge(&self, proofs: &[&InnerProof], param_set: ParamSet, lie: Lie) -> Vec<u8> {
        let last = proofs[proofs.len() - 1];
        let q = &self.set.iter().find(|x| (x.q.form.ln, x.q.form.k) == (last.ln, proofs.len())).unwrap().q;
        let ((form, kind, key), small) = (q.at(param_set).unwrap(), q.at(ParamSet::Small).unwrap().0.byte());
        let salts: Vec<_> = proofs.iter().map(|l| read::inner_salt(l.entries.iter().map(|e| &e.0))).collect();
        let (id, sigma) = read::named(&salts);
        let mut w = any_keys::Witness {
            salt: salt_of(&sigma),
            proofs: proofs.iter().map(|l| l.witness.clone()).collect(),
        };
        w.proofs[0].value.0[0] ^= u64::from(matches!(lie, Lie::Value));
        let make = || {
            let fold = |x: &[Claim<E>], mut b: Begun| {
                if let Lie::Accumulator | Lie::Value = lie {
                    return any_claims(&q.sys.st, x, b);
                }
                q.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
                b.tr.out
            };
            let value = |e: usize| kind.fmt.payload_at() + (e + 1) * SHOWN - ED;
            let change = |stmt: &mut [u64]| match lie {
                Lie::Value => stmt[value(0)] ^= 1,
                Lie::StatedValue => {
                    let (point, rest) = stmt.split_at_mut(value(form.k - 1));
                    rest[..ED].copy_from_slice(&value_at(&last.rows, last.ln, *point.last_chunk().unwrap()))
                }
                _ => (),
            };
            let run = |x: &mut _| circuit(x, form.k, &q.base, key, &w, fold);
            // SAFETY: as in AnyKeysProver::prove.
            let t = unsafe { trace(&q.sys, &kind.fmt, run, change) };
            Ok(outer(&q.sys, kind, small, &t, &id, lie, |_| ()))
        };
        let pf: Proof = self.threads.call(|| (), |pool| pool.install(make)).unwrap();
        let ((list, bits), mut b) = (union(proofs), vec![form.byte()]);
        bits.iter().for_each(|x| put_bitmap(&mut b, list.len(), x));
        put_words(&mut b, &q.acc_of(&pf));
        put_words(&mut b, &pf.words);
        b
    }
}
