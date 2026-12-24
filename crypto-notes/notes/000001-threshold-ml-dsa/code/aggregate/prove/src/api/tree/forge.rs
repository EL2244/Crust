//! The false aggregator of the tree.
use super::super::forge::*;
use super::*;
use crate::forms::tree::circuit;
use crate::outer::field::E;
use crate::outer::fold::Begun;
use crate::outer::keccak::HW;
use crate::outer::system::Claim;
use crate::outer::system::SystemProve;
use crate::outer::terms::extracted;
use crate::outer::transcript::cheat::Rule;
use crate::outer::transcript::cheat::without;

impl Aggregator {
    fn forged(&self, lower: &MiddleProver, kids: &[&Proof], param_set: ParamSet, lie: Lie) -> Vec<u8> {
        let (c, depth) = (&self.header, depth_of(kids));
        let top = self.tops.iter().find(|t| t.form.k == kids.len()).unwrap();
        let ((form, kind, key), small) =
            (top.at(param_set).unwrap(), top.at(ParamSet::Small).unwrap().0.byte());
        let fold = |x: &[Claim<E>], mut b: Begun| {
            if let Lie::Accumulator = lie {
                return any_claims(&lower.sys.st, x, b);
            }
            lower.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
            b.tr.out
        };
        let run = |x: &mut _| circuit(&lower.sys.st, lower.m(), x, form.class, key, depth, kids, fold);
        // SAFETY: as in TreeProver::prove. Each middle system here has the class, stack and shape of the pinned one,
        // and top is chosen by the count of children.
        let t = unsafe { trace(&top.sys, &kind.fmt, run, |_| ()) };
        let end = kind.fmt.payload_at() + form.class.bound();
        let claim = |stmt: &mut [u64]| stmt[end - HW..end].copy_from_slice(&self.middle.sys.key);
        let pf = outer(&top.sys, kind, small, &t, read::id_words(c), lie, claim);
        aggregate_bytes(top, param_set, depth, read::indices(c) as usize, &pf).unwrap()
    }
    /// Aggregate under a lie, over one, two or four middle proofs.
    pub fn forge(&self, middles: &[&MiddleProof], param_set: ParamSet, lie: Lie) -> Vec<u8> {
        let kids: Vec<&Proof> = middles.iter().map(|l| &l.proof).collect();
        let make = || Ok(self.forged(&self.middle, &kids, param_set, lie));
        self.threads.call(|| (), |pool| pool.install(make)).unwrap()
    }
    /// An aggregate over a join of two inner proofs that overlap. The wraps and the join come from a middle system
    /// whose join takes them, and the transcript names the key of the pinned one.
    pub fn forge_overlap(&self, inner: [&InnerProof; 2], param_set: ParamSet) -> Vec<u8> {
        let (a, salt) = (&self.middle, salt_of(&read::sigma(&self.header)));
        let lower = || {
            let loose = MiddleProver::build(self.class, a.sys.st, a.m().params.clone(), &extracted).unwrap();
            let [x, y] = inner.map(|x| loose.wrap(&salt, x.witness(), 0).unwrap());
            let joined = loose.join([&x, &y], false, 0).unwrap();
            (loose, joined)
        };
        let make = || {
            let (loose, joined) = without(Rule::Disjoint, lower);
            Ok(self.forged(&loose, &[&joined], param_set, Lie::None))
        };
        self.threads.call(|| (), |pool| pool.install(make)).unwrap()
    }
}
