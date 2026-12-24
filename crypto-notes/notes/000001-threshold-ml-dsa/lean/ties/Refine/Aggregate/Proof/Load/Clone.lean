import Refine.Aggregate.Proof.Regroup.Base
open aggregate_verify.table
namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load.Lanes

theorem term_clone (x : terms.Term 4#usize) : terms.Term.Insts.CoreCloneClone.clone x = ok x := by
  simp [terms.Term.Insts.CoreCloneClone.clone, terms.Run.Insts.CoreCloneClone.clone, field.E.Insts.CoreCloneClone.clone, lift]

@[step] theorem terms_clone_spec (t : terms.Terms 4#usize) : terms.Terms.Insts.CoreCloneClone.clone t ⦃ r => r = t ⦄ := by
  unfold terms.Terms.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok]
  step with vec_clone_spec terms.TypeDims.Insts.CoreCloneClone t.types (fun _ => rfl) as ⟨a, ha⟩
  step with vec_clone_spec (terms.Template.Insts.CoreCloneClone _) t.templates template_clone as ⟨b, hb⟩
  step with vec_clone_spec (terms.Term.Insts.CoreCloneClone _) t.terms term_clone as ⟨c, hc⟩
  simp [ha, hb, hc]

end Refine.Aggregate.Load
