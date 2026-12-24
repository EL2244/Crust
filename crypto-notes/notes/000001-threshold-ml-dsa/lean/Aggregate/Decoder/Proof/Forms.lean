import Aggregate.Decoder.Statement.Forms
import Aggregate.More.Proof.Outer
open Aggregate.Iop.Decoder Aggregate.Iop.Mod.Scheme

/-! # The price in the outer proofs: proof -/


namespace Aggregate.Decode
open Aggregate.Iop

instance (mu l c gates) : Decidable (Priced mu l c gates) := by unfold Priced; infer_instance

theorem at_koetter {mu : ℕ} {l : Lv} (b)
    (h : ∃ c ∈ choices.find? (·.1 = l.A), Priced mu l (c.2.1, c.2.2.1, c.2.2.2.1) 95) :
    ∃ c, Priced mu l c 95 ∧ ∀ ok f, extGS Fields.cm mu l (Outer.koetter b mu l) ok f = listDecode mu l c 95 ok f := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨_, h, fun _ _ => by rw [listDecode, if_pos h, Outer.koetter, Option.mem_def.1 hc]; rfl⟩

theorem atForms : AtForms := by
  refine ⟨fun b kd hk l hl => (at_koetter b ?_).imp fun c h => ⟨h.1, fun _ F ls m f => ?_⟩,
    fun b kd hk l hl => (at_koetter b ?_).imp fun c h => ⟨h.1, fun _ F X ls m f => ?_⟩, fun b kd hk l hl => More.priced hk hl⟩
  · obtain ⟨c, hc, rfl⟩ := kind_class hk
    clear hk
    revert l
    revert c
    decide +kernel
  · simp only [closedForm, Option.mem_def.1 hk, Option.bind_some, Option.mem_def.1 hl, Option.map_some, h.2]
  · revert l
    revert kd
    revert b
    decide +kernel
  · simp only [KeyLists.pinned, Option.mem_def.1 hk, Option.bind_some, Option.mem_def.1 hl, Option.map_some, h.2]

end Aggregate.Decode
