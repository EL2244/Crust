import Frm.DlVs
import Frm.GatVec
namespace Frm.Dl
open Lean.Grind Frm.Sum

variable {Pt F : Type} [Field F]
/-- **The premise on points is met** in each field, by distinct nonzero points and any list of at most f corrupt parties. -/
theorem few_field {f : Nat} {pt : Pt → F} (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {bad : List Pt} (h : bad.length ≤ f)
    {cor : Pt → Bool} (hc : ∀ j, cor j = true → j ∈ bad) : Few f pt (fun i => (pt i)⁻¹) bad cor :=
  ⟨fun i => by have := Field.mul_inv_cancel (nz i); grind,
   fun i j e => ⟨(pt i - pt j)⁻¹, by
     have := Field.mul_inv_cancel (a := pt i - pt j) fun z => e (inj i j (by grind)); grind⟩, h, hc⟩
/-- **A conditional request on vectors that the layer admits**: three parties, one record of masks, and a claim that can be false. -/
theorem vec_admits {l : Nat} (c : Fin l) (y : Fin l → F) :
    let x : GReq (Fin 3) Unit (Fin l → F) (Fin l → F) := ⟨⟨(), [0, 1, 2], [0, 1], fun v => v 0⟩, [(fun v => v 1, y)], true⟩
    VecSets 1 2 1 (fun _ => 1) (fun _ => [0, 1, 2]) x ∧ x.Ok ⟨(· = 2), fun _ => False, Lin F, fun _ => 0⟩ ∧
      (∃ v, Holds x.chk v) ∧ ∃ v, ¬ Holds x.chk v :=
  ⟨⟨⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp, by simp, rfl⟩⟩,
   ⟨⟨fun _ _ _ => rfl, fun _ _ e => e 0 (by simp)⟩, fun z m => by
     obtain rfl := List.mem_singleton.1 m; exact ⟨fun _ _ _ => rfl, fun _ _ e => e 1 (by simp)⟩⟩,
   ⟨fun _ => y, fun z m => by obtain rfl := List.mem_singleton.1 m; rfl⟩,
   fun _ t => y t + 1, fun h => by
     have := congrFun (h _ (List.mem_singleton.2 rfl)) c
     have := Field.zero_ne_one (α := F)
     grind⟩
end Frm.Dl
