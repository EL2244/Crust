import Refine.Nilas.Proof.Seeded.Offer
/-! # Control: the share follows from the stream's value at the input of the Offer -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code

theorem streamGivesShare (H : Claim) : StreamGivesShare := by
  intro Y C g a d seed lasting p id x i ok hS hl
  dsimp only
  rw [put_rest64]
  set D := d (false, List.ofFn seed ++ List.ofFn lasting ++
    List.ofFn (ans (C.O g a) Y.set Y.row.b (.list (listOf (bytes x.val)).1)) ++ Nilas.le 1 i.val)
  let ps : List Party := List.replicate (p + 1) ⟨0, 0, some id⟩
  have hid : ∃ u ∈ ps[p]?, u.id = some id := ⟨⟨0, 0, some id⟩, by simp [ps], rfl⟩
  obtain ⟨r, v, e1, e2, -, ⟨y, hy, hh⟩, hrel⟩ := offer_step_streams C g a ps H ok hS hl hid d seed lasting D rfl
  let π : Equiv.Perm Fresh := Equiv.swap (invFun Y.shareFrom (Y.shareFrom D)) D
  have hπ : π (invFun Y.shareFrom (Y.shareFrom D)) = D := Equiv.swap_apply_left _ _
  obtain ⟨-, -, -, -, -, hst, -⟩ := hrel π hπ
  rw [hy] at hst
  obtain ⟨-, ho⟩ := hst
  obtain e4 := (offer_fields e2).2.2.1
  refine ⟨_, r, y, e1, hy, ?_, ?_, ?_⟩
  · rw [ho.2.2.2.1]; exact congrArg Prod.fst e4
  · rw [ho.2.2.2.2.2.1]; exact (offer_fields e2).2.2.2.1
  · rw [hh]; exact patch_hedgeOf D
end Refine.Nilas.Seeded
