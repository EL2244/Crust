import Frm.GatMutMask
namespace Frm.Mut
open Skel Comp Lean.Grind Frm.Sum
variable {Pt K L : Type} [Field K] {N n : Nat}

/-- The masks and the product of fieldCover, with the masks fixed to m. They hide no list of errors. -/
def fixedCover (m : Covers K N n) (d : Dist K) : Cover K (Covers K N n) (Nat → K) (.pure m) d :=
  ⟨covAt, dot, fun _ => 0, dot_zero, fun _ _ => False, fun _ _ _ u => u, fun _ _ _ _ => rfl, fun _ _ _ _ f => f.elim, fun _ _ _ _ _ _ => rfl⟩
/-- **Masks in a field have to be hidden.** With fixed masks, the conditional sum of record 0 under the false claim 0 = y reveals
the value: every simulator errs by at least 1 − 1/|u|. -/
theorem fixed_mask_fails (m : Covers K N n) (d : Dist K) (cor : Pt → Bool) (lab : L) {W : List Pt} {i : Pt} (hi : i ∈ W ∧ cor i = false)
    {y : K} (h0 : y ≠ 0) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {δ : Rat} (σ) :
    let B : BoxPar Pt K K := ⟨cor, fun _ => False, Lin K, 0⟩
    Realizes δ ((gater (fixedCover m d) (fun _ => 0) B (· = claimSum lab W y)).on
      ((qbox cor (0, fun _ => 0) fun _ => True).on (covered (fixedCover m d) (secret Pt u)))) σ
      ((gbox B (· = claimSum lab W y)).on (secret Pt u)) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  intro B h
  exact mask_hidden_needed (γ := fun _ => 0) (B := B) (Q' := (· = claimSum lab W y)) (lab := lab) (W := W) (y := y) (fixedCover m d)
    (Q₂ := fun _ => True) (fun _ _ _ _ => trivial) ⟨rfl, rfl⟩ ⟨⟨fun _ _ _ => rfl, fun _ _ e => e 0 (List.mem_singleton.2 rfl)⟩,
      ⟨fun _ _ r => by show (0 : K) = 0 + r * 0; grind, fun _ _ _ => rfl⟩⟩ hi h0 hn hu σ h

end Frm.Mut
