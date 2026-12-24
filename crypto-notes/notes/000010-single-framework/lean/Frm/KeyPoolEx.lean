import Frm.KeyPoolShare
namespace Frm.Key
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Sig
variable {K Y : Type} [Field K] [Mod K Y] {u : List K}

/-- Three parties, party 0 is corrupt, and sets of two distinct parties may sign. -/
def polEx : Pol (Fin 3) := ⟨fun i => i = 0, fun W => ∃ a b, a ≠ b ∧ W = [a, b]⟩
noncomputable def sigEx (u : List K) (g : Y) : Sigma K K Y Nat (Y × Y × Nat) K := schnorr (unif u) u id g fun y r m => (y, r, m)
theorem polEx_honest (W) (h : polEx.ok W) : ∃ i ∈ W, polEx.cor i = false := by
  obtain ⟨a, b, n, rfl⟩ := h
  by_cases e : a = 0
  · exact ⟨b, by simp, decide_eq_false fun x => n (e.trans x.symm)⟩
  · exact ⟨a, by simp, decide_eq_false e⟩
/-- **The statements on pools at one instance**: Schnorr in any module over a finite field with any generator, two keys, the set
{0, 1} with the corrupt party 0.
The opened values follow from the signature, a session signs, and each of the two broken pools is forged. -/
theorem pool_example (hn : u.Nodup) (hu : ∀ x, x ∈ u) (g : Y) :
    let S := sigEx u g
    let src := poolSrc (S.alg (Pt := Fin 3)) 0 [false, true] (unif u) mkSlot 2
    OutSim (pool (late (Pt := Fin 3) S) false) (many S.alg 0 [false, true]) (fun _ => (unif u).map fun x _ => x) (fun W _ => mkSlot W)
      some 2 u (poolSim (simLate (K := K))) 0 ∧
    ((approveAll (true, 7) ((inR (session 1 [0, 1] 0 0 (true, 7) 2)).bind (thenKey 1 fun p vs => S.vf (p true) 7 (sigOf (K := K) vs)))
      [0, 1]).out (ideal (pool (late S) false) polEx (fun _ => 0) u src).sys).Pr id = 1 ∧
    forge polEx true (fun p m o => S.vf (p m.1) m.2 o) (anyKey [false, true] (ideal (pool (late S) false) polEx (fun _ => 0) u src))
      (otherKey (sigOf (K := K)) false true 7 1 [0, 1] 0 0 2) = 1 ∧
    1 - 2 * (u.length : Rat)⁻¹ ≤ forge polEx true (fun p m o => S.vf (p m.1) m.2 o)
      (ideal (perKey (late S) false) polEx (fun _ => 0) u src) (shareAttack S 1 [0, 1] false true Fin.val) := by
  have ne : u ≠ [] := List.ne_nil_of_mem (hu 0)
  have al : ∀ j : Bool, j ∈ [false, true] := by decide
  have ok : polEx.ok [0, 1] := ⟨0, 1, by decide, rfl⟩
  refine ⟨pool_outSim (late_sim _ u) 0 al false, pool_signs (sigEx u g) (mass_unif ne) ne ne false true 7 ok rfl (by simp) (by decide),
    key_needed_schnorr polEx_honest al false (by decide) 7 ok rfl (by simp) (sigEx u g) (mass_unif ne) ne ne (by decide),
    slot_once (sigEx u g) polEx_honest (by decide) (fun _ _ => Fin.ext) (fun _ _ _ _ _ _ h => by cases h; rfl) ok rfl (by simp) (by decide)
      (mass_unif ne) ne ne fun c => le_of_eq' ?_⟩
  unfold Pr
  rw [E_unif, lsum_congr (g := fun d => if c = d then 1 else 0) fun d _ => ?_, lsum_ite_eq hn (hu c) fun _ => 1, Rat.mul_one]
  by_cases e : c = d
  · subst e; simp [sigEx, schnorr]
  · rw [if_neg e]; exact congrArg ind (decide_eq_false fun v => e v.symm)
end Frm.Key
