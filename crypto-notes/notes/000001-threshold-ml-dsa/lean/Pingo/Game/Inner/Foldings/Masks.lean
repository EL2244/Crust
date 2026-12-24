import Pingo.Game.Inner.Foldings.Frame
import Pingo.Game.Inner.Ledger.Merge
import Pingo.Folding.Proof.Hiding
import Pingo.Relation.Main

/-! # Pingo: a mask of an honest prover moves with one hidden cell, and the last value moves with `x⋆` -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)}

/-- A mask, as a function of the move of its hidden cells. -/
def maskAt (C : Finset (Party Γ)) (s : St Γ) (L : Layout Γ) (ct : Dig) (k : Serial) (j : Place Γ) (m : Option (Fin 9 × Bool))
    (g : Col Γ) : F :=
  foldMask (merge C L s.tapes (moved s.hid fun _ => g)) L ct k j m
theorem foldMask_frame (s : St Γ) (φ v w L ct k j m) :
    foldMask ((s.refold φ v w).at C L) L ct k j m = maskAt C s L ct k j m (φ (ct, k, L.S j, m)) := rfl
theorem value_move {n f : ℕ} {R : Type} [AddCommMonoid R] {j : Fin n} {U : Sets n f} (h : j ∉ U.1) {x x' : Sets n f → R} {a : R}
    (e : ∀ V, V ≠ U → x' V = x V) (e' : x' U = x U + a) : value (without j x') = value (without j x) + a := by
  rw [value_without_split h, value_without_split h x, e', add_assoc]
  congr 3; funext V; split_ifs with q; exacts [rfl, e V q]
theorem maskAt_add (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) {L : Layout Γ} {j : Place Γ} (hj : L.S j ∉ C) :
    ∃ g₀ : Col Γ, ∀ s ct k m g a, maskAt C s L ct k j m (g + a • g₀) = maskAt C s L ct k j m g + a := by
  obtain ⟨U, -, hU, n⟩ := exists_kept r few hj
  refine ⟨Pi.single (.inl U) 1, fun s ct k m g a => ?_⟩
  refine value_move n (fun V e => ?_) ?_
  · rw [cellsAt_merge, cellsAt_merge]
    refine if_congr Iff.rfl (congrArg (s.hid (.elem (.fold ct k (L.S j) m)) (.inl V) + ·) ?_) rfl
    beta_reduce
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Sum.inl_injective.ne e), smul_zero, add_zero]
  · rw [cellsAt_merge_hidden hU, cellsAt_merge_hidden hU]
    refine (congrArg (s.hid (.elem (.fold ct k (L.S j) m)) (.inl U) + ·) ?_).trans (add_assoc ..).symm
    beta_reduce
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- Under all coins other than 0 and 1, the vector folds to a value that is not zero. -/
def Alive (n : ℕ) (D : ℕ → F) : Prop := ∀ s : Fin n → F, (∀ l, s l ≠ 0 ∧ s l ≠ 1) → Folding.folded n s D ≠ 0
theorem Alive.halve {n D} (h : Alive (n + 1) D) {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) : Alive n (Folding.halve (2 ^ n) x D) := fun s hs => by
  have := h (Fin.cons x s) fun l => Fin.cases ⟨h0, h1⟩ hs l
  rwa [Folding.folded_succ, Fin.cons_zero, Fin.tail_cons] at this
theorem Alive.ne {D} (h : Alive 0 D) : D 0 ≠ 0 := by simpa only [Folding.folded_zero] using h Fin.elim0 (·.elim0)
theorem alive_single : Alive 9 (Pi.single 436 1) := fun s hs => by
  rw [Folding.folded, sum_eq_single_of_mem 436 (by simp) fun i _ e => by rw [Pi.single_eq_of_ne e, mul_zero], Pi.single_eq_same, mul_one]
  exact Folding.factor_ne 9 s hs _
theorem halve_add (n : ℕ) (x z : F) (X D : ℕ → F) :
    Folding.halve n x (X + z • D) = Folding.halve n x X + z • Folding.halve n x D := by
  funext i; simp only [Folding.halve, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem claim_X (y : Relation.Public) (v : Shared F) (z : F) (w) :
    (claim (Γ := Γ) y v z w).X = (claim (Γ := Γ) y v 0 w).X + z • Pi.single 436 1 := by
  funext i
  simp only [claim, seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [(Relation.lastPlace F y v 0 z).1]
  split_ifs with h
  · by_cases e : i = 436
    · subst e; rw [Pi.single_eq_same, mul_one]; exact congrArg (X y v 0 436 + ·) (Pi.single_eq_same (M := fun _ => F) (436 : Fin 512) z)
    · have e' : (⟨i, h⟩ : Fin 512) ≠ 436 := fun q => e (congrArg Fin.val q)
      rw [Pi.single_eq_of_ne e, Pi.add_apply, Pi.single_eq_of_ne e', mul_zero]
  · rw [Pi.single_eq_of_ne (by omega), mul_zero, add_zero]

theorem moved_moved (H : Hid Γ) (φ ψ : Moves Γ) : moved (moved H φ) ψ = moved H (φ + ψ) := by
  funext c
  rcases c with _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> try rfl
  funext u; exact add_assoc ..
theorem moved_zero (H : Hid Γ) : moved H 0 = H := by
  funext c
  rcases c with _ | _ | (_ | _ | _ | _ | _) | _ | _ <;> try rfl
  funext u; exact add_zero _
/-- The move is a bijection. -/
def movedEquiv (φ : Moves Γ) : Hid Γ ≃ Hid Γ :=
  ⟨(moved · φ), (moved · (-φ)), fun H => by simp only [moved_moved, add_neg_cancel, moved_zero],
    fun H => by simp only [moved_moved, neg_add_cancel, moved_zero]⟩
end Pingo.Game.FoldHop
