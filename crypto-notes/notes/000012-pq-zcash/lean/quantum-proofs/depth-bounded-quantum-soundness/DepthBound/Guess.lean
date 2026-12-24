import DepthBound.Flow
import DepthBound.Drift
import DepthBound.SaltedGame
/-! (F2): a salt is rarely in the database when it is drawn. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {X Y W M K Rec : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W] (C : Core W X Y) {T n : ℕ} {δ : ℝ}
  {mem : W → M} (Λ : Ledger mem C.stage K Rec n δ) (P Q : ℕ → W × DB X Y → Prop)

/-- Batch s. -/
def Core.bch (s : ℕ) : (W × DB X Y → ℂ) →+ (W × DB X Y → ℂ) := onSnd fun w => bat (C.ask s w) (C.u s w)
/-- The state after stage s + 1, before the projection on P (s + 1). -/
def Core.mid (s : ℕ) : W × DB X Y → ℂ := onFst (C.stage (s + 1)) (cut (Q s) (C.bch s (C.flow P Q s)))
theorem Core.bch_con (s : ℕ) (v) : nm (C.bch s v) ≤ nm v := onSnd_con (fun w => C.con_u s w _) v
omit [Nonempty Y] in
theorem Core.bch_on {s : ℕ} {N : W → Prop} {v : W × DB X Y → ℂ} (o : On (fun b => N b.1) v) :
    On (fun b => N b.1) (C.bch s v) := fun b k => by obtain ⟨Γ, -, k⟩ := onSnd_ne k; exact o (b.1, Γ) k
omit [Nonempty Y] [Fintype X] [Fintype Y] in
theorem stage_on {V : Matrix W W ℂ} {N N' : W → Prop} (k : ∀ w' w, V w' w ≠ 0 → N w → N' w') {v : W × DB X Y → ℂ}
    (o : On (fun b => N b.1) v) : On (fun b => N' b.1) (onFst V v) := fun _ c => by
  obtain ⟨w, a, c⟩ := onFst_ne c; exact k _ _ a (o _ c)

/-- Salt l is drawn at stage s. -/
def Drawn (l : Fin n) (s : ℕ) (w : W) : Prop := ∃ ρ, Λ.salt l (mem w) = some (s, ρ)
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem drawn_keep {l s t w' w} (k : C.stage t w' w ≠ 0) (lt : s < t) : Drawn C Λ l s w' ↔ Drawn C Λ l s w :=
  exists_congr fun ρ => Λ.keep_salt t w' w k l s lt ρ
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem drawn_once {l s s' w} (a : Drawn C Λ l s w) (b : Drawn C Λ l s' w) : s = s' := by
  obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b
  exact congrArg Prod.fst (Option.some.inj (a.symm.trans b))

theorem drawn_sum (l : Fin n) (S : ℕ) :
    ∑ s ∈ range S, nm (cut (fun b => Drawn C Λ l (s + 1) b.1) (C.mid P Q s)) ^ 2 ≤ 1 := by
  let N : ℕ → W → Prop := fun s w => ¬ ∃ s' ≤ s, Drawn C Λ l s' w
  have main : ∀ S, ∑ s ∈ range S, nm (cut (fun b => Drawn C Λ l (s + 1) b.1) (C.mid P Q s)) ^ 2
      + nm (cut (fun b => N S b.1) (C.flow P Q S)) ^ 2 ≤ 1 := fun S => by
    induction S with
    | zero =>
      rw [range_zero, sum_empty, zero_add]
      refine (pow_le_pow_left₀ (nm_nonneg _) ((cut_le _ _).trans (cut_le _ _)) 2).trans ?_
      rw [nm_sq, Fintype.sum_prod_type]
      exact amp_total fun H => C.state_le H 0
    | succ S ih =>
      have a : nm (cut (fun b => N S b.1) (C.mid P Q S)) ≤ nm (cut (fun b => N S b.1) (C.flow P Q S)) := by
        refine (cut_keep _ (onFst_con (C.con _)) (fun v => stage_on (N := fun w => ¬ N S w) (N' := fun w => ¬ N S w)
          fun w' w k c => ?_) _).trans (le_trans ?_ (cut_keep _ (C.bch_con S)
            (fun v => C.bch_on (N := fun w => ¬ N S w)) _))
        · obtain ⟨s, le, c⟩ := not_not.1 c
          exact not_not.2 ⟨s, le, (drawn_keep C Λ k (Nat.lt_succ_of_le le)).2 c⟩
        · refine pow_le_pow_left₀ (nm_nonneg _) ?_ 1 |>.trans' (by rw [pow_one]) |>.trans (by rw [pow_one])
          rw [← pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero, cut_sq, cut_sq]
          refine sum_le_sum fun b _ => ?_
          unfold cut; split_ifs <;> simp
      have b : nm (cut (fun b => Drawn C Λ l (S + 1) b.1) (C.mid P Q S)) ^ 2
          + nm (cut (fun b => N (S + 1) b.1) (C.flow P Q (S + 1))) ^ 2 ≤ nm (cut (fun b => N S b.1) (C.mid P Q S)) ^ 2 := by
        rw [cut_sq, cut_sq, cut_sq, ← sum_add_distrib]
        refine sum_le_sum fun b _ => ?_
        have e : ‖C.flow P Q (S + 1) b‖ ^ 2 ≤ ‖C.mid P Q S b‖ ^ 2 := by
          show ‖cut (P (S + 1)) (C.mid P Q S) b‖ ^ 2 ≤ _
          unfold cut; split_ifs <;> simp
        by_cases c : Drawn C Λ l (S + 1) b.1
        · rw [if_pos c, if_neg fun k => k ⟨_, le_rfl, c⟩,
            if_pos fun ⟨s, le, k⟩ => by have := drawn_once C Λ c k; omega, add_zero]
        · rw [if_neg c, zero_add]
          by_cases k : N (S + 1) b.1
          · rwa [if_pos k, if_pos fun ⟨s, le, j⟩ => k ⟨s, le.trans S.le_succ, j⟩]
          · rw [if_neg k]; positivity
      have := pow_le_pow_left₀ (nm_nonneg _) a 2
      rw [sum_range_succ]; linarith
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (main S)

theorem hit_le (fld : X → K) (δ0 : 0 ≤ δ) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T) (l : Fin n) {s : ℕ} (hs : s < C.S) :
    nm (cut (fun b => ∃ ρ x, Λ.salt l (mem b.1) = some (s + 1, ρ) ∧ b.2 x ≠ none ∧ fld x = ρ) (C.mid P Q s)) ^ 2
      ≤ T * δ * nm (cut (fun b => Drawn C Λ l (s + 1) b.1) (C.mid P Q s)) ^ 2 := by
  rw [cut_sq, cut_sq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun Γ _ => ?_
  set y : W → ℂ := fun w => cut (Q s) (C.bch s (C.flow P Q s)) (w, Γ) with hy
  have e : ∀ w, C.mid P Q s (w, Γ) = (C.stage (s + 1) *ᵥ y) w := fun _ => rfl
  simp only [e]
  by_cases z : y = 0
  · simp [z]
  obtain ⟨w, ne⟩ := Function.ne_iff.1 z
  have c : (univ.filter fun x => Γ x ≠ none).card ≤ T := by
    have ne : C.bch s (C.flow P Q s) (w, Γ) ≠ 0 := fun k => ne (by simp [hy, cut, k])
    obtain ⟨Γ', a, k⟩ := onSnd_ne ne
    rw [← C.fΨ_zero P Q fun _ _ _ => 0] at k
    have := C.fentries P Q _ k
    rw [show C.done (fun _ _ _ => 0) s 0 w = ∅ from filter_false_of_mem fun _ _ => lt_irrefl _, card_empty] at this
    have a := Core.entries_bat a
    have b := C.ask_le s w
    have d := (sum_range_succ (fun s => C.wid s w) s).ge.trans ((sum_le_sum_of_subset (range_mono hs)).trans (q w))
    dsimp only at a this
    omega
  have f : ∀ x, ∑ w, (if Λ.salt l (mem w) = some (s + 1, fld x) then ‖(C.stage (s + 1) *ᵥ y) w‖ ^ 2 else 0)
      ≤ δ * ∑ w, if Drawn C Λ l (s + 1) w then ‖(C.stage (s + 1) *ᵥ y) w‖ ^ 2 else 0 := fun x => by
    have := Λ.fresh (s + 1) l (fld x) y
    rw [sum_filter, sum_filter] at this
    convert this
    rfl
  refine le_trans (sum_le_sum (g := fun w => ∑ x ∈ univ.filter fun x => Γ x ≠ none,
    if Λ.salt l (mem w) = some (s + 1, fld x) then ‖(C.stage (s + 1) *ᵥ y) w‖ ^ 2 else 0) fun w _ => ?_) ?_
  · split_ifs with k
    · obtain ⟨ρ, x, a, b, rfl⟩ := k
      exact le_trans (le_of_eq (if_pos a).symm) (single_le_sum (f := fun x =>
        if Λ.salt l (mem w) = some (s + 1, fld x) then ‖(C.stage (s + 1) *ᵥ y) w‖ ^ 2 else 0)
        (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ _, b⟩))
    · positivity
  · rw [sum_comm, mul_assoc]
    refine (sum_le_card_nsmul _ _ _ fun x _ => f x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

end DepthBound
