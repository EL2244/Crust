import Refine.Freshet.Proof.Carry.Hidden.Fill
/-! # Uniform seeds and salts -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

section General
omit [Lock]
variable {α β ι : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem mean_swap {e : α × β → α × β} (he : Involutive e) (F : α → ℝ≥0∞) :
    mean (unif α) (fun a => mean (unif β) fun b => F (e (a, b)).1) = mean (unif α) F := by
  rw [← mean_unif_prod fun x => F (e x).1]
  refine (mean_unif_equiv (he.toPerm _) fun y => F y.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]
variable [Fintype ι] [DecidableEq ι]
theorem mean_update (i : ι) (F : (ι → α) → ℝ≥0∞) : mean (unif (ι → α)) (fun f => mean (unif α) fun v => F (update f i v)) = mean (unif (ι → α)) F :=
  mean_swap (e := fun x => (update x.1 i x.2, x.1 i)) (fun x => by simp) F
theorem mean_at (i : ι) (F : α → ℝ≥0∞) : mean (unif (ι → α)) (fun f => F (f i)) = mean (unif α) F := by
  rw [← mean_update i]; simp only [update_self, mean_const]
/-- A uniform string of n bytes stands behind a given head. -/
theorem bytes_mass {n : ℕ} (x p : Bytes) : mean (unif (Fin n → Fin 256)) (fun v => ind (x = p ++ .ofFn v)) ≤ 1 / 2 ^ (8 * n) := by
  refine (mean_unif_set {v : Fin n → Fin 256 | x = p ++ .ofFn v} 1 (Set.encard_le_one_iff.2 fun u v hu hv =>
    List.ofFn_injective (List.append_cancel_left (hu.symm.trans hv)))).trans_eq ?_
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_one]
theorem clash_mass {n : ℕ} : mean (unif (ι → Fin n → Fin 256)) (fun f => ind (¬ Injective f)) ≤ (Fintype.card ι : ℝ≥0∞) ^ 2 * (1 / 2 ^ (8 * n)) := by
  refine (mean_ind_mono _ (E' := fun f => ∃ e ∈ (Finset.univ : Finset (ι × ι)), e.1 ≠ e.2 ∧ f e.1 = f e.2) fun f _ h => ?_).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (1 / 2 ^ (8 * n)) fun e _ => ?_).trans_eq (by simp [sq])))
  · obtain ⟨b, b', e, ne⟩ := not_injective_iff.1 h
    exact ⟨(b, b'), Finset.mem_univ _, ne, e⟩
  · by_cases ne : e.1 = e.2
    · exact mean_le _ fun _ _ => (ind_neg fun c => c.1 ne).trans_le zero_le
    rw [← mean_update e.1]
    refine mean_le _ fun f _ => le_trans (mean_ind_mono _ fun v _ c => ?_) (bytes_mass (.ofFn (f e.2)) [])
    rw [update_self, update_of_ne (Ne.symm ne)] at c
    rw [c.2]; rfl
end General

/-- The chances of one salt and of one seed. -/
abbrev ε : ℝ≥0∞ := 1 / 2 ^ 256
abbrev ε' : ℝ≥0∞ := 1 / 2 ^ 512
variable {κ : Fin Y.U} {l : Party Y}
theorem mean_put (F : Store Y → ℝ≥0∞) : mean (unif (Store Y)) (fun S => mean (unif (Secret Y)) fun h => F (put κ l h S)) = mean (unif (Store Y)) F :=
  mean_swap (e := fun x => (put κ l x.2 x.1, x.1 κ l)) (fun x => by simp [put]) F
theorem mean_secret (F : Secret Y → ℝ≥0∞) : mean (unif (Store Y)) (fun S => F (S κ l)) = mean (unif (Secret Y)) F := by
  rw [← mean_put (κ := κ) (l := l)]; simp only [put, update_self, mean_const]
/-- The salts of V at the marked places, and the values of S elsewhere. -/
def patch (P : Salts Y) (V S : Store Y) : Store Y := fun κ i => ((S κ i).1, fun m b => if P κ i m b then (V κ i).2 m b else (S κ i).2 m b)
theorem mean_patch (P : Salts Y) (F : Store Y → ℝ≥0∞) :
    mean (unif (Store Y)) (fun V => mean (unif (Store Y)) fun S => F (patch P V S)) = mean (unif (Store Y)) F := by
  rw [mean_comm]
  refine mean_swap (e := fun x => (patch P x.2 x.1, patch P x.1 x.2)) (fun x => Prod.ext ?_ ?_) F <;>
    exact funext₂ fun κ i => Prod.ext rfl (funext₂ fun m b => by simp only [patch]; split <;> rfl)
theorem mean_fresh (F : Fresh Y → ℝ≥0∞) : mean (Fresh.law Y) F = mean (Fresh.law Y) fun R => mean (unif (Secret Y)) fun h => F (R.with h) := by
  simp only [Fresh.law, mean_bind', mean_pure', Fresh.with, mean_unif_prod, mean_const]
  iterate 3 (rw [mean_comm]; refine congrArg _ (funext fun _ => ?_))
  refine Eq.trans (congrArg _ (funext fun _ => (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..)))) ?_
  rw [mean_comm]
  exact congrArg _ (funext fun _ => mean_comm ..)
theorem seed_mass (x : Bytes) : mean (unif (Secret Y)) (fun h => ind (x = .ofFn h.1)) ≤ ε' := by
  rw [mean_unif_prod]; simp only [mean_const]; exact bytes_mass x []
theorem salt_mass (x p : Bytes) (m : Party Y) : mean (unif (Secret Y)) (fun h => ind (∃ b, x = p ++ .ofFn (h.2 m b))) ≤ Y.lots * ε := by
  rw [mean_unif_prod]; simp only [mean_const]
  rw [mean_at m fun γ : Lot Y → Fin 32 → Fin 256 => ind (∃ b, x = p ++ .ofFn (γ b))]
  refine (mean_ind_mono _ (E' := fun γ => ∃ b ∈ Finset.univ, x = p ++ .ofFn (γ b)) fun γ _ ⟨b, h⟩ => ⟨b, Finset.mem_univ _, h⟩).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ ε fun b _ => ?_).trans_eq (by simp)))
  rw [mean_at b fun v : Fin 32 → Fin 256 => ind (x = p ++ .ofFn v)]
  exact bytes_mass x p
theorem spread_mass : mean (unif (Secret Y)) (fun h => ind (∃ m, ¬ Injective (h.2 m))) ≤ Y.s.n * (Y.lots ^ 2 * ε) := by
  rw [mean_unif_prod]; simp only [mean_const]
  refine (mean_ind_mono _ (E' := fun γ => ∃ m ∈ Finset.univ, ¬ Injective (γ m)) fun γ _ ⟨b, h⟩ => ⟨b, Finset.mem_univ _, h⟩).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ (Y.lots ^ 2 * ε) fun m _ => ?_).trans_eq (by simp)))
  rw [mean_at m fun γ : Lot Y → Fin 32 → Fin 256 => ind (¬ Injective γ)]
  simpa using clash_mass (ι := Lot Y) (n := 32)

end Refine.Freshet.Whole.Hid
