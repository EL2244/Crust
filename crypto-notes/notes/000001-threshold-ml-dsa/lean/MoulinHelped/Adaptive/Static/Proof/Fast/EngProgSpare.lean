-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.EngProgSpare`.
import Moulin.Proof.Majority.Redraw.Law
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Programs.Plan
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {α β : Type}

theorem mean_given_equiv [Fintype α] [Nonempty α] {E : α → Prop} (hne : ∃ x, E x) (e : α ≃ α) (he : ∀ x, E (e x) ↔ E x)
    (g : α → ℝ≥0∞) : avg (given (unif α) E) (fun x => g (e x)) = avg (given (unif α) E) g := by
  have h : ∃ x, E x ∧ x ∈ (unif α).support := let ⟨x, hx⟩ := hne; ⟨x, hx, PMF.mem_support_uniformOfFintype x⟩
  refine (mean_given_eq h _).trans (Eq.trans ?_ (mean_given_eq h _).symm)
  refine Eq.trans (tsum_congr fun x => ?_) (e.tsum_eq _)
  simp only [he, PMF.uniformOfFintype_apply]
def OffSpare (a n : ℕ) (x x' : Fresh) : Prop := ∀ b (i : Fin (2 ^ 22)), ¬ (b = true ∧ a ≤ i.val ∧ i.val < a + n) → x b i = x' b i
def atSpare (a : ℕ) {n : ℕ} (δ : Fin n → Fp) : Fresh := fun b i => if b = true ∧ a ≤ i.val then nth δ (i.val - a) else 0
theorem off_atSpare (a : ℕ) {n : ℕ} (δ : Fin n → Fp) (x : Fresh) : OffSpare a n (x + atSpare a δ) x := fun b i h => by
  simp only [Pi.add_apply, atSpare]
  split_ifs with c
  · rw [nth, dif_neg (by have := c.2; simp only [c.1, true_and] at h; omega), add_zero]
  · exact add_zero _
theorem mean_spare {a n : ℕ} (han : a + n ≤ 2 ^ 22) {E : Fresh → Prop} (hne : ∃ x, E x)
    (hE : ∀ x x', OffSpare a n x x' → (E x ↔ E x')) (Φ : Fresh → (Fin n → Fp) → ℝ≥0∞)
    (hΦ : ∀ x x', OffSpare a n x x' → Φ x = Φ x') :
    avg (given (unif Fresh) E) (fun x => Φ x fun i => nth (x true) (a + i)) =
      avg (given (unif Fresh) E) fun x => avg (unif (Fin n → Fp)) (Φ x) := by
  have one (δ : Fin n → Fp) : avg (given (unif Fresh) E) (fun x => Φ x fun i => nth (x true) (a + i)) =
      avg (given (unif Fresh) E) fun x => Φ x ((fun i : Fin n => nth (x true) (a + i)) + δ) := by
    rw [← mean_given_equiv hne (Equiv.addRight (atSpare a δ)) fun x => hE _ _ (off_atSpare a δ x)]
    refine congrArg _ (funext fun x => ?_)
    rw [Equiv.coe_addRight, hΦ _ _ (off_atSpare a δ x)]
    refine congrArg _ (funext fun i => ?_)
    have hi : a + i < 2 ^ 22 := by have := i.2; omega
    simp only [nth, dif_pos hi, Pi.add_apply, atSpare, true_and, if_pos (Nat.le_add_right a i), Nat.add_sub_cancel_left,
      dif_pos i.2]
  rw [← Up.mean_const (unif (Fin n → Fp)) (avg _ fun x => Φ x fun i => nth (x true) (a + i)), Up.mean_congr _ fun δ _ => one δ,
    Up.mean_comm]
  exact congrArg _ (funext fun x => Up.mean_unif_add' _ (Φ x))
theorem merge_off {a n : ℕ} {x x' : Fresh} (h : OffSpare a n x x') (Fr : Bool → ℕ → Prop) (base : Dealt) (b : Bool) (k : ℕ)
    (hk : ¬ (b = true ∧ a ≤ k ∧ k < a + n)) : mergeWith Fr base x b k = mergeWith Fr base x' b k := by
  simp only [mergeWith, nth]
  split_ifs with _ c
  exacts [h b ⟨k, c⟩ hk, rfl, rfl]
theorem spareOf_congr {a n : ℕ} {v v' : Dealt} (h : ∀ i < n, v true (a + i) = v' true (a + i)) : spareOf a n v = spareOf a n v' :=
  funext fun i => by unfold spareOf below; split_ifs with c; exacts [h i c, rfl]
theorem law_spare {a n : ℕ} (han : a + n ≤ 2 ^ 22) {Fr : Bool → ℕ → Prop} (hFr : ∀ i < n, Fr true (a + i)) (base : Dealt)
    {E : Dealt → Prop} (hne : ∃ x, E (mergeWith Fr base x)) (F : Dealt → α)
    (loc : ∀ v v' : Dealt, (∀ b k, ¬ (b = true ∧ a ≤ k ∧ k < a + n) → v b k = v' b k) → (E v ↔ E v') ∧ F v = F v')
    (H : (ℕ → Fp) → α → β) :
    (given (unif Fresh) fun x => E (mergeWith Fr base x)).map (fun x => H (spareOf a n (mergeWith Fr base x)) (F (mergeWith Fr base x))) =
      ((given (unif Fresh) fun x => E (mergeWith Fr base x)).map fun x => F (mergeWith Fr base x)).bind fun y =>
        (unif (Fin n → Fp)).map fun u => H (nth u) y := by
  refine Up.ext_mean fun g => ?_
  simp only [Up.mean_map, Up.mean_bind]
  rw [← mean_spare han hne (fun x x' h => (loc _ _ (merge_off h Fr base)).1) (fun x u => g (H (nth u) (F (mergeWith Fr base x))))
    fun x x' h => by rw [(loc _ _ (merge_off h Fr base)).2]]
  refine congrArg _ (funext fun x => congrArg (fun z => g (H z _)) (funext fun i => ?_))
  simp only [spareOf, below, mergeWith]
  split_ifs with c d
  · exact Eq.symm (dif_pos c)
  · exact absurd (hFr i c) d
  · exact Eq.symm (dif_neg c)

def firstP (n N : ℕ) : (Fin N → Fp) →+ (Fin n → Fp) where
  toFun u i := nth u i
  map_zero' := funext fun i => by simp only [nth]; split_ifs <;> rfl
  map_add' u v := funext fun i => by simp only [nth, Pi.add_apply]; split_ifs <;> simp
theorem firstP_onto {n N : ℕ} (h : n ≤ N) : Function.Surjective (firstP n N) := fun v =>
  ⟨fun i => nth v i, funext fun i => by
    show nth (fun j : Fin N => nth v j) i = v i
    rw [nth, dif_pos (lt_of_lt_of_le i.2 h)]; simp only [nth, dif_pos i.2]⟩
def firstQ (n N : ℕ) : (Fin N → Fq) →+ (Fin n → Fq) where
  toFun u i := nth u i
  map_zero' := funext fun i => by simp only [nth]; split_ifs <;> rfl
  map_add' u v := funext fun i => by simp only [nth, Pi.add_apply]; split_ifs <;> simp
theorem firstQ_onto {n N : ℕ} (h : n ≤ N) : Function.Surjective (firstQ n N) := fun v =>
  ⟨fun i => nth v i, funext fun i => by
    show nth (fun j : Fin N => nth v j) i = v i
    rw [nth, dif_pos (lt_of_lt_of_le i.2 h)]; simp only [nth, dif_pos i.2]⟩
theorem guards_split {n : ℕ × ℕ} (h : n.1 ≤ 2 ^ 16) (g : Vals → ℝ≥0∞) : avg (unif Guards) (fun y => g (cut n (nth y))) =
    avg (unif (Fin n.1 → Fp)) fun a => avg (unif Spare) fun u => g fun k => (nth a k, if k < n.2 then nth u k else 0) := by
  rw [← Up.mean_unif_equiv (α := (Fin (2 ^ 16) → Fp) × Spare)
    (Equiv.arrowProdEquivProdArrow (Fin (2 ^ 16)) (fun _ => Fp) (fun _ => Fq)).symm, Up.mean_unif_prod,
    ← Up.mean_unif_onto (firstP n.1 (2 ^ 16)) (firstP_onto h)]
  refine congrArg _ (funext fun a => congrArg _ (funext fun u => congrArg g (funext fun k => Prod.ext ?_ ?_)))
  · show (if k < n.1 then (nth _ k : Twin).1 else 0) = nth (fun i : Fin n.1 => nth a i) k
    simp only [nth]
    split_ifs <;> rfl
  · show (if k < n.2 then (nth _ k : Twin).2 else 0) = _
    simp only [nth]
    split_ifs <;> rfl
end MoulinHelped.Adaptive
