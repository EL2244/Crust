import Common.Tools.Rounding
import Common.Tools.Mean
import Common.Laws
/-! # Counts for rounding, and uniform boxes under shifts -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {n : ℕ}

theorem high_stable_up (r : Fq) {e : ℤ} (h0 : 0 ≤ e) (h : (decompose r).2 + e ≤ 261888) :
    useHint false (r + e) = useHint false r := by
  have a := val_add_int r e
  have v : r.val < 8380417 := ZMod.val_lt r
  have v' : (r + e).val < 8380417 := ZMod.val_lt _
  suffices h : (decompose (r + e)).1 = (decompose r).1 by simp only [useHint_form, Bool.false_eq_true, if_false, h]
  have c := decompose_cases r
  have c' := decompose_cases (r + e)
  have a' : ((r + e).val : ℤ) = r.val + e ∨ ((r + e).val : ℤ) = r.val + e - 8380417 := by omega
  clear a
  omega
/-- At most `16 m` values have a low part among the `m` integers from `a`. -/
theorem encard_low_mem (a : ℤ) (m : ℕ) :
    {r : Fq | a ≤ (decompose r).2 ∧ (decompose r).2 < a + m}.encard ≤ (16 * m : ℕ) := by
  let f : ZMod 16 × Fin m → Fq := fun x => 523776 * (x.1.val : Fq) + ((a + x.2.val : ℤ) : Fq)
  have sub : {r : Fq | a ≤ (decompose r).2 ∧ (decompose r).2 < a + m} ⊆ Set.range f := fun r hr =>
    ⟨(useHint false r, ⟨((decompose r).2 - a).toNat, by have := hr.1; have := hr.2; omega⟩), by
      have e : a + (((decompose r).2 - a).toNat : ℤ) = (decompose r).2 := by have := hr.1; omega
      simp only [f, e]; exact (high_add_low r).symm⟩
  refine (Set.encard_le_encard sub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
/-- For a uniform value, a change `e` moves the high part with chance at most `16 |e|/q`. -/
theorem high_moves (e : ℤ) : mean (unif Fq) (fun r => ind (useHint false (r + e) ≠ useHint false r)) ≤ (16 * e.natAbs : ℕ) / q := by
  have up (e : ℤ) (h0 : 0 ≤ e) :
      mean (unif Fq) (fun r => ind (useHint false (r + e) ≠ useHint false r)) ≤ (16 * e.natAbs : ℕ) / q := by
    have h := mean_unif_set _ _ (encard_low_mem (261889 - e) e.natAbs)
    rw [ZMod.card] at h
    refine le_trans (mean_mono _ fun r _ => ind_mono fun ne => ?_) h
    have := abs_le.1 (abs_low_le r)
    have := mt (high_stable_up r h0) ne
    simp only [Set.mem_ofPred_eq]; omega
  rcases le_total 0 e with h0 | h0
  · exact up e h0
  · have h := up (-e) (by omega)
    rw [Int.natAbs_neg, ← mean_unif_equiv (Equiv.addRight (e : Fq))] at h
    refine le_trans (mean_mono _ fun r _ => ind_mono fun ne => ?_) h
    simpa using ne.symm
/-- A uniform value fails the test `|LowBits(r)| < γ₂ - β` with chance at most `32 (β + 1)/q`. -/
theorem low_large (β : ℕ) : mean (unif Fq) (fun r => ind ¬ (decompose r).2.natAbs + β < 261888) ≤ (32 * (β + 1) : ℕ) / q := by
  have h1 := mean_unif_set _ _ (encard_low_mem (261888 - β) (β + 1))
  have h2 := mean_unif_set _ _ (encard_low_mem (-261888) (β + 1))
  rw [ZMod.card] at h1 h2
  refine le_trans (mean_mono _ fun r _ => ind_mono fun ne => ?_) ((mean_ind_or_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · have := abs_le.1 (abs_low_le r)
    simp only [Set.mem_ofPred_eq]; omega
  · rw [← ENNReal.add_div, ← Nat.cast_add]; congr 2; ring

/-! ## Uniform boxes -/
/-- The mass of an image with one preimage. -/
theorem map_apply_of_unique {α β : Type} (p : PMF α) (f : α → β) {a : α} {b : β} (h : f a = b) (u : ∀ x, f x = b → x = a) :
    p.map f b = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun x hx => if_neg fun e => hx (u x e.symm), if_pos h.symm]
/-- The mass of a point of a box. -/
theorem boxInt_apply (lo : ℤ) (w : ℕ) (v : Vec n ℤ) :
    boxInt n lo w v = if ∀ i, lo ≤ v i ∧ v i ≤ lo + w then ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ (n * 256) else 0 := by
  split_ifs with h
  · rw [boxInt, PMF.monad_map_eq_map, map_apply_of_unique _ _
      (a := fun i => (⟨(v i - lo).toNat, by have := h i; omega⟩ : Fin (w + 1)))
      (funext fun i => by have := h i; simp only; omega)
      fun x e => funext fun i => by have := congrFun e i; exact Fin.ext (by simp only at this ⊢; omega)]
    simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
  · exact (PMF.apply_eq_zero_iff _ _).2 fun hv => h (boxInt_range hv)
/-- A shift by `s` with `‖s‖ ≤ β` keeps the mass of each point that lies `β` inside the box. This is why a response that
passes the norm test does not depend on the key. -/
theorem boxInt_shift {lo : ℤ} {w β : ℕ} {s z : Vec n ℤ} (hs : size s ≤ β) (hz : ∀ i, lo + β ≤ z i ∧ z i + β ≤ lo + w) :
    (boxInt n lo w).map (· + s) z = boxInt n lo w z := by
  have b (i) := size_le_iff.1 hs i
  rw [map_apply_of_unique _ (· + s) (a := z - s) (sub_add_cancel z s) fun x e => by rw [← e, add_sub_cancel_right],
    boxInt_apply, boxInt_apply, if_pos, if_pos]
  · intro i; have := hz i; omega
  · intro i; have := hz i; have := b i; simp only [Pi.sub_apply]; omega

/-! ## Rotations -/
open Negacyclic in
/-- Independent draws from a symmetric distribution keep their distribution under a rotation. -/
theorem each_rot_of_symm {p : PMF ℤ} (hp : ∀ x, p (-x) = p x) (g : ZMod 512) :
    (each (n * 256) fun _ => p).map (rot g) = each (n * 256) fun _ => p := by
  ext y
  rw [map_apply_of_unique _ _ (rot_rot_neg g y) fun x e => by rw [← e, rot_neg_rot]]
  simp only [each_apply, rot_apply]
  exact Fintype.prod_equiv (shiftE (-g) n) _ _ fun i => by split_ifs <;> simp [hp]
theorem gauss_neg_zero (s : ℝ) (x : ℤ) : gauss s 0 (-x) = gauss s 0 x := by
  unfold gauss
  dsimp only
  split_ifs with h
  · simp only [PMF.normalize_apply, Int.cast_neg, sub_zero, neg_sq]
  · show PMF.pure _ _ = PMF.pure _ _
    by_cases hx : x = 0 <;> simp [hx]
theorem each_rot (g : ZMod 512) (s : ℝ) :
    (each (n * 256) fun _ => gauss s).map (rot g) = each (n * 256) fun _ => gauss s := each_rot_of_symm (gauss_neg_zero s) g
theorem gauss₂_rot (s1 s2 : ℝ) (g : ZMod 512) : (gauss₂ s1 s2).map (fun x => (rot g x.1, rot g x.2)) = gauss₂ s1 s2 := by
  show PMF.map _ ((each (5 * 256) fun _ => gauss s1).bind fun a => (each (6 * 256) fun _ => gauss s2).bind
      fun b => PMF.pure (a, b)) =
    ((each (5 * 256) fun _ => gauss s1).bind fun a => (each (6 * 256) fun _ => gauss s2).bind fun b => PMF.pure (a, b))
  calc _ = ((each (5 * 256) fun _ => gauss s1).map (rot g)).bind fun a =>
        ((each (6 * 256) fun _ => gauss s2).map (rot g)).bind fun b => PMF.pure (a, b) := by
          simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    _ = _ := by rw [each_rot, each_rot]
end Common
