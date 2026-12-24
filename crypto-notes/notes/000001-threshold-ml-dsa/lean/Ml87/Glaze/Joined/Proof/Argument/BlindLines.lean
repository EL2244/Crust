import Ml87.Glaze.Joined.Proof.Argument.BlindTools
import Ml87.Glaze.Joined.Proof.Argument.Places
-- A copy of `Glaze.Joined.Proof.Argument.BlindLines` at the constants of ML-DSA-87.
/-! # The lines of a block: the opened entries are uniform, the verifier forms the rest of a leaf, and a shift of the blind column moves a closed leaf -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Blinding
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (mean_onto_part through_add through_sum through_self two_lists poly_of_coeffs poly_degree_lt coeffs_poly)
variable {κ : Kind}

/-- The first 17 lines of each layer. -/
abbrev Top (κ : Kind) := Fin κ.layers → Fin 17 → Score
theorem lineOf_add (k : Fin κ.layers) (col col' more more') : lineOf k (col + col') (more + more') = lineOf k col more + lineOf k col' more' := by
  unfold lineOf
  rw [← through_add]
  refine congrArg through (funext fun t => ?_)
  simp only [Pi.add_apply]
  split_ifs <;> rfl
theorem lineOf_sum {ι : Type} (s : Finset ι) (c : ι → Score) (k : Fin κ.layers) (col : ι → Fin κ.cols → Score) (more : ι → Fin 21 → Score) :
    lineOf k (fun g => ∑ i ∈ s, c i * col i g) (fun u => ∑ i ∈ s, c i * more i u) = ∑ i ∈ s, c i • lineOf k (col i) (more i) := by
  unfold lineOf
  rw [← through_sum]
  refine congrArg through (funext fun t => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl
/-- A polynomial of degree `d₀` is the line of its values. -/
theorem lineOf_self (k : Fin κ.layers) {f : Score[X]} (d : f.degree < κ.span) {col : Fin κ.cols → Score}
    (h : ∀ t < κ.width, col (Fin.ofNat _ (κ.width * k + t)) = f.eval ((t + 1 : ℕ) : Score)) :
    lineOf k col (fun u => f.eval ((κ.width + u.val + 1 : ℕ) : Score)) = f := by
  refine Eq.trans (congrArg through (funext fun u => ?_)) (through_self (span_small κ) d)
  split_ifs with c
  · exact h u c
  · have : κ.width + (Fin.ofNat 21 (u.val - κ.width)).val = u := by have : u.val < κ.width + 21 := u.2; simp only [Fin.val_ofNat]; omega
    simp only [this]
theorem nodes_apart (κ : Kind) : Injective (Sum.elim (fun t : Fin κ.width => ((t.val + 1 : ℕ) : Score)) pointAt) :=
  have : κ.width ≤ 35 := by cases κ <;> decide
  (node_inj _ (by omega)).sumElim coset.1 fun a p => (coset.2 p a (by omega)).symm
/-- The further values of a line reach any values at 21 positions. -/
theorem reach_places (k : Fin κ.layers) {G : Finset (Fin 16384)} (hG : #G ≤ 21) (t : Fin 16384 → Score) :
    ∃ m, ∀ p ∈ G, (lineOf k 0 m).eval (pointAt p) = t p := by
  obtain ⟨f, d, low, high⟩ := two_lists univ G (nodes_apart κ) 0 t
  replace d : f.degree < κ.span := d.trans_le (by rw [card_univ, Fintype.card_fin]; exact_mod_cast Nat.add_le_add_left hG _)
  exact ⟨_, fun p hp => by rw [lineOf_self k d fun u c => (low ⟨u, c⟩ (mem_univ _)).symm, high p hp]⟩
/-- The opened entries for the columns `col` and the further values `m` of the first 17 lines. -/
def topsOf (col : Cols κ) (m : Fin 21 → Top κ) (p : Fin 16384) : Top κ :=
  fun k r => (lineOf k (col · (r.castLE (by norm_num))) (m · k r)).eval (pointAt p)
theorem topsOf_add (col col' : Cols κ) (m m') : topsOf (col + col') (m + m') = topsOf col m + topsOf col' m' := by
  funext p k r
  simp only [Pi.add_apply, topsOf, ← eval_add, ← lineOf_add]
  rfl
theorem mean_tops (col : Cols κ) {G : Finset (Fin 16384)} (hG : #G ≤ 21) (φ : (Fin 16384 → Top κ) → ℝ≥0∞) (hφ : ∀ a a', (∀ p ∈ G, a p = a' p) → φ a = φ a') :
    mean (Common.unif (Fin 21 → Top κ)) (fun m => φ (topsOf col m)) = mean (Common.unif (Fin 16384 → Top κ)) φ := by
  let L : (Fin 21 → Top κ) →+ Fin 16384 → Top κ := AddMonoidHom.mk' (topsOf 0) fun a b => by rw [← topsOf_add, add_zero]
  rw [← mean_onto_part G L (fun t => ?_) (topsOf col 0) φ hφ]
  · exact mean_congr _ fun m _ => congrArg φ (by rw [AddMonoidHom.mk'_apply, ← topsOf_add, add_zero, zero_add])
  · choose m hm using fun k r => reach_places k hG fun p => t p k r
    exact ⟨fun u k r => m k r u, fun p hp => funext fun k => funext fun r => by
      rw [AddMonoidHom.mk'_apply, ← hm k r p hp, topsOf]; rfl⟩

theorem lines_degree (z : Sealed κ) (c : Lines κ) : (∑ k, ∑ r, c k r • z.line k r).degree < κ.span :=
  have : (⊥ : WithBot ℕ) < κ.span := WithBot.bot_lt_coe _
  (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff this).2 fun _ _ => (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff this).2 fun _ _ =>
    (degree_smul_le ..).trans_lt (lineOf_degree ..)))
/-- The verifier's values of an opened leaf are the true ones. -/
theorem leafValues_true (z : Sealed κ) (γ t) {e : Fin 5 → Score} (inj : Injective e) (ne : ∀ i, e i ≠ 0) (p) :
    leafValues γ t e (fun i g => (poly (z.col g)).eval (e i), fun i k u => ∑ r, e i ^ r.val * z.more u k r) p
      (fun k r => (z.at p).1 k (r.castLE (by norm_num))) = (remask z γ t).at p := by
  set v : Values κ := (fun i g => (poly (z.col g)).eval (e i), fun i k u => ∑ r, e i ^ r.val * z.more u k r)
  set top : Top κ := fun k r => (z.at p).1 k (r.castLE (by norm_num))
  have rows : (leafValues γ t e v p top).1 = fun k r => (z.line k r).eval (pointAt p) := funext fun k =>
    tall_ext inj ne (fun r => dif_pos r.2) fun i => by
      have : v.1 i = fun g => ∑ r : Fin 22, e i ^ r.val * z.col g r := funext fun g => poly_eval ..
      rw [leafValues_meet _ _ _ _ _ inj ne, this, lineOf_sum univ (fun r : Fin 22 => e i ^ r.val) k (fun r g => z.col g r) fun r u => z.more u k r]
      simp only [eval_finset_sum, eval_smul, smul_eq_mul, Sealed.line]
  refine Prod.ext rows (funext fun j => ?_)
  have : (leafValues γ t e v p top).2 j = (poly (t j)).eval (pointAt p) - ∑ k, ∑ r, γ j k r * (leafValues γ t e v p top).1 k r := rfl
  rw [this, rows]
  simp only [remask, Sealed.at]
  rw [poly_of_coeffs ((degree_sub_le ..).trans_lt (max_lt (poly_degree_lt _) (lines_degree ..)))]
  simp only [eval_sub, eval_finset_sum, eval_smul, smul_eq_mul]

theorem mean_sealing (P) (φ : Sealed κ → ℝ≥0∞) : mean (sealing P) φ =
    mean (given (Common.unif _) (Fair P)) fun c => mean (Common.unif _) fun m => mean (Common.unif _) fun t => φ ⟨c, m, t⟩ := by
  simp only [sealing, mean_bind', mean_pure']
/-- The test is uniform through its masks, and the masks follow from it. -/
theorem test_first (P) (γ : Fin 17 → Lines κ) (φ : Sealed κ → Degree κ → ℝ≥0∞) :
    mean (sealing P) (fun x => φ x (x.test γ)) = mean (Common.unif (Degree κ)) fun t => mean (sealing P) fun z => φ (remask z γ t) t := by
  rw [mean_comm, mean_sealing, mean_sealing]
  refine mean_congr _ fun c _ => mean_congr _ fun m _ => ?_
  let S : Degree κ := fun j => coeffs _ (∑ k, ∑ r, γ j k r • lineOf k (c · r) (m · k r))
  have up (t : Degree κ) : (⟨c, m, t⟩ : Sealed κ).test γ = t + S := funext fun j => funext fun r =>
    (coeff_add ..).trans (congrArg (· + S j r) (congrFun (coeffs_poly (t j)) r))
  have down (t' t : Degree κ) : remask ⟨c, m, t'⟩ γ t = ⟨c, m, t - S⟩ := congrArg (Sealed.mk c m) (funext fun j => funext fun r =>
    (coeff_sub ..).trans (congrArg (· - S j r) (congrFun (coeffs_poly (t j)) r)))
  simp only [up, down, mean_const]
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using mean_unif_equiv (Equiv.addRight S) fun t => φ ⟨c, m, t - S⟩ t

/-! ## The shift -/
/-- Adds `δ r • A` to line `r` of the first layer, in the blind column and the further values. -/
def shift (A : Score[X]) (δ : Fin 22 → Score) (z : Sealed κ) : Sealed κ :=
  ⟨z.col + fun g r => if g = 0 then δ r * A.eval 1 else 0, z.more + fun u k r => if k = 0 then δ r * A.eval ((κ.width + u.val + 1 : ℕ) : Score) else 0, z.mask⟩
theorem shift_back (A δ) (z : Sealed κ) : shift A (-δ) (shift A δ z) = z := by
  obtain ⟨c, m, t⟩ := z
  simp only [shift, Sealed.mk.injEq, and_true]
  constructor
  · funext g r; simp only [Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring
  · funext u k r; simp only [Pi.add_apply, Pi.neg_apply]; split_ifs <;> ring
theorem shift_col (A δ) (z : Sealed κ) {g} (h : g ≠ 0) : (shift A δ z).col g = z.col g := funext fun _ => by simp only [shift, Pi.add_apply, if_neg h, add_zero]
/-- The polynomial has degree `d₀` and vanishes at the nodes of all columns of a layer but the first. -/
def Thin (κ : Kind) (A : Score[X]) : Prop := A.degree < κ.span ∧ ∀ t < κ.width, t ≠ 0 → A.eval ((t + 1 : ℕ) : Score) = 0
theorem shift_at {A} (hA : Thin κ A) (δ) (z : Sealed κ) (p k r) : ((shift A δ z).at p).1 k r = (z.at p).1 k r + if k = 0 then δ r * A.eval (pointAt p) else 0 := by
  have := lineOf_self k (f := if k = 0 then δ r • A else 0) (by split_ifs; exacts [(degree_smul_le ..).trans_lt hA.1, WithBot.bot_lt_coe _])
    (col := fun g => if g = 0 then δ r * A.eval 1 else 0) fun t ht => by
      have lt : κ.width * k + t < κ.cols := by have := k.2; nlinarith
      have e : Fin.ofNat κ.cols (κ.width * k + t) = 0 ↔ k = 0 ∧ t = 0 := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt lt, Fin.val_zero, Fin.val_zero, Nat.add_eq_zero_iff, mul_eq_zero, or_iff_right (by omega)]
      simp only [e]
      by_cases a : k = 0 <;> by_cases b : t = 0 <;> simp [a, b]
      exact .inr (by exact_mod_cast hA.2 t ht b)
  simp only [apply_ite (Polynomial.eval _), eval_smul, smul_eq_mul, eval_zero] at this
  refine (congrArg (Polynomial.eval _) (lineOf_add k (z.col · r) _ (z.more · k r) _)).trans ?_
  rw [eval_add, this, apply_ite (Polynomial.eval _), eval_smul, smul_eq_mul, eval_zero]
  rfl
/-- Such a polynomial can vanish at 21 positions and take the value one at another. -/
theorem thin_exists (κ : Kind) {G : Finset (Fin 16384)} (hG : #G ≤ 21) {p} (hp : p ∉ G) : ∃ A, Thin κ A ∧ (∀ p ∈ G, A.eval (pointAt p) = 0) ∧ A.eval (pointAt p) = 1 := by
  have pos := width_pos κ
  obtain ⟨A, d, low, high⟩ := two_lists (univ.erase ⟨0, pos⟩) (insert p G) (nodes_apart κ) 0 (Pi.single p 1)
  refine ⟨A, ⟨d.trans_le ?_, fun t ht ne => low ⟨t, ht⟩ (mem_erase.2 ⟨fun e => ne (congrArg Fin.val e), mem_univ _⟩)⟩, fun p' h => ?_, ?_⟩
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hp]
    exact_mod_cast (by omega : κ.width - 1 + (#G + 1) ≤ κ.width + 21)
  · rw [high p' (mem_insert_of_mem h), Pi.single_eq_of_ne fun e : p' = p => hp (e ▸ h)]
  · rw [high p (mem_insert_self ..), Pi.single_eq_same]

end Glaze.Game.Joined.Argument.Blinding
