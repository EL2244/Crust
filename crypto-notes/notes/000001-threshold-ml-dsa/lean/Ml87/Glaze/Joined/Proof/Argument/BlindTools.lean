import Ml87.Glaze.Centred.Game.Proof.Argument.Columns
-- A copy of `Glaze.Joined.Proof.Argument.BlindTools` at the constants of ML-DSA-87.
/-! # Tools for the zero knowledge of one proof: conditioning, shifts, and the split of a polynomial into columns -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Blinding
open Common hiding Vec
open Polynomial Function Classical Matrix
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (mean_bijective mean_onto mean_given_unif)
variable {α β : Type}

/-- A draw splits into a message and a draw given the message. -/
theorem map_given (p : PMF α) (f : α → β) : p.map (fun x => (f x, x)) = (p.map f).bind fun y => (given p (f · = y)).map (y, ·) := ext_mean fun φ => by
  have e (y : β) : p.map f y * mean (given p (f · = y)) (fun x => φ (y, x)) = mean p fun x => if f x = y then φ (y, x) else 0 := by
    have := mul_mean_given p (f · = y) fun x => φ (y, x)
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean_map, mean_bind]
  simp only [mean_map _ (Prod.mk _)]
  conv_rhs => rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => if_neg hv.symm, if_pos rfl]
/-- A map that keeps a distribution and an event keeps the distribution given the event. -/
theorem given_keep {p : PMF α} {E : α → Prop} {τ : α → α} (keep : ∀ φ : α → ℝ≥0∞, mean p (fun a => φ (τ a)) = mean p φ) (hE : ∀ a, E (τ a) ↔ E a) (φ : α → ℝ≥0∞) :
    mean (given p E) (fun a => φ (τ a)) = mean (given p E) φ := by
  by_cases z : p.toOuterMeasure {x | E x} = 0
  · rw [given_of_null z, keep]
  rw [← ENNReal.mul_right_inj z (event_ne_top _ _), mul_mean_given, mul_mean_given, ← keep fun a => if E a then φ a else 0]
  simp only [hE]
/-- An event is rare if many maps keep the distribution and one of them at most leads into the event. -/
theorem rare_of_keep {H : Type} [Fintype H] [Nonempty H] {p : PMF α} {A : α → Prop} (τ : H → α → α)
    (keep : ∀ h (φ : α → ℝ≥0∞), mean p (fun a => φ (τ h a)) = mean p φ) (once : ∀ a h h', A (τ h a) → A (τ h' a) → h = h') :
    mean p (fun a => ind (A a)) ≤ (Fintype.card H : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun h _ => (keep h fun a => ind (A a)).symm, ← mean_sum]
  refine mean_le_one _ fun a => ?_
  by_cases c : ∃ h, A (τ h a)
  · obtain ⟨h, c⟩ := c
    rw [sum_eq_single h (fun h' _ ne => ind_neg fun c' => ne (once a _ _ c' c)) (by simp)]
    exact ind_le_one _
  · rw [sum_eq_zero fun h _ => ind_neg fun c' => c ⟨h, c'⟩]
    exact zero_le_one
/-- A secret with the property `S` gives two messages. The first message, a part of the second and a hidden value take each value for exactly one secret, and the second
message follows from its part. Then the first message is uniform, and the second follows from a uniform value. -/
theorem two_messages {X A B V W : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype V] [AddCommGroup V] [Fintype W]
    [AddCommGroup W] {S : X → Prop} (f : X → A) (b : X → B) (g : X → V) (F : A → V → V) (ρ : V →+ W) (hρ : Surjective ρ) (meets : ∀ x, S x → F (f x) (g x) = g x)
    (reads : ∀ a v v', ρ v = ρ v' → F a v = F a v') (onto : ∀ a c v, ∃ x, S x ∧ f x = a ∧ b x = c ∧ ρ (g x) = ρ v)
    (once : ∀ x x', S x → S x' → f x = f x' → b x = b x' → g x = g x' → x = x') (φ : A → V → ℝ≥0∞) :
    mean (given (Common.unif X) S) (fun x => φ (f x) (g x)) = mean (Common.unif A) fun a => mean (Common.unif V) fun v => φ a (F a v) := by
  have : Nonempty {x // S x} := let ⟨x, h, _⟩ := onto (Classical.arbitrary A) (Classical.arbitrary B) 0; ⟨⟨x, h⟩⟩
  have back (a v) : F a (surjInv hρ (ρ v)) = F a v := reads _ _ _ (surjInv_eq ..)
  have one : Bijective fun x : {x // S x} => (f x, b x, ρ (g x)) := by
    refine ⟨fun x x' h => ?_, fun ⟨a, c, w⟩ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ : f x = f x' ∧ b x = b x' ∧ ρ (g x) = ρ (g x') := by simpa only [Prod.mk.injEq] using h
      exact Subtype.ext (once _ _ x.2 x'.2 h₁ h₂ (by rw [← meets _ x.2, ← meets _ x'.2, h₁, reads _ _ _ h₃]))
    · obtain ⟨v, rfl⟩ := hρ w
      obtain ⟨x, hx, h₁, h₂, h₃⟩ := onto a c v
      exact ⟨⟨x, hx⟩, by simp only [h₁, h₂, h₃]⟩
  have left := mean_bijective one fun u => φ u.1 (F u.1 (surjInv hρ u.2.2))
  simp only [mean_unif_prod, mean_const, back] at left
  rw [mean_given_unif, mean_congr _ fun (x : {x // S x}) _ => congrArg (φ (f x)) (meets _ x.2).symm, left]
  refine mean_congr _ fun a _ => ?_
  rw [← mean_onto ρ hρ 0]
  simp only [zero_add, back]

variable {F : Type} [Field F] {e : Fin 5 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0)
include inj ne
/-- Five combinations and the first 17 of 22 values fix all values. -/
theorem tall_ext {a a' : Fin 22 → F} (low : ∀ r : Fin 17, a (r.castLE (by norm_num)) = a' (r.castLE (by norm_num)))
    (h : ∀ i, ∑ r, e i ^ r.val * a r = ∑ r, e i ^ r.val * a' r) : a = a' := by
  have rows (f : Fin 22 → F) : ∑ r, f r = ∑ r : Fin 17, f (r.castLE (by norm_num)) + ∑ j : Fin 5, f ⟨17 + j, by omega⟩ := Fin.sum_univ_add (a := 17) (b := 5) f
  have high : (fun j : Fin 5 => a ⟨17 + j, by omega⟩) = fun j : Fin 5 => a' ⟨17 + j, by omega⟩ :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (det_vandermonde_ne_zero_iff.2 inj).isUnit) (funext fun i => by
      have := h i
      rw [rows, rows] at this
      simp only [low, pow_add, mul_assoc, ← mul_sum] at this
      exact mul_left_cancel₀ (pow_ne_zero _ (ne i)) (add_left_cancel this))
  funext r
  by_cases c : r.val < 17
  · exact low ⟨r, c⟩
  · have := congrFun high ⟨r - 17, by omega⟩
    have e : (⟨17 + (r.val - 17), by omega⟩ : Fin 22) = r := Fin.ext (by simp only; omega)
    simpa only [e] using this
theorem split_more [Fintype F] (m n : ℕ) :
    Bijective fun more : Fin m → Fin n → Fin 22 → F => ((fun i k u => ∑ r, e i ^ r.val * more u k r : Fin 5 → Fin n → Fin m → F),
      (fun u k r => more u k (r.castLE (by norm_num)) : Fin m → Fin n → Fin 17 → F)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a a' h => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    funext u k
    exact tall_ext inj ne (fun r => congrFun (congrFun (congrFun h₂ u) k) r) fun i => congrFun (congrFun (congrFun h₁ i) k) u
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact congrArg _ (by ring)
/-- Any first 17 values extend to 22 values whose five combinations vanish. -/
theorem tall_kernel [Fintype F] (h : Fin 17 → F) : ∃ δ : Fin 22 → F, (∀ i, ∑ r, e i ^ r.val * δ r = 0) ∧ ∀ r : Fin 17, δ (r.castLE (by norm_num)) = h r := by
  obtain ⟨a, ha⟩ := (split_more inj ne 1 1).2 (0, fun _ _ => h)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj ha
  exact ⟨a 0 0, fun i => congrFun (congrFun (congrFun h₁ i) 0) 0, congrFun (congrFun (congrFun h₂ 0) 0)⟩
/-- Columns of degree 21 with no value at five points split only the zero polynomial trivially. -/
theorem split_zero (d : ℕ → F[X]) (n : ℕ) (r : F[X]) (deg : ∀ c < n, (d c).natDegree < 22) (roots : ∀ c < n, ∀ i, (d c).eval (e i) = 0)
    (h : ∑ c ∈ range n, d c * X ^ (17 * c) + r * X ^ (17 * n) = 0) : (∀ c < n, d c = 0) ∧ r = 0 := by
  induction n generalizing r with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨low, top⟩ := ih (d n + r * X ^ 17) (fun c hc => deg c (by omega)) (fun c hc => roots c (by omega)) (by
      rw [← h, sum_range_succ]; ring)
    have dn : d n = -(r * X ^ 17) := eq_neg_of_add_eq_zero_left top
    have zero : r = 0 := by
      by_contra nz
      have := deg n (by omega)
      rw [dn, natDegree_neg, natDegree_mul_X_pow _ nz] at this
      refine nz (eq_zero_of_natDegree_lt_card_of_eval_eq_zero r inj (fun i => ?_) (by rw [Fintype.card_fin]; omega))
      have := roots n (by omega) i
      rw [dn, eval_neg, neg_eq_zero, eval_mul, eval_pow, eval_X] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (ne i))
    refine ⟨fun c hc => ?_, zero⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact low c hc
    · rw [dn, zero, zero_mul, neg_zero]
/-- Each polynomial splits into columns of degree 21 with any values at five points, and a rest. -/
theorem split_any (u : ℕ → Fin 5 → F) (n : ℕ) {D : ℕ} (hD : 5 ≤ D) (M : F[X]) (deg : M.natDegree < 17 * n + D) :
    ∃ (d : ℕ → F[X]) (r : F[X]), (∀ c, (d c).natDegree < 22) ∧ r.natDegree < D ∧ (∀ c < n, ∀ i, (d c).eval (e i) = u c i) ∧
      M = ∑ c ∈ range n, d c * X ^ (17 * c) + r * X ^ (17 * n) := by
  induction n generalizing D with
  | zero => exact ⟨0, M, by simp, by simpa using deg, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨d, r, hd, hr, val, rfl⟩ := ih (D := D + 17) (by omega) (by omega)
    have mon : (X ^ 17 : F[X]).Monic := monic_X_pow 17
    have low : (r %ₘ X ^ 17).natDegree < 17 := by
      have := natDegree_modByMonic_lt r mon (by intro h; simpa using congrArg natDegree h)
      rwa [natDegree_X_pow] at this
    let h := Lagrange.interpolate univ e fun i => (u n i - (r %ₘ X ^ 17).eval (e i)) / e i ^ 17
    have small : h.natDegree < 5 := by
      have : h.degree < (5 : ℕ) := Lagrange.degree_interpolate_lt _ inj.injOn
      exact Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ this))
    refine ⟨update d n (r %ₘ X ^ 17 + X ^ 17 * h), r /ₘ X ^ 17 - h, fun c => ?_, ?_, fun c hc i => ?_, ?_⟩
    · rcases eq_or_ne c n with rfl | nc
      · rw [update_self]
        have : (X ^ 17 * h).natDegree ≤ 17 + 4 := natDegree_mul_le_of_le (natDegree_X_pow_le _) (by omega)
        exact (natDegree_add_le ..).trans_lt (max_lt (by omega) (by omega))
      · rw [update_of_ne nc]; exact hd c
    · refine (natDegree_sub_le ..).trans_lt (max_lt ?_ (by omega))
      rw [natDegree_divByMonic _ mon, natDegree_X_pow]; omega
    · rcases eq_or_ne c n with rfl | nc
      · rw [update_self, eval_add, eval_mul, eval_pow, eval_X, Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ i),
          mul_div_cancel₀ _ (pow_ne_zero _ (ne i)), add_sub_cancel]
      · rw [update_of_ne nc]; exact val c (by omega) i
    · have same (v : F[X]) : ∑ c ∈ range n, update d n v c * X ^ (17 * c) = ∑ c ∈ range n, d c * X ^ (17 * c) :=
        sum_congr rfl fun c hc => by rw [update_of_ne (mem_range.1 hc).ne]
      rw [sum_range_succ, update_self, same]
      conv_lhs => rw [← modByMonic_add_div r (X ^ 17)]
      ring

end Glaze.Game.Joined.Argument.Blinding
