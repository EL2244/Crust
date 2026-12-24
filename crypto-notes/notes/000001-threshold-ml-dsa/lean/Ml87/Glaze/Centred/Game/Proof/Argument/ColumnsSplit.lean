import Ml87.Glaze.Centred.Game.Proof.Argument.Opened
-- A copy of `Glaze.Centred.Game.Proof.Argument.ColumnsSplit` at the constants of ML-DSA-87.
/-! # A uniform draw read through a bijection, and the split of a polynomial into columns -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

theorem mean_given_unif {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} [Nonempty {a // P a}] (φ : α → ℝ≥0∞) :
    mean (given (Common.unif α) P) φ = mean (Common.unif {a // P a}) fun a => φ a := by rw [given_unif, mean_map]
/-- A secret with the property `S` gives two messages. The first message and a part of the second take each value for exactly one secret, and
a relation fixes the second message from that part. Then the first message is uniform, and the second is uniform under the relation. -/
theorem two_messages {X A V W : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] {S : X → Prop} (f : X → A)
    (g : X → V) (P : A → V → Prop) (ρ : V → W) (meets : ∀ x, S x → P (f x) (g x)) (fixes : ∀ a v v', P a v → P a v' → ρ v = ρ v' → v = v')
    (onto : ∀ a v, ∃ x, S x ∧ f x = a ∧ ρ (g x) = ρ v) (once : ∀ x x', S x → S x' → f x = f x' → g x = g x' → x = x') (φ : A → V → ℝ≥0∞) :
    mean (given (Common.unif X) S) (fun x => φ (f x) (g x)) = mean (Common.unif A) fun a => mean (given (Common.unif V) (P a)) (φ a) := by
  choose back hS hf hρ using onto
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have : Nonempty {x // S x} := ⟨⟨_, hS a₀ v₀⟩⟩
  have holds (a v) : P a (g (back a v)) := by have := meets _ (hS a v); rwa [hf] at this
  have : Fintype (Set.range ρ) := (Set.finite_range ρ).fintype
  let part (v : V) : Set.range ρ := ⟨ρ v, v, rfl⟩
  have : Nonempty (Set.range ρ) := ⟨part v₀⟩
  let full (a : A) (w : Set.range ρ) : V := g (back a w.2.choose)
  have again (a v) (h : P a v) : full a (part v) = v := fixes a _ _ (holds ..) h ((hρ ..).trans (part v).2.choose_spec)
  have one : Bijective fun x : {x // S x} => (f x, part (g x)) := by
    refine ⟨fun x x' h => ?_, fun ⟨a, w, v, hv⟩ => ⟨⟨_, hS a v⟩, Prod.ext (hf a v) (Subtype.ext ((hρ a v).trans hv))⟩⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (once _ _ x.2 x'.2 h₁ (fixes _ _ _ (meets _ x.2) (h₁ ▸ meets _ x'.2) (congrArg Subtype.val h₂)))
  have two (a) : Bijective fun v : {v // P a v} => part v :=
    ⟨fun v v' h => Subtype.ext (fixes a _ _ v.2 v'.2 (congrArg Subtype.val h)),
      fun ⟨w, v, hv⟩ => ⟨⟨_, holds a v⟩, Subtype.ext ((hρ a v).trans hv)⟩⟩
  have left := mean_bijective one fun u => φ u.1 (full u.1 u.2)
  rw [mean_unif_prod] at left
  rw [mean_given_unif, mean_congr _ fun (x : {x // S x}) _ => congrArg (φ (f x)) (again _ _ (meets _ x.2)).symm, left]
  refine mean_congr _ fun a _ => ?_
  have : Nonempty {v // P a v} := ⟨⟨_, holds a v₀⟩⟩
  rw [mean_given_unif, ← mean_bijective (two a) fun w => φ a (full a w)]
  exact mean_congr _ fun v _ => congrArg (φ a) (again _ _ v.2)

variable {F : Type} [Field F] {e : Fin 6 → F} (inj : Injective e) (ne : ∀ i, e i ≠ 0)
include inj ne
/-- Columns of degree 21 with no value at six points split only the zero polynomial trivially. -/
theorem split_zero (d : ℕ → F[X]) (n : ℕ) (r : F[X]) (deg : ∀ c < n, (d c).natDegree < 22) (roots : ∀ c < n, ∀ i, (d c).eval (e i) = 0)
    (h : ∑ c ∈ range n, d c * X ^ (16 * c) + r * X ^ (16 * n) = 0) : (∀ c < n, d c = 0) ∧ r = 0 := by
  induction n generalizing r with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨low, top⟩ := ih (d n + r * X ^ 16) (fun c hc => deg c (by omega)) (fun c hc => roots c (by omega)) (by
      rw [← h, sum_range_succ]; ring)
    have dn : d n = -(r * X ^ 16) := eq_neg_of_add_eq_zero_left top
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
/-- Each polynomial splits into columns of degree 21 with any values at six points, and a rest. -/
theorem split_any (u : ℕ → Fin 6 → F) (n : ℕ) {D : ℕ} (hD : 6 ≤ D) (M : F[X]) (deg : M.natDegree < 16 * n + D) :
    ∃ (d : ℕ → F[X]) (r : F[X]), (∀ c, (d c).natDegree < 22) ∧ r.natDegree < D ∧ (∀ c < n, ∀ i, (d c).eval (e i) = u c i) ∧
      M = ∑ c ∈ range n, d c * X ^ (16 * c) + r * X ^ (16 * n) := by
  induction n generalizing D with
  | zero => exact ⟨0, M, by simp, by simpa using deg, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨d, r, hd, hr, val, rfl⟩ := ih (D := D + 16) (by omega) (by omega)
    have mon : (X ^ 16 : F[X]).Monic := monic_X_pow 16
    have low : (r %ₘ X ^ 16).natDegree < 16 := by
      have := natDegree_modByMonic_lt r mon (by intro h; simpa using congrArg natDegree h)
      rwa [natDegree_X_pow] at this
    let h := Lagrange.interpolate univ e fun i => (u n i - (r %ₘ X ^ 16).eval (e i)) / e i ^ 16
    have small : h.natDegree < 6 := by
      have : h.degree < (6 : ℕ) := Lagrange.degree_interpolate_lt _ inj.injOn
      exact Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ this))
    refine ⟨update d n (r %ₘ X ^ 16 + X ^ 16 * h), r /ₘ X ^ 16 - h, fun c => ?_, ?_, fun c hc i => ?_, ?_⟩
    · rcases eq_or_ne c n with rfl | nc
      · rw [update_self]
        have : (X ^ 16 * h).natDegree ≤ 16 + 5 := natDegree_mul_le_of_le (natDegree_X_pow_le _) (by omega)
        exact (natDegree_add_le ..).trans_lt (max_lt (by omega) (by omega))
      · rw [update_of_ne nc]; exact hd c
    · refine (natDegree_sub_le ..).trans_lt (max_lt ?_ (by omega))
      rw [natDegree_divByMonic _ mon, natDegree_X_pow]; omega
    · rcases eq_or_ne c n with rfl | nc
      · rw [update_self, eval_add, eval_mul, eval_pow, eval_X, Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ i),
          mul_div_cancel₀ _ (pow_ne_zero _ (ne i)), add_sub_cancel]
      · rw [update_of_ne nc]; exact val c (by omega) i
    · have same (v : F[X]) : ∑ c ∈ range n, update d n v c * X ^ (16 * c) = ∑ c ∈ range n, d c * X ^ (16 * c) :=
        sum_congr rfl fun c hc => by rw [update_of_ne (mem_range.1 hc).ne]
      rw [sum_range_succ, update_self, same]
      conv_lhs => rw [← modByMonic_add_div r (X ^ 16)]
      ring

end Glaze.Game.Argument
