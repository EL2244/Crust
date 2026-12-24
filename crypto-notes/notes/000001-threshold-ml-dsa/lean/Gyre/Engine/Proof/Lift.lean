import Gyre.Engine.Proof.Points
/-! # A bijection on extracted values lifts to the coins of honest dealers -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

theorem nth_lt {β : Type} [Zero β] {n : ℕ} (v : Fin n → β) (i : ℕ) (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h
theorem nth_ge {β : Type} [Zero β] {n : ℕ} (v : Fin n → β) (i : ℕ) (h : n ≤ i) : nth v i = 0 := dif_neg (by omega)
theorem nth_add {β : Type} [AddZeroClass β] {n : ℕ} (v w : Fin n → β) (i : ℕ) : nth (v + w) i = nth v i + nth w i := by
  unfold nth; split <;> simp
theorem Coins.of_add (ω ω' : Coins p) (m : ℕ) : (ω + ω').of m = ω.of m + ω'.of m := nth_add _ _ _
theorem Poly.at_add (c c' : Poly p) (j : Party p) : (c + c').at j = c.at j + c'.at j := by
  simp [Poly.at, add_mul, sum_add_distrib]
theorem Poly.at_smul (a : Fq) (c : Poly p) (j : Party p) : (a • c).at j = a * c.at j := by
  simp [Poly.at, mul_sum, mul_assoc]
theorem total_add (γ : Ext Fq) (v w : Rows p Fq) : total γ (v + w) = total γ v + total γ w := by
  funext e
  simp only [total, Ext.read, nth_add, add_smul, sum_add_distrib, Pi.add_apply]
  ring

/-- The amounts of a dealing's rows: `a t` in row `t`, and in the rows of `χ` what cancels them in the total. -/
def balanced (γ : Ext Fq) (a : ℕ → Fq) : Rows p Fq := fun t =>
  if t.val < p.rows then a t else -nth (∑ u ∈ range p.rows, a u • γ.pow (u + 1)) (t - p.rows)
theorem balanced_add (γ : Ext Fq) (a b : ℕ → Fq) : balanced (p := p) γ (a + b) = balanced γ a + balanced γ b := by
  funext t
  simp only [balanced, Pi.add_apply, add_smul, sum_add_distrib, nth_add]
  split <;> ring
theorem total_balanced (γ : Ext Fq) (a : ℕ → Fq) (x : Fq) : total (p := p) γ (fun t => balanced γ a t * x) = 0 := by
  funext e
  have h1 : nth (fun t => balanced (p := p) γ a t * x) (p.rows + e) =
      -(∑ u ∈ range p.rows, a u • γ.pow (u + 1)) e * x := by
    rw [nth_lt _ _ (by omega)]
    simp only [balanced, add_lt_iff_neg_left, not_lt_zero, if_false, add_tsub_cancel_left]
    rw [nth_lt _ _ e.isLt]
  have h2 : ∀ t ∈ range p.rows, nth (fun t => balanced (p := p) γ a t * x) t • γ.pow (t + 1) = x • (a t • γ.pow (t + 1)) := by
    intro t ht
    rw [mem_range] at ht
    rw [nth_lt _ _ (by omega)]
    simp only [balanced, ht, if_true, smul_smul, mul_comm]
  simp only [total, Ext.read, Pi.add_apply, h1]
  rw [sum_congr rfl h2, ← smul_sum]
  simp [mul_comm]

theorem lift_strong (hp : p.Ok) (Δ : Type) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p))
    (hh : ∀ i ∈ D, i ∉ p.C → (h i).bind (·.points) = none ∧ ∃ m ∈ M i, m < p.procs)
    (hc : ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome)
    (hM : ∀ i ∈ D, ∀ j ∈ D, i ∉ p.C → j ∉ p.C → M i = M j → i = j)
    (r : ℕ) (hr : r ≤ p.rows) (hk : ∀ i ∈ D, i ∉ p.C → ∃ k ∈ h i, k.rows = r)
    (γ : Party p → Ext Fq) (Θ : (Fin (r * (#D - p.f)) → Fq) × Δ ≃ (Fin (r * (#D - p.f)) → Fq) × Δ) :
    ∃ Λ : Coins p × Δ ≃ Coins p × Δ, ∀ ω δ,
      ((fun x => tapeClear (Λ (ω, δ)).1 M D h x.val), (Λ (ω, δ)).2) = Θ (fun x => tapeClear ω M D h x.val, δ) ∧
      (∀ m : Fin p.procs, (∀ i ∈ D, i ∉ p.C → M i ≠ some m.val) → (Λ (ω, δ)).1 m = ω m) ∧
      (∀ m t, ∃ a : Fq, Coins.of (Λ (ω, δ)).1 m t = ω.of m t + a • offCoef p) ∧
      ∀ i ∈ D, i ∉ p.C → ∀ m ∈ M i, header r (Coins.of (Λ (ω, δ)).1 m) (γ i) = header r (ω.of m) (γ i) := by
  let d := #D - p.f
  have hd : d = #D - p.f := rfl
  have hle : d ≤ #(D \ p.C) := by
    have := le_card_sdiff p.C D; have := hp.2.2.2; omega
  obtain ⟨A, hA, hAd⟩ := exists_subset_card_eq hle
  have hAD : ∀ i ∈ A, i ∈ D ∧ i ∉ p.C := fun i hi => mem_sdiff.1 (hA hi)
  obtain ⟨sol, hsol⟩ := exists_solve hp.1 A d hAd
  let amt (e : Fin (r * d) → Fq) (i : Party p) : Rows p Fq :=
    balanced (γ i) fun t => sol (fun g => nth e (t * d + g)) i
  have amt_add (e e' : Fin (r * d) → Fq) (i) : amt (e + e') i = amt e i + amt e' i := by
    simp only [amt]; rw [← balanced_add]; congr 1; funext t
    have : (fun g => nth (e + e') (t * d + g)) = (fun g => nth e (t * d + g)) + fun g => nth e' (t * d + g) := by
      funext g; exact nth_add _ _ _
    rw [this, map_add]; rfl
  let sh : (Fin (r * d) → Fq) →+ Coins p := AddMonoidHom.mk'
    (fun e m t => (∑ i ∈ A, if M i = some m.val then amt e i t else 0) • offCoef p) (by
      intro e e'; funext m t
      simp only [Pi.add_apply, ← add_smul, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun i _ => ?_
      split <;> simp [amt_add])
  have sh_of (e) (i) (hi : i ∈ D) (hi' : i ∉ p.C) (m) (hm : M i = some m) (hm' : m < p.procs) (t) :
      Coins.of (sh e) m t = (if i ∈ A then amt e i t else 0) • offCoef p := by
    rw [Coins.of, nth_lt _ _ hm']
    show (∑ j ∈ A, if M j = some m then amt e j t else 0) • offCoef p = _
    congr 1
    have hne : ∀ j ∈ A, j ≠ i → (if M j = some m then amt e j t else 0) = 0 := fun j hj hne =>
      if_neg fun hj' => hne (hM j (hAD j hj).1 i hi (hAD j hj).2 hi' (hj'.trans hm.symm))
    by_cases hiA : i ∈ A
    · rw [sum_eq_single_of_mem i hiA hne, if_pos hm, if_pos hiA]
    · rw [if_neg hiA]; exact sum_eq_zero fun j hj => hne j hj fun h => hiA (h ▸ hj)
  have hval (ω : Coins p) (e) : (fun x : Fin (r * d) => tapeClear (ω + sh e) M D h x.val) =
      (fun x : Fin (r * d) => tapeClear ω M D h x.val) + e := by
    funext x
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by have := x.isLt; simp [h0] at this
    have htr : x.val / d < r := Nat.div_lt_of_lt_mul (x.isLt.trans_eq (mul_comm _ _))
    have ht : x.val / d < p.rows := by omega
    have ht' : x.val / d < p.rows + 16 := by omega
    have key : ∀ i ∈ D, (rowPoly (ω + sh e) M h i ⟨_, ht'⟩).eval 0 = (rowPoly ω M h i ⟨_, ht'⟩).eval 0 +
        if i ∈ A then sol (fun g => nth e (x.val / d * d + g)) i else 0 := by
      intro i hi
      by_cases hiC : i ∈ p.C
      · obtain ⟨k, hk, hk'⟩ := hc i hi hiC
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
        have : i ∉ A := fun hiA => (hAD i hiA).2 hiC
        simp [rowPoly, Option.mem_def.1 hk, hv, this]
      · obtain ⟨h1, m, hm, hm'⟩ := hh i hi hiC
        have hr (ω : Coins p) : rowPoly ω M h i ⟨_, ht'⟩ = (ω.of m ⟨_, ht'⟩).poly := by
          unfold rowPoly
          obtain ⟨k, hk, hk'⟩ := hk i hi hiC
          rw [Option.mem_def] at hk
          have : k.points = none := by simpa [hk] using h1
          simp [hk, this, Option.mem_def.1 hm, trim, hk', htr.not_ge]
        rw [hr, hr, Poly.eval_zero_poly, Poly.eval_zero_poly, Coins.of_add, Pi.add_apply, Pi.add_apply,
          sh_of e i hi hiC m hm hm']
        simp [offCoef_zero, amt, balanced, ht]
    simp only [tapeClear, tapePoly, eval_finsetSum, eval_mul, eval_C, Pi.add_apply, ← hd, nth_lt _ _ ht']
    rw [sum_congr rfl fun i hi => by rw [key i hi, mul_add], sum_add_distrib]
    congr 1
    have hAD' : A ⊆ D := fun i hi => (hAD i hi).1
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hAD', hsol _ _ (Nat.mod_lt _ hd0), Nat.div_add_mod',
      nth_lt _ _ x.isLt]
  obtain ⟨Λ, hΛ⟩ := exists_lift (fun (ω : Coins p) (x : Fin (r * d)) => tapeClear ω M D h x.val) sh hval Θ
  refine ⟨Λ, fun ω δ => ?_⟩
  obtain ⟨h1, e, he⟩ := hΛ ω δ
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro m hm; rw [he]; funext t
    show ω m t + (∑ i ∈ A, if M i = some m.val then amt e i t else 0) • offCoef p = _
    rw [sum_eq_zero fun i hi => if_neg (hm i (hAD i hi).1 (hAD i hi).2), zero_smul, add_zero]
  · intro m t; rw [he, Coins.of_add]
    by_cases hm : m < p.procs
    · exact ⟨_, by rw [Pi.add_apply]; congr 1; unfold Coins.of; rw [nth_lt _ _ hm]; rfl⟩
    · exact ⟨0, by rw [Pi.add_apply]; congr 1; unfold Coins.of; rw [nth_ge _ _ (by omega)]; simp⟩
  · intro i hi hiC m hm
    obtain ⟨-, m', hm1, hm'⟩ := hh i hi hiC
    obtain rfl : m = m' := by rw [Option.mem_def] at hm hm1; simpa [hm] using hm1
    rw [he, Coins.of_add]
    simp only [header]; congr 1; funext k
    have : (fun t => trim r (ω.of m + Coins.of (sh e) m) t k) = (fun t => trim r (ω.of m) t k) +
        fun t => (if i ∈ A then amt e i t else 0) * offCoef p k := by
      funext t
      by_cases ht : r ≤ t.val ∧ t.val < p.rows
      · have h0 : (fun g => nth e (t * d + g)) = 0 := funext fun g =>
          nth_ge _ _ ((Nat.mul_le_mul_right d ht.1).trans (Nat.le_add_right _ _))
        simp [trim, ht, amt, balanced, h0]
      · simp only [trim, ht, if_false, Pi.add_apply]; rw [sh_of e i hi hiC m hm hm']; rfl
    rw [this, total_add]
    by_cases hiA : i ∈ A
    · simp only [hiA, if_true, amt, total_balanced, add_zero]
    · have h0 := total_balanced (p := p) (γ i) 0 0
      simp only [mul_zero] at h0
      simp only [hiA, if_false, zero_mul, h0, add_zero]

theorem lift : Lift := by
  intro p hp Δ M D h _ hh hc hM r hr hk γ Θ
  obtain ⟨Λ, hΛ⟩ := lift_strong hp Δ M D h hh hc hM r hr hk γ Θ
  refine ⟨Λ, fun ω δ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ ω δ
  refine ⟨h1, h2, fun m t c hc => ?_, h4⟩
  obtain ⟨a, ha⟩ := h3 m t
  rw [ha, Poly.at_add, Poly.at_smul, offCoef_padded hp c hc, mul_zero, add_zero]
end Gyre.Engine
