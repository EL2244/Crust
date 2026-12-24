import LowerBounds.FewVectors.Main
import LowerBounds.FewVectors.Witness.Pieces
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
/-! # Designs that meet the premises, and designs that drop one -/
noncomputable section
namespace LowerBounds.FewVectors.Witness
open Finset Module Matrix WithLp
open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {N T m : ℕ}

/-- **Witness.** Each real matrix has a generalised inverse. -/
theorem exists_inverse (Γ : Matrix ι ι ℝ) : ∃ G, Γ * G * Γ = Γ := by
  obtain ⟨r, hr⟩ := (Matrix.toLin' Γ).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, hg⟩ := r.exists_extend
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  have e := congrArg Subtype.val (LinearMap.congr_fun hr ⟨Matrix.toLin' Γ u, u, rfl⟩)
  rw [← hg] at e
  simpa using e

omit [DecidableEq ι] in
theorem range_gram (B : Matrix κ ι ℝ) (v : κ → ℝ) : ∃ w, (Bᵀ * B) *ᵥ w = Bᵀ *ᵥ v := by
  classical
  let K := LinearMap.range (Matrix.toEuclideanLin B)
  obtain ⟨w, hw⟩ := K.starProjection_apply_mem (toLp 2 v)
  refine ⟨w.ofLp, ?_⟩
  rw [← mulVec_mulVec]
  funext i
  have := K.starProjection_inner_eq_zero (toLp 2 v) _ ⟨EuclideanSpace.single i 1, rfl⟩
  rw [← hw, inner_sub_left, sub_eq_zero] at this
  simpa [PiLp.inner_apply, Matrix.toLpLin_apply, mulVec, dotProduct] using this.symm

omit [DecidableEq ι] in
theorem form_le {B : Matrix κ ι ℝ} {G : Matrix ι ι ℝ} (hG : Bᵀ * B * G * (Bᵀ * B) = Bᵀ * B) (v : κ → ℝ) :
    Bᵀ *ᵥ v ⬝ᵥ G *ᵥ Bᵀ *ᵥ v ≤ v ⬝ᵥ v := by
  obtain ⟨w, hw⟩ := range_gram B v
  have sw (u : κ → ℝ) : B *ᵥ w ⬝ᵥ u = w ⬝ᵥ Bᵀ *ᵥ u := by rw [dotProduct_mulVec, vecMul_transpose]
  have e1 : Bᵀ *ᵥ v ⬝ᵥ G *ᵥ Bᵀ *ᵥ v = B *ᵥ w ⬝ᵥ B *ᵥ w := by
    have sym (u : ι → ℝ) : (Bᵀ * B) *ᵥ w ⬝ᵥ u = w ⬝ᵥ (Bᵀ * B) *ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose]
    rw [← hw, sym, mulVec_mulVec, mulVec_mulVec, hG, sw, mulVec_mulVec]
  have e2 : B *ᵥ w ⬝ᵥ v = B *ᵥ w ⬝ᵥ B *ᵥ w := by rw [sw, sw, ← hw, mulVec_mulVec]
  have e3 : 0 ≤ (v - B *ᵥ w) ⬝ᵥ (v - B *ᵥ w) := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v (B *ᵥ w), e2] at e3
  linarith

theorem arcs {h : Fin N} {D : Finset (Fin N)} (hD : h ∉ D) (f : ℕ → ℝ) :
    ∑ W : Finset (Fin N), (if h ∈ W ∧ W.erase h ⊆ D then f #W else 0) = ∑ u ∈ range (#D + 1), (#D).choose u * f (u + 1) := by
  rw [← sum_filter, ← sum_congr rfl fun u _ => nsmul_eq_mul _ _, ← sum_powerset_apply_card fun u => f (u + 1)]
  refine sum_bij' (fun W _ => W.erase h) (fun U _ => insert h U) (by simp) (fun U hU => ?_) (fun W hW => ?_)
    (fun U hU => ?_) fun W hW => ?_
  · simp [erase_insert (notMem_mono (mem_powerset.1 hU) hD), mem_powerset.1 hU]
  · exact insert_erase (mem_filter.1 hW).2.1
  · exact erase_insert (notMem_mono (mem_powerset.1 hU) hD)
  · rw [card_erase_add_one (mem_filter.1 hW).2.1]

/-- One hidden vector for each set `W`: the vector of `x` has the weight `α |W|` on the sets inside `x`. -/
def inside (N m : ℕ) (α : ℕ → ℝ) : Matrix (Finset (Fin N)) (Sets N m) ℝ := of fun W x => if W ⊆ x.1 then α #W else 0

/-- The part of `h` reads the sets that hold `h` and absent parties alone. -/
def rest (α c : ℕ → ℝ) (S : Sets N T) (h : Fin N) (W : Finset (Fin N)) : ℝ :=
  if h ∈ W ∧ W.erase h ⊆ S.1ᶜ then c (#W - 1) / α #W else 0

theorem inside_rest (hm : m = N - T + 1) {α c : ℕ → ℝ} (hα : ∀ k, α (k + 1) ≠ 0)
    (hc : ∀ s < m, ∑ u ∈ range (s + 1), s.choose u * c u = 1 / (m - s)) (S : Sets N T) {h : Fin N} (hh : h ∈ S.1) :
    (inside N m α)ᵀ *ᵥ rest α c S h = even S h := by
  funext x
  by_cases hx : h ∈ x.1
  · have e (W : Finset (Fin N)) : inside N m α W x * rest α c S h W =
        if h ∈ W ∧ W.erase h ⊆ x.1 \ S.1 then c (#W - 1) else 0 := by
      by_cases hW : h ∈ W
      · have iff : W.erase h ⊆ x.1 \ S.1 ↔ W ⊆ x.1 ∧ W.erase h ⊆ S.1ᶜ := by
          simp only [subset_iff, mem_erase, mem_sdiff, mem_compl]
          grind
        have ne : α #W ≠ 0 := card_erase_add_one hW ▸ hα _
        simp only [inside, rest, of_apply, hW, iff, true_and]
        by_cases a : W ⊆ x.1 <;> by_cases b : W.erase h ⊆ S.1ᶜ <;> simp [a, b, mul_div_cancel₀ _ ne]
      · simp [rest, hW]
    have cd := card_sdiff_add_card_inter x.1 S.1
    have := meet_pos hm S x
    rw [x.2, inter_comm] at cd
    simp only [mulVec, dotProduct, transpose_apply, e]
    rw [arcs (by simp [hh]) fun k => c (k - 1)]
    simp only [add_tsub_cancel_right]
    have cd' : (#(x.1 \ S.1) : ℝ) + #(S.1 ∩ x.1) = m := by exact_mod_cast cd
    rw [hc _ (by omega), even, if_pos hx, ← cd', add_sub_cancel_left]
  · simp only [mulVec, dotProduct, transpose_apply, even, if_neg hx]
    refine sum_eq_zero fun W _ => ?_
    by_cases hW : h ∈ W
    · simp [inside, mt (fun a : W ⊆ x.1 => a hW) hx]
    · simp [rest, hW]

theorem inside_diag (α : ℕ → ℝ) (x : Sets N m) :
    ((inside N m α)ᵀ * inside N m α) x x = ∑ k ∈ range (m + 1), m.choose k * α k ^ 2 := by
  have := sum_powerset_apply_card (fun k => α k ^ 2) (x := x.1)
  simp only [x.2, nsmul_eq_mul] at this
  rw [← this, ← filter_subset_univ, sum_filter, mul_apply]
  refine sum_congr rfl fun W _ => ?_
  simp only [inside, transpose_apply, of_apply]
  split_ifs <;> simp [sq]

theorem rest_norm (hm : m = N - T + 1) (α c : ℕ → ℝ) (S : Sets N T) {h : Fin N} (hh : h ∈ S.1) :
    rest α c S h ⬝ᵥ rest α c S h = ∑ u ∈ range m, (m - 1).choose u * (c u / α (u + 1)) ^ 2 := by
  have := arcs (h := h) (D := S.1ᶜ) (by simp [hh]) fun k => (c (k - 1) / α k) ^ 2
  rw [card_compl, S.2, Fintype.card_fin, ← hm, show N - T = m - 1 by omega] at this
  simp only [add_tsub_cancel_right] at this
  rw [← this]
  exact sum_congr rfl fun W _ => by unfold rest; split_ifs <;> simp [sq]

/-- The even split with this Gram matrix is a design at all sizes. -/
theorem inside_design (hm : m = N - T + 1) {α c : ℕ → ℝ} (hα : ∀ k, α (k + 1) ≠ 0)
    (hc : ∀ s < m, ∑ u ∈ range (s + 1), s.choose u * c u = 1 / (m - s)) {a F : ℝ} {d : ℕ}
    (ha : ∑ k ∈ range (m + 1), m.choose k * α k ^ 2 ≤ a) (hF : ∑ u ∈ range m, (m - 1).choose u * (c u / α (u + 1)) ^ 2 ≤ F)
    (hd : N.choose m ≤ d + (N - 1).choose m) :
    ∃ (Φ : Fin N → Submodule ℝ (Sets N m → ℝ)) (p : Sets N T → Fin N → Sets N m → ℝ) (Γ G : Matrix (Sets N m) (Sets N m) ℝ),
      (∀ h, ∀ f ∈ Φ h, ∀ x, h ∉ x.1 → f x = 0) ∧
      (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) ∧
      Γ.PosSemidef ∧ (∀ x, Γ x x ≤ a) ∧ Γ * G * Γ = Γ ∧
      (∀ h, finrank ℝ (Φ h) ≤ d) ∧ ∀ S, ∀ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h ≤ F := by
  obtain ⟨G, hG⟩ := exists_inverse ((inside N m α)ᵀ * inside N m α)
  refine ⟨fun h => vanish {x | h ∈ x.1}, even, _, G, fun h f hf x hx => hf x (by simpa using hx),
    fun S => ⟨fun h hh => ⟨fun x hx => if_neg (by simpa using hx), ?_⟩, funext fun x => ?_⟩,
    posSemidef_conjTranspose_mul_self _, fun x => (inside_diag α x).trans_le ha, hG,
    fun h => (finrank_vanish _).trans ?_, fun S h hh => ?_⟩
  · exact inside_rest hm hα hc S hh ▸ range_gram _ _
  · rw [Finset.sum_apply]; exact sum_even hm S x
  · have := card_holds (m := m) h
    omega
  · rw [← inside_rest hm hα hc S hh]
    exact (form_le hG _).trans ((rest_norm hm α c S hh).trans_le hF)

/-- The weights at `m = 9`. -/
def weight : ℕ → ℝ
  | 0 => 0 | 1 => 0.1536 | 2 => 0.0646 | 3 => 0.0382 | 4 => 0.029 | 5 => 0.0274 | 6 => 0.0321 | 7 => 0.0472 | 8 => 0.0913
  | 9 => 0.2661 | _ => 1

theorem scaled (l : ℝ) (hl : 0 < l) :
    ∃ (Φ : Fin 25 → Submodule ℝ (Sets 25 9 → ℝ)) (p : Sets 25 17 → Fin 25 → Sets 25 9 → ℝ)
      (Γ G : Matrix (Sets 25 9) (Sets 25 9) ℝ), (∀ h, ∀ f ∈ Φ h, ∀ x, h ∉ x.1 → f x = 0) ∧
      (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) ∧
      Γ.PosSemidef ∧ (∀ x, Γ x x ≤ l ^ 2) ∧ Γ * G * Γ = Γ ∧
      (∀ h, finrank ℝ (Φ h) ≤ 735471) ∧ ∀ S, ∀ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h ≤ 2.47 / l ^ 2 := by
  refine inside_design (N := 25) (T := 17) (m := 9) (α := fun k => l * weight k) (c := fun u => 1 / (9 * Nat.choose 8 u)) rfl
    (fun k => mul_ne_zero hl.ne' ?_) (fun s hs => ?_) ?_ ?_ (by rw [choose_all, choose_less])
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => norm_num [weight]
    | k + 9 => exact one_ne_zero
  · interval_cases s <;> norm_num [sum_range_succ, Nat.choose]
  · norm_num [sum_range_succ, Nat.choose, weight]
    nlinarith [sq_nonneg l]
  · norm_num [sum_range_succ, Nat.choose, weight]
    field_simp
    norm_num

theorem mean_le (hT : 1 ≤ T) (hN : T ≤ N) {f : Sets N T → Fin N → ℝ} {F : ℝ} (h : ∀ S, ∀ i ∈ S.1, f S i ≤ F) :
    ⨆ S : Sets N T, (∑ i ∈ S.1, f S i) / T ≤ F := by
  have := sets_nonempty hN
  refine ciSup_le fun S => ?_
  rw [div_le_iff₀ (by exact_mod_cast hT)]
  refine (sum_le_sum (h S)).trans_eq ?_
  rw [sum_const, S.2, nsmul_eq_mul, mul_comm]

/-- **Witness.** At 17 of 25 a design meets every premise, with spaces of at most 735,471 dimensions and forms of at most
2.47. -/
theorem design_met : ∃ (Φ : Fin 25 → Submodule ℝ (Sets 25 9 → ℝ)) (p : Sets 25 17 → Fin 25 → Sets 25 9 → ℝ)
    (Γ G : Matrix (Sets 25 9) (Sets 25 9) ℝ), (∀ h, ∀ f ∈ Φ h, ∀ x, h ∉ x.1 → f x = 0) ∧
    (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) ∧
    Γ.PosSemidef ∧ (∀ x, Γ x x ≤ 1) ∧ Γ * G * Γ = Γ ∧
    (∀ h, finrank ℝ (Φ h) ≤ 735471) ∧ ∀ S, ∀ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h ≤ 2.47 := by
  simpa only [one_pow, div_one] using scaled 1 one_pos

/-- **Witness.** At 17 of 25 some sharing hides its key and has a factor of at most 2.47, on at most 735,471 vectors for a
party. For it the bound on hidden vectors reads at least 32. -/
theorem short : ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets 25 9)) 25 17, 0 < s.hidden ∧
    (∀ h, finrank ℝ (s.span h) ≤ 735471) ∧ s.factor ≤ 2.47 ∧ 32 ≤ ((25 + 1) / (9 + 1) : ℝ) ^ (9 / s.factor) := by
  obtain ⟨Φ, p, Γ, G, h1, h2, h3, h4, h5, h6, h7⟩ := design_met
  obtain ⟨s, a, b, -, c⟩ := design 25 17 9 Φ p Γ G (by norm_num) (by norm_num) rfl h1 h2 h3 h4 h5
  have hF := c.trans (mean_le (by norm_num) (by norm_num) h7)
  have h0 := one_pos.trans_le a
  have one := (vectors ℝ _ 25 17 9 s (by norm_num) (by norm_num) rfl h0).1
  refine ⟨s, h0, fun h => (Submodule.finrank_mono (s.span_le h)).trans ((b h).trans (h6 h)), hF, ?_⟩
  have e : (40 : ℕ) * ((11 : ℕ) : ℝ)⁻¹ ≤ 9 / s.factor := by
    rw [le_div_iff₀ (by linarith)]; norm_num; linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) e)
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact (Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 (by rw [Real.rpow_natCast]; norm_num)

/-- **Control.** With a diagonal of up to 4, all other premises hold at 17 of 25, and no sharing has the factor. -/
theorem control_diagonal : ∃ (Φ : Fin 25 → Submodule ℝ (Sets 25 9 → ℝ)) (p : Sets 25 17 → Fin 25 → Sets 25 9 → ℝ)
    (Γ G : Matrix (Sets 25 9) (Sets 25 9) ℝ), (∀ h, ∀ f ∈ Φ h, ∀ x, h ∉ x.1 → f x = 0) ∧
    (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) ∧
    Γ.PosSemidef ∧ (∀ x, Γ x x ≤ 4) ∧ Γ * G * Γ = Γ ∧ ∀ s : Sharing ℝ (EuclideanSpace ℝ (Sets 25 9)) 25 17, 0 < s.hidden →
      ⨆ S : Sets 25 17, (∑ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h) / (17 : ℕ) < s.factor := by
  obtain ⟨Φ, p, Γ, G, h1, h2, h3, h4, h5, -, h7⟩ := scaled 2 two_pos
  exact ⟨Φ, p, Γ, G, h1, h2, h3, fun x => (h4 x).trans (by norm_num), h5, fun s h0 =>
    (mean_le (by norm_num) (by norm_num) h7).trans_lt
      (lt_of_lt_of_le (by norm_num) (vectors ℝ _ 25 17 9 s (by norm_num) (by norm_num) rfl h0).1)⟩

/-- **Control.** With functions that need not vanish where `h ∉ x`, constants meet all other premises, and for `T ≥ 2` no
sharing has the factor. -/
theorem control_vanish (hT : 2 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) :
    ∃ (Φ : Fin N → Submodule ℝ (Sets N m → ℝ)) (p : Sets N T → Fin N → Sets N m → ℝ) (Γ G : Matrix (Sets N m) (Sets N m) ℝ),
    (∀ S, (∀ h ∈ S.1, p S h ∈ Φ h ∧ ∃ w, Γ *ᵥ w = p S h) ∧ ∑ h ∈ S.1, p S h = 1) ∧
    Γ.PosSemidef ∧ (∀ x, Γ x x ≤ 1) ∧ Γ * G * Γ = Γ ∧ ∀ s : Sharing ℝ (EuclideanSpace ℝ (Sets N m)) N T, 0 < s.hidden →
      ⨆ S : Sets N T, (∑ h ∈ S.1, p S h ⬝ᵥ G *ᵥ p S h) / T < s.factor := by
  obtain ⟨x⟩ := sets_nonempty (N := N) (k := m) (by omega)
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨fun _ => ⊤, fun _ _ _ => 1 / T, vecMulVec 1 (star 1), Matrix.single x x 1,
    fun S => ⟨fun h _ => ⟨trivial, Pi.single x (1 / T), ?_⟩, ?_⟩, posSemidef_vecMulVec_self_star _, by simp [vecMulVec_apply],
    ?_, fun s h0 => (mean_le (F := 1 / T * (1 / T)) (by omega) hN fun S i _ => ?_).trans_lt
      (lt_of_lt_of_le ?_ (vectors ℝ _ N T m s (by omega) hN hm h0).1)⟩
  · ext y; simp
  · ext y; simp [S.2]; field_simp
  · ext y z; simp [mul_apply, vecMulVec_apply, Matrix.single, ite_and]
  · simp [dotProduct, mulVec, Matrix.single, ite_and]
  · rw [div_mul_div_comm, div_lt_one (by positivity)]; nlinarith

/-- **Witness.** Shamir's sharing over the reals hides its key on one vector for each party, at all sizes. -/
theorem shamir (hT : 1 ≤ T) (hN : T ≤ N) : ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets N (N - T + 1))) N T,
    0 < s.hidden ∧ ∀ h, finrank ℝ (s.span h) ≤ 1 := by
  let a : Fin N → ℝ := fun j => j + 1
  have inj : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  let φ (h : Fin N) (x : Sets N (N - T + 1)) : ℝ := (Lagrange.nodal x.1ᶜ a).eval (a h) / (Lagrange.nodal x.1ᶜ a).eval 0
  obtain ⟨s, h1, h2, -⟩ := design N T _ (fun h => ℝ ∙ φ h) (fun S h => (Lagrange.basis S.1 a h).eval 0 • φ h) 1 1 hT hN rfl
    (fun h f hf x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
      simp [φ, Lagrange.eval_nodal_at_node (mem_compl.2 hx)])
    (fun S => ⟨fun h _ => ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), _, one_mulVec _⟩, funext fun x => by
      have ne : (Lagrange.nodal x.1ᶜ a).eval 0 ≠ 0 :=
        Lagrange.eval_nodal_not_at_node fun i _ => by positivity
      have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := S.1) (f := Lagrange.nodal x.1ᶜ a) inj.injOn (by
        rw [Lagrange.degree_nodal, card_compl, x.2, S.2, Fintype.card_fin]
        exact_mod_cast (by omega : N - (N - T + 1) < T)))
      simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, Pi.one_apply, ← mul_div_assoc, ← sum_div]
      rw [div_eq_one_iff_eq ne, e]
      exact sum_congr rfl fun h _ => mul_comm _ _⟩)
    PosSemidef.one (by simp) (by simp)
  exact ⟨s, one_pos.trans_le h1, fun h => (Submodule.finrank_mono (s.span_le h)).trans
    ((h2 h).trans ((finrank_span_le_card _).trans (by simp)))⟩

/-- **Control.** If the key need not be hidden, one dimension serves 17 of 25 with parts of squared length 1/289 of the
key's, and the bound on hidden vectors fails for this ratio. -/
theorem control_hidden : ∃ s : Sharing ℝ ℝ 25 17, ‖s.key‖ = 1 ∧ s.longest = 1 / 289 ∧
    (finrank ℝ ℝ : ℝ) < ((25 + 1) / (9 + 1) : ℝ) ^ (9 / (s.longest / ‖s.key‖ ^ 2)) := by
  let s : Sharing ℝ ℝ 25 17 := ⟨1, fun _ => ⊤, fun _ _ => 1 / 17, fun _ _ _ => trivial, fun S => by rw [sum_const, S.2]; norm_num⟩
  have := sets_nonempty (N := 25) (k := 17) (by norm_num)
  have e : s.longest = 1 / 289 :=
    (iSup_congr fun S => by simp only [s]; rw [sum_const, S.2]; norm_num).trans ciSup_const
  refine ⟨s, norm_one, e, ?_⟩
  rw [finrank_self, Nat.cast_one, e]
  exact Real.one_lt_rpow (by norm_num) (by norm_num [s])

end LowerBounds.FewVectors.Witness
