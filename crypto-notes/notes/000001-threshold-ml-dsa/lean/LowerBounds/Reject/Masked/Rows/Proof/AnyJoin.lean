import LowerBounds.Reject.Masked.Rows.Proof.AnyLate
import LowerBounds.Reject.Masked.Counts.Proof.Join
import LowerBounds.Reject.Masked.Counts.Proof.Raise
/-! # From a chain to a count, and the first level on the best sharing -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Cell
open Real Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.Cells
open scoped ENNReal InnerProductSpace

variable {T N M L : ℕ} {D : Type} [MeasurableSpace D] {a : Fin M → ℝ} {ψ : Sets N (T - 1) → Fin M → ℝ} {S : Sets N T}
  {P : Model T 11 256 M D}

theorem eq_erase {J : Sets N (T - 1)} {h : Fin T} (e : miss S J = {h}) : J.1 = S.1.erase (S.1.orderEmbOfFin S.2 h) := by
  refine (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), S.2, J.2])).symm
  obtain ⟨h1, h2⟩ := mem_erase.1 hx
  obtain ⟨i, rfl⟩ : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [range_orderEmbOfFin]; exact h2
  by_contra hn
  have : i ∈ miss S J := by simpa [miss] using hn
  rw [e, mem_singleton] at this
  exact h1 (by rw [this])

theorem card_overlap {J J' : Sets N (T - 1)} {h h' : Fin T} (e : miss S J = {h}) (e' : miss S J' = {h'}) (hne : h ≠ h') :
    #(J.1 ∩ J'.1) = T - 2 := by
  have : J.1 ∩ J'.1 = (S.1.erase (S.1.orderEmbOfFin S.2 h)).erase (S.1.orderEmbOfFin S.2 h') := by
    rw [eq_erase e, eq_erase e']; ext i; simp only [mem_inter, mem_erase]; tauto
  rw [this, card_erase_of_mem (mem_erase.2 ⟨fun e => hne ((S.1.orderEmbOfFin S.2).injective e).symm, orderEmbOfFin_mem _ _ _⟩),
    card_erase_of_mem (orderEmbOfFin_mem _ _ _), S.2]
  rfl

/-- Raise the later pads until the value is `v`, or take the first level alone. The fact `Q` on the vectors of the first
level is passed on. -/
theorem carried {C v : ℝ} {c : ℝ≥0∞} (hC : Carries L C v a ψ S) (hS : Signs a ψ 6.3 1.41 S P) (Q : (Fin T → Fin M → ℝ) → Prop)
    (hQ : ∀ e : Fin T → Sets N (T - 1), (∀ h, miss S (e h) = {h}) → Q fun h => ψ (e h))
    (hl : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) Ξ, X.Ok P.key → (∀ J, 0 < X.pad J) →
      (∀ h, X.pad (X.first h) = 1 / 200) → crowd X ≤ C → X.Shift Ξ → value Ξ = v → KeyFree P X.miss X.lack (1 / 2 ^ 64) →
      (Q fun h => X.lack (X.first h)) → P.pass ≤ c)
    (hh : ∀ (X : Chain T M 0 (Fin T)) Ξ, X.Ok P.key → (∀ h, X.pad (X.first h) = 1 / 200) → X.Shift Ξ → v ≤ value Ξ →
      KeyFree P X.miss X.lack (1 / 2 ^ 64) → (Q fun h => X.lack (X.first h)) → P.pass ≤ c) : P.pass ≤ c := by
  obtain ⟨ι, _, _, e, X, hX, hm, hk, hp, hf, hc, hv⟩ := hC
  obtain ⟨-, rfl, -, -, hK⟩ := hS
  have hKX : KeyFree P X.miss X.lack (1 / 2 ^ 64) := fun J => by rw [hm, hk]; exact hK (e J)
  have hq : Q fun h => X.lack (X.first h) := by
    simp only [hk]; exact hQ _ fun h => (hm _).symm.trans (hX.2.2.2.1 h)
  obtain ⟨Ξ, hΞ, -⟩ := shiftExists_holds T M L ι X _ hX (Or.inl hp)
  rcases lt_or_ge (one X Ξ) v with hlt | hge
  · obtain ⟨t, Ξ', ht, hΞ', hval⟩ := raise_of shiftExists_holds T M L ι X _ Ξ v hX hp hΞ hlt (hv Ξ hΞ)
    refine hl ι (raise X t) Ξ' (raise_ok hX ht hp) (fun J => (hp J).trans_le (raise_pad ht hp J)) (fun h => ?_)
      ((crowd_raise ht hp).trans hc) hΞ' hval hKX hq
    show (if X.level (X.first h) = 0 then X.pad (X.first h) else _) = _
    rw [if_pos ((hX.2.2.2.2 _).2 ⟨h, rfl⟩), hf]
  · obtain ⟨Ξ₀, hΞ₀, -⟩ := shiftExists_holds T M 0 (Fin T) (Counts.head X) _ (Dual.head_ok hX) (Or.inl fun h => hp _)
    exact hh _ Ξ₀ (Dual.head_ok hX) hf hΞ₀ ((headValue_holds T M L ι X _ Ξ Ξ₀ hX hΞ hΞ₀).2 ▸ hge) (fun h => hKX _) hq

/-- The count on the best sharing from the first level alone, with no pads. -/
theorem best_head {lo hi : ℝ} (hN : Near T N lo hi) (hT : 0 < T) (hψ : Sharing a ψ) (hB : Best ψ) (hS : Signs a ψ 6.3 1.41 S P)
    {c : ℝ≥0∞} (q v inv ς : ℝ) (n : 0 ≤ lo ∧ hi < 1 ∧ hi ≤ q * (1 + (T - 1) * hi) ∧ q * (T - 1) ≤ 1 ∧ v * (1 - lo) ≤ 1 - q ∧
      0 ≤ v ∧ 1 / inv ≤ 1 - hi ∧ 1 ≤ ς * (T * (1 - q)) ∧ q < 1)
    (h : ∀ (X : Chain T M 0 (Fin T)) Ξ, X.Ok P.key → X.Shift Ξ → KeyFree P X.miss X.lack (1 / 2 ^ 64) → v ≤ value Ξ →
      X.Gap (1 / inv) → X.Peak Ξ ς → P.pass ≤ c) : P.pass ≤ c := by
  obtain ⟨γ, g1, g2, hγ⟩ := hN M ψ hB
  obtain ⟨-, hk, -, -, hK⟩ := hS
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := n
  let e : Fin T → Sets N (T - 1) := fun h =>
    ⟨S.1.erase (S.1.orderEmbOfFin S.2 h), by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), S.2]⟩
  have he : ∀ h, miss S (e h) = {h} := fun h => by ext i; simp [miss, e, orderEmbOfFin_mem]
  let X : Chain T M 0 (Fin T) := ⟨fun h => miss S (e h), fun h => ψ (e h), fun _ h => h, fun _ => 0, id, fun _ => 0⟩
  have hX : X.Ok P.key :=
    ⟨fun h => ⟨by simp [X, he], fun i hi j hj => by
        have e1 : i = h := by simpa [X, he] using hi
        have e2 : j = h := by simpa [X, he] using hj
        rw [e1, e2], hk ▸ (hψ _).1, (hψ _).2, le_rfl⟩, Fin.val_injective, fun _ _ _ _ _ h => h, he,
      fun J => ⟨fun _ => ⟨J, rfl⟩, fun _ => rfl⟩⟩
  have hG : ∀ i j, X.lack (X.first i) ⬝ᵥ X.lack (X.first j) = if i = j then 1 else γ := fun i j => by
    split_ifs with h
    · subst h; exact hB.1 _
    · exact hγ _ _ (card_overlap (he i) (he j) h)
  have g0 := n1.trans g1
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have gap := gap_even g0 (fun _ => rfl) hG
  obtain ⟨Ξ, hΞ, -⟩ := shiftExists_holds T M 0 _ X _ hX (Or.inr ⟨rfl, _, by linarith, gap⟩)
  obtain ⟨h1, h2⟩ := one_even hT hX hΞ g0 (by linarith) (fun _ => rfl) hG
  rw [one_eq_value hΞ] at h1
  have hq : γ / (1 + (T - 1) * γ) ≤ q := by
    rw [div_le_iff₀ (by nlinarith [mul_nonneg (sub_nonneg.2 hT') g0])]
    nlinarith [mul_nonneg (sub_nonneg.2 n4) (sub_nonneg.2 g2)]
  refine h X Ξ hX hΞ (fun h => hK _) ?_ (fun c => le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (gap c))
    fun c => (h2 c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
  · rw [h1, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg n6 (sub_nonneg.2 g1)]
  · have p1 : 0 < T * (1 - q) := mul_pos (by linarith) (by linarith)
    exact (one_div_le_one_div_of_le p1 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))).trans ((div_le_iff₀ p1).2 n8)

/-- The first level with equal products `γ` and equal pads `μ`. Put `y = γ / (1 + μ)`. -/
theorem padded_even {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} (hT : 0 < T)
    (hX : X.Ok a) (hΞ : X.Shift Ξ) {μ γ y : ℝ} (hμ : 0 ≤ μ) (hf : ∀ h, X.pad (X.first h) = μ) (hy : γ = y * (1 + μ))
    (y0 : 0 ≤ y) (y1 : y < 1) (hG : ∀ i j, X.lack (X.first i) ⬝ᵥ X.lack (X.first j) = if i = j then 1 else γ) :
    X.Gap (1 - y) ∧ one X Ξ = (1 - y / (1 + (T - 1) * y)) / (1 - y) / (1 + μ) ∧
      ∀ ς, 1 ≤ ς * (T * (1 - y / (1 + (T - 1) * y))) → X.Peak Ξ ς := by
  have m0 : 0 < 1 + μ := by linarith
  have s0 : 0 < √(1 + μ) := sqrt_pos.2 m0
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have g : ∀ i j, ⟪X.padded (X.first i), X.padded (X.first j)⟫_ℝ = (1 + μ) * if i = j then 1 else y := fun i j => by
    rw [Dual.inner_padded (by rw [hf]; exact hμ), hG, hf]
    simp only [(Dual.first_injective hX).eq_iff]
    split_ifs
    · ring
    · rw [hy]; ring
  have g' : ∀ i j, ⟪(√(1 + μ))⁻¹ • X.padded (X.first i), (√(1 + μ))⁻¹ • X.padded (X.first j)⟫_ℝ = if i = j then 1 else y :=
    fun i j => by
      rw [real_inner_smul_left, real_inner_smul_right, g, ← mul_assoc, ← mul_assoc, ← mul_inv, mul_self_sqrt m0.le,
        inv_mul_cancel₀ m0.ne', one_mul]
  have d : ∀ i j, ⟪(√(1 + μ))⁻¹ • X.padded (X.first i), √(1 + μ) • (X.fresh 0).starProjection (Ξ j)⟫_ℝ =
      if i = j then 1 else 0 := fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ s0.ne', one_mul, inner_first hX hΞ]
  have sp : ∀ j, √(1 + μ) • (X.fresh 0).starProjection (Ξ j) ∈
      Submodule.span ℝ (Set.range fun i => (√(1 + μ))⁻¹ • X.padded (X.first i)) := fun j => by
    refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ (Dual.proj_mem hX (Ξ j)))
    rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem _ √(1 + μ) (Submodule.subset_span (R := ℝ)
      (s := Set.range fun i => (√(1 + μ))⁻¹ • X.padded (X.first i)) ⟨i, rfl⟩)
    rwa [smul_inv_smul₀ s0.ne'] at this
  have h2 : 0 < 1 + (T - 1 : ℝ) * y := by nlinarith [mul_nonneg (sub_nonneg.2 hT') y0]
  have e : ∀ j, ‖(X.fresh 0).starProjection (Ξ j)‖ ^ 2 = (1 - y / (1 + (T - 1) * y)) / (1 - y) / (1 + μ) := fun j => by
    have := Dual.norm_even d y1 (by simpa using h2) g' (sp j)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt m0.le, Fintype.card_fin] at this
    rw [← this, mul_div_cancel_left₀ _ m0.ne']
  refine ⟨fun c => ?_, by simp only [one, value, e]; simp [hT.ne'], fun ς hς c => ?_⟩
  · have := Dual.gap_even y0 g' fun i => √(1 + μ) * c i
    simp only [smul_smul, mul_right_comm _ (c _), mul_inv_cancel₀ s0.ne', one_mul, mul_pow, sq_sqrt m0.le] at this
    simpa only [← real_inner_self_eq_norm_sq (X.padded _), g, if_true, mul_one, mul_comm (c _ ^ 2)] using this
  · have := Dual.peak_even d y0 g' sp c
    simp only [smul_comm (c _) √(1 + μ), ← smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt m0.le] at this
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have p := mul_pos (sub_pos.2 y1) m0
    refine le_of_mul_le_mul_left ?_ p
    generalize 1 - y / (1 + (T - 1 : ℝ) * y) = w at hς ⊢
    have q : (1 - y) * (1 + μ) * (ς * (T * (w / (1 - y) / (1 + μ))) * ∑ h, c h ^ 2) = ς * (T * w) * ∑ h, c h ^ 2 := by
      have := (sub_pos.2 y1).ne'
      field_simp
    rw [q, mul_assoc]
    exact this.trans (le_mul_of_one_le_left (by positivity) hς)

end LowerBounds.Reject.Masked.Rows.Cell
