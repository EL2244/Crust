import NistP.Formulas.LowerBound.TopForms

/-!
# The descent for a fixed `a`

Two multiplications from the values of weight at most four are `Flat` or `Deep`. A third gives, of the targets, at most `X'`
(`not_high_three`), and after it a fourth gives none of the others (`not_high_four`). The results are in
`NistP.Formulas.LowerBound.FixedASeven`.
-/
namespace NistP.LowerBound.TopForms

open Polynomial

variable {K : Type*} [Field K]

theorem top_add {f g : (S K)[X]} (h : g.natDegree < f.natDegree) :
    (f + g).natDegree = f.natDegree ∧ (f + g).leadingCoeff = f.leadingCoeff := by
  have e := natDegree_add_eq_left_of_natDegree_lt h
  exact ⟨e, by rw [leadingCoeff, e, coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero, coeff_natDegree]⟩

theorem top_smul {c : K} (hc : c ≠ 0) (f : (S K)[X]) :
    (c • f).natDegree = f.natDegree ∧ (c • f).leadingCoeff = c • f.leadingCoeff := by
  have e : (c • f).natDegree = f.natDegree := natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero hc)
  exact ⟨e, by rw [leadingCoeff, e, coeff_smul, coeff_natDegree]⟩

theorem Mono.smul {s : S K} (h : Mono (ρ s)) (c : K) : Mono (ρ (c • s)) := ρ_smul c s ▸ (Mono.C c).mul h

theorem mono_coeff {y : (S K)[X]} (h : Mono (ρ y.leadingCoeff)) {d : ℕ} (hd : y.natDegree ≤ d) :
    Mono (ρ (y.coeff d)) := by
  simpa using mono_mul h (g := 1) (by simpa using Mono.C (1 : K)) (d := d) (by simpa using hd)

theorem _root_.NistP.LowerBound.Reach.mem_subalgebra {A : Type*} [CommRing A] [Algebra K A] {B : Subalgebra K A}
    {V₀ W : Submodule K A} {k : ℕ} (h : Reach V₀ k W) (h₀ : ∀ y ∈ V₀, y ∈ B) : ∀ y ∈ W, y ∈ B := by
  induction h with
  | base => exact h₀
  | step _ hf hg ih =>
    intro y hy
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hy
    exact add_mem (B.smul_mem (mul_mem (ih _ hf) (ih _ hg)) c) (ih v hv)

theorem _root_.NistP.LowerBound.Reach.split {A : Type*} [CommRing A] [Algebra K A] {V₀ V : Submodule K A}
    {i k : ℕ} (h : Reach V₀ (i + k) V) : ∃ W, Reach V₀ i W ∧ Reach W k V := by
  induction k generalizing V with
  | zero => exact ⟨V, h, .base⟩
  | succ k ih =>
    obtain ⟨U, f, g, hU, hf, hg, rfl⟩ := Reach.succ_inv (k := i + k) h
    obtain ⟨W, h₁, h₂⟩ := ih hU
    exact ⟨W, h₁, h₂.step hf hg⟩

theorem _root_.NistP.LowerBound.Reach.trans {A : Type*} [CommRing A] [Algebra K A] {V₀ V W : Submodule K A}
    {i k : ℕ} (h : Reach V₀ i V) (h' : Reach V k W) : Reach V₀ (i + k) W := by
  induction h' with
  | base => exact h
  | step _ hf hg ih => exact ih.step hf hg

theorem reach_im {k : ℕ} {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) k W) :
    ∀ y ∈ W, y ∈ Im K := h.mem_subalgebra fun _ hy => hy.1

/-- Both products are products of free values. -/
def Flat (W : Submodule K (S K)[X]) : Prop :=
  ∃ f₁ ∈ Low K, ∃ g₁ ∈ Low K, ∃ f₂ ∈ Low K, ∃ g₂ ∈ Low K,
    ∀ y ∈ W, ∃ α β : K, ∃ l ∈ Low K, y = α • (f₁ * g₁) + β • (f₂ * g₂) + l

/-- The second product `q` has the first, `p`, in a factor. -/
structure Deep (W : Submodule K (S K)[X]) (p q : (S K)[X]) : Prop where
  quad : p ∈ Quad K
  im : q ∈ Im K
  mono_p : Mono (ρ p.leadingCoeff)
  mono_q : Mono (ρ q.leadingCoeff)
  five : 5 ≤ p.natDegree
  lt : p.natDegree < q.natDegree
  le : q.natDegree ≤ p.natDegree + 4 ∨ q.natDegree = 2 * p.natDegree
  form : ∃ κ : K, ∃ A ∈ Low K, ∃ B ∈ Quad K, q = κ • p ^ 2 + p * A + B
  mem : ∀ y ∈ W, ∃ α β : K, ∃ l ∈ Low K, y = α • p + β • q + l

theorem first_level {p l : (S K)[X]} (hp : 5 ≤ p.natDegree) (mp : Mono (ρ p.leadingCoeff)) (hl : l ∈ Low K)
    (α : K) : Mono (ρ (α • p + l).leadingCoeff) ∧
      (α • p + l ∈ Low K ∨ (α • p + l).natDegree = p.natDegree) := by
  by_cases hα : α = 0
  · rw [hα, zero_smul, zero_add]; exact ⟨Low.mono hl, .inl hl⟩
  · obtain ⟨e, e'⟩ := top_smul hα p
    obtain ⟨d, d'⟩ := top_add (f := α • p) (g := l) (by have := hl.2; omega)
    exact ⟨by rw [d', e']; exact mp.smul α, .inr (d.trans e)⟩

theorem flat_or_deep {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) 2 W) : Flat W ∨ ∃ p q, Deep W p q := by
  obtain ⟨W₁, f₂, g₂, h₁, hf₂, hg₂, rfl⟩ := h.succ_inv
  have im₁ := reach_im h₁
  clear h
  obtain ⟨W₀, f₁, g₁, h₀, hf₁, hg₁, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  have ms := fun V w x => mem_step (K := K) (A := (S K)[X]) (V := V) (w := w) (x := x)
  have mem : ∀ y ∈ Low K ⊔ Submodule.span K {f₁ * g₁} ⊔ Submodule.span K {f₂ * g₂},
      ∃ α β : K, ∃ l ∈ Low K, y = α • (f₁ * g₁) + β • (f₂ * g₂) + l := fun y hy => by
    obtain ⟨β, v, hv, rfl⟩ := (ms _ _ _).1 hy
    obtain ⟨α, l, hl, rfl⟩ := (ms _ _ _).1 hv
    exact ⟨α, β, l, hl, by abel⟩
  by_cases low : f₂ ∈ Low K ∧ g₂ ∈ Low K
  · exact .inl ⟨f₁, hf₁, g₁, hg₁, f₂, low.1, g₂, low.2, mem⟩
  have five : 5 ≤ (f₁ * g₁).natDegree := by
    by_contra h5
    have : f₁ * g₁ ∈ Low K := ⟨mul_mem hf₁.1 hg₁.1, by omega⟩
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)] at hf₂ hg₂
    exact low ⟨hf₂, hg₂⟩
  have mp : Mono (ρ (f₁ * g₁).leadingCoeff) := by
    rw [leadingCoeff_mul, map_mul]; exact (Low.mono hf₁).mul (Low.mono hg₁)
  wlog hf : f₂ ∉ Low K generalizing f₂ g₂
  · rw [mul_comm f₂]
    exact this g₂ f₂ hg₂ hf₂ (by rwa [mul_comm g₂]) (fun h => low h.symm) fun h => low ⟨not_not.1 hf, h⟩
  by_cases g0 : g₂.natDegree = 0
  · refine .inl ⟨f₁, hf₁, g₁, hg₁, 0, zero_mem _, 0, zero_mem _, fun y hy => ?_⟩
    obtain ⟨s, hs⟩ := (good (im₁ _ hg₂)).2.2
    have : f₂ * g₂ ∈ Low K ⊔ Submodule.span K {f₁ * g₁} := by
      rw [eq_C_of_natDegree_eq_zero g0, hs, mul_comm f₂]
      convert Submodule.smul_mem _ s hf₂ using 1
      rw [Algebra.smul_def]; rfl
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)] at hy
    obtain ⟨α, l, hl, rfl⟩ := (ms _ _ _).1 hy
    exact ⟨α, 0, l, hl, by simp⟩
  obtain ⟨s, l, hl, rfl⟩ := (ms _ _ _).1 hf₂
  obtain ⟨t, m, hm, rfl⟩ := (ms _ _ _).1 hg₂
  obtain ⟨m₁, d₁⟩ := first_level five mp hl s
  obtain ⟨m₂, d₂⟩ := first_level five mp hm t
  replace d₁ := d₁.resolve_left hf
  have e := natDegree_mul (p := s • (f₁ * g₁) + l) (q := t • (f₁ * g₁) + m)
    (fun h0 => hf (h0 ▸ zero_mem _)) fun h0 => g0 (by rw [h0, natDegree_zero])
  refine .inr ⟨_, _, mul_mem_Quad hf₁ hg₁, mul_mem (im₁ _ hf₂) (im₁ _ hg₂), mp, ?_, five, by omega, ?_,
    ⟨s * t, s • m + t • l, add_mem ((Low K).smul_mem _ hm) ((Low K).smul_mem _ hl), l * m, mul_mem_Quad hl hm, ?_⟩,
    mem⟩
  · rw [leadingCoeff_mul, map_mul]; exact m₁.mul m₂
  · rcases d₂ with d₂ | d₂
    · have := d₂.2; omega
    · omega
  · simp only [Algebra.smul_def, map_mul]; ring

theorem Flat.quad {W : Submodule K (S K)[X]} (h : Flat W) : ∀ y ∈ W, y ∈ Quad K := fun y hy => by
  obtain ⟨f₁, hf₁, g₁, hg₁, f₂, hf₂, g₂, hg₂, h⟩ := h
  obtain ⟨α, β, l, hl, rfl⟩ := h y hy
  exact add_mem (add_mem ((Quad K).smul_mem _ (mul_mem_Quad hf₁ hg₁))
    ((Quad K).smul_mem _ (mul_mem_Quad hf₂ hg₂))) (Low.quad hl)

namespace Deep
variable {W : Submodule K (S K)[X]} {p q : (S K)[X]} (h : Deep W p q)
include h

theorem cases {y : (S K)[X]} (hy : y ∈ W) : Mono (ρ y.leadingCoeff) ∧
    ((∃ α : K, ∃ l ∈ Low K, y = α • p + l) ∧ (y ∈ Low K ∨ y.natDegree = p.natDegree) ∨
      y.natDegree = q.natDegree ∧ ∃ β : K, y.leadingCoeff = β • q.leadingCoeff) := by
  obtain ⟨α, β, l, hl, rfl⟩ := h.mem y hy
  obtain ⟨m₁, d₁⟩ := first_level h.five h.mono_p hl α
  by_cases hβ : β = 0
  · rw [hβ, zero_smul, add_zero]; exact ⟨m₁, .inl ⟨⟨α, l, hl, rfl⟩, d₁⟩⟩
  · obtain ⟨e, e'⟩ := top_smul hβ q
    have := h.five
    have := h.lt
    obtain ⟨d, d'⟩ := top_add (f := β • q) (g := α • p + l) (by
      rcases d₁ with d₁ | d₁
      · have := d₁.2; omega
      · omega)
    rw [show α • p + β • q + l = β • q + (α • p + l) by abel, d', e']
    exact ⟨h.mono_q.smul β, .inr ⟨d.trans e, β, rfl⟩⟩

/-- If the top of a third product cancels, the result is linear in the first product. -/
theorem cancel {f g w : (S K)[X]} (hf : f ∈ W) (hg : g ∈ W) (hw : w ∈ W)
    (hfg : f * g = 0 ∨ 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ (f * g).natDegree = f.natDegree + g.natDegree)
    (h8 : 8 ≤ (f * g + w).natDegree) (hlt : (f * g + w).natDegree < (f * g).natDegree) :
    8 < q.natDegree ∧ ∃ A ∈ Low K, ∃ B ∈ Quad K, f * g + w = p * A + B := by
  have dw : w.natDegree = (f * g).natDegree := by
    rw [← natDegree_sub_eq_right_of_natDegree_lt hlt, add_sub_cancel_left]
  have p8 := h.quad.1
  have p5 := h.five
  have dq : w.natDegree = q.natDegree := by
    rcases (h.cases hw).2 with ⟨-, d | d⟩ | d
    · have := d.2; omega
    · omega
    · exact d.1
  replace hfg := hfg.resolve_left fun h0 => by rw [h0, natDegree_zero] at hlt; omega
  obtain ⟨α, l, hl, rfl⟩ := ((h.cases hf).2.resolve_right fun d => by omega).1
  obtain ⟨α', l', hl', rfl⟩ := ((h.cases hg).2.resolve_right fun d => by omega).1
  obtain ⟨α₃, β₃, l₃, hl₃, rfl⟩ := h.mem w hw
  obtain ⟨κ, A, hA, B, hB, e⟩ := h.form
  have mA : α • l' + α' • l + β₃ • A + α₃ • 1 ∈ Low K := add_mem (add_mem (add_mem ((Low K).smul_mem _ hl')
    ((Low K).smul_mem _ hl)) ((Low K).smul_mem _ hA)) ((Low K).smul_mem _ one_mem_Low)
  have mB : l * l' + β₃ • B + l₃ ∈ Quad K :=
    add_mem (add_mem (mul_mem_Quad hl hl') ((Quad K).smul_mem _ hB)) (Low.quad hl₃)
  have key : (α • p + l) * (α' • p + l') + (α₃ • p + β₃ • q + l₃) = (α * α' + β₃ * κ) • p ^ 2
      + (p * (α • l' + α' • l + β₃ • A + α₃ • 1) + (l * l' + β₃ • B + l₃)) := by
    rw [e]; simp only [Algebra.smul_def, map_mul, map_add]; ring
  refine ⟨by omega, _, mA, _, mB, ?_⟩
  by_cases hc : α * α' + β₃ * κ = 0
  · rw [key, hc, zero_smul, zero_add]
  · have d₁ := (top_smul hc (p ^ 2)).1
    have d₂ := natDegree_add_le (p * (α • l' + α' • l + β₃ • A + α₃ • 1)) (l * l' + β₃ • B + l₃)
    have d₃ := natDegree_mul_le (p := p) (q := α • l' + α' • l + β₃ • A + α₃ • 1)
    have := mA.2
    have := mB.1
    rw [natDegree_pow] at d₁
    rw [key, (top_add (by omega)).1, d₁] at hlt
    have := h.le
    omega

end Deep

/-! ## The descent -/

/-- `X'` under `G`. -/
noncomputable def tX (a : K) : (S K)[X] := C (fX a) * X ^ 8

/-- A value whose top form is `L'`, `N'` or `N'²`. -/
def High (a : K) (F : (S K)[X]) : Prop :=
  (F.natDegree = 16 ∧ ∃ γ : K, γ ≠ 0 ∧ F.leadingCoeff = γ • fL' a) ∨
    (F.natDegree = 12 ∧ ∃ β : K, β ≠ 0 ∧ F.leadingCoeff = β • fN a) ∨
    (F.natDegree = 24 ∧ ∃ δ : K, δ ≠ 0 ∧ F.leadingCoeff = δ • fN a ^ 2)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a : K} (ha : a ≠ 0)
include h2 h3

theorem three_fN_sq {δ : K} (hδ : δ ≠ 0) : Three (ρ (δ • fN a ^ 2)) := by
  have e : ρ (fN a ^ 2) = C 2916 + C (-1944) * X ^ 2 + C 432 * X ^ 4 + C (-36) * X ^ 6 + C 1 * X ^ 8 := by
    rw [map_pow, ρ_fN]; simp only [map_neg, map_ofNat, map_one]; ring
  have := ne_zero_of_eq h2 h3 (c := 2916) 2 6 (by norm_num)
  have := ne_zero_of_eq h2 h3 (c := 1944) 3 5 (by norm_num)
  have := ne_zero_of_eq h2 h3 (c := 432) 4 3 (by norm_num)
  simp only [Three, ρ_smul, e]
  simp [coeff_X_pow, coeff_C, *]

theorem High.three {F : (S K)[X]} (h : High a F) : Three (ρ F.leadingCoeff) ∧ 12 ≤ F.natDegree := by
  rcases h with ⟨d, γ, hγ, e⟩ | ⟨d, β, hβ, e⟩ | ⟨d, δ, hδ, e⟩
  · exact ⟨e ▸ three_fL' h2 h3 hγ, by omega⟩
  · exact ⟨e ▸ three_fN h2 h3 hβ, by omega⟩
  · exact ⟨e ▸ three_fN_sq h2 h3 hδ, by omega⟩

omit h2 h3 in
/-- If the older value has a lower weight, the top form is that of the product. -/
theorem top_of_lt {f g w : (S K)[X]} (h : w.natDegree < (f * g + w).natDegree)
    (hfg : f * g = 0 ∨ 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ (f * g).natDegree = f.natDegree + g.natDegree) :
    1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ f.natDegree + g.natDegree = (f * g + w).natDegree ∧
      f.leadingCoeff * g.leadingCoeff = (f * g + w).leadingCoeff := by
  replace hfg := hfg.resolve_left fun h0 => by rw [h0, zero_add] at h; omega
  have := natDegree_add_le (f * g) w
  obtain ⟨d, e⟩ := top_add (f := f * g) (g := w) (by omega)
  exact ⟨hfg.1, hfg.2.1, by omega, by rw [e, leadingCoeff_mul]⟩

omit h2 h3 in
theorem natDegree_le_of_add {f w : (S K)[X]} {d : ℕ} (hf : f.natDegree ≤ d) (h : (f + w).natDegree ≤ d) :
    w.natDegree ≤ d := by
  have := natDegree_sub_le (f + w) f
  rw [add_sub_cancel_left] at this
  omega

include ha in
/-- A third product gives no such value. -/
theorem not_high_three {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) 2 W)
    {f g F : (S K)[X]} (hf : f ∈ W) (hg : g ∈ W) (hF : F ∈ W ⊔ Submodule.span K {f * g}) : ¬High a F := fun hi => by
  obtain ⟨f, hf, g, hg, w, hw, rfl, hfg⟩ := step_form (reach_im h) hf hg hF
  obtain ⟨t, d⟩ := hi.three h2 h3
  rcases flat_or_deep h with hW | ⟨p, q, hW⟩
  · obtain ⟨d₁, c₁, e₁⟩ := hW.quad f hf
    obtain ⟨d₂, c₂, e₂⟩ := hW.quad g hg
    obtain ⟨f₁, g₁, s, e⟩ := top_of_lt (w := w) (by have := (hW.quad w hw).1; omega) hfg
    rcases hi with ⟨d', -⟩ | ⟨d', β, hβ, e'⟩ | ⟨d', -⟩
    · refine Three.not_mono (.C (c₁ * c₂)) ?_
      rwa [← e, map_mul, leadingCoeff, leadingCoeff, show f.natDegree = 8 by omega, show g.natDegree = 8 by omega,
        e₁, e₂, ← C_mul] at t
    · exact fN_ne_mul h2 h3 ha hβ (reach_im h f hf) (reach_im h g hg) f₁ g₁ (by omega) (e.trans e')
    · omega
  · rcases Nat.lt_or_ge (f * g + w).natDegree (f * g).natDegree with lt | le
    · obtain ⟨-, A, hA, B, hB, e⟩ := hW.cancel hf hg hw hfg (by omega) lt
      rw [e] at t d
      have := hB.1
      have := natDegree_add_le (p * A) B
      rw [(top_add (f := p * A) (g := B) (by omega)).2, leadingCoeff_mul, map_mul] at t
      exact Three.not_mono (hW.mono_p.mul (Low.mono hA)) t
    · rw [leadingCoeff, coeff_add, map_add] at t
      exact Three.not_add (mono_mul (hW.cases hf).1 (hW.cases hg).1 le)
        (mono_coeff (hW.cases hw).1 (natDegree_le_of_add le le_rfl)) t

omit h2 h3 in
theorem coeff_tX (d : ℕ) : (tX a).coeff d = if d = 8 then fX a else 0 := coeff_C_mul_X_pow ..

omit h2 h3 in
theorem natDegree_tX_le : (tX a).natDegree ≤ 8 := natDegree_C_mul_X_pow_le ..

theorem not_mono_fX' : ¬Mono (ρ (fX a)) := by simpa using not_mono_fX h2 h3 (a := a) one_ne_zero

theorem natDegree_tX : (tX a).natDegree = 8 := natDegree_C_mul_X_pow _ _ fun h0 =>
  not_mono_fX' h2 h3 (a := a) (by rw [h0, map_zero]; exact .zero)

omit h2 h3 in
theorem mono_eight {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) 2 W) {y : (S K)[X]}
    (hy : y ∈ W) (d : y.natDegree ≤ 8) : Mono (ρ (y.coeff 8)) := by
  rcases flat_or_deep h with hW | ⟨p, q, hW⟩
  · obtain ⟨-, c, e⟩ := hW.quad y hy
    exact e ▸ .C c
  · exact mono_coeff (hW.cases hy).1 d

theorem tX_notMem {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) 2 W) : tX a ∉ W :=
  fun hm => not_mono_fX' h2 h3 (a := a) (by simpa [coeff_tX] using mono_eight h hm natDegree_tX_le)

theorem fX_ne_const (c : K) : ρ (fX a) ≠ C c := fun e => not_mono_fX' h2 h3 (by rw [e]; exact .C c)

/-- What it says of the first two products that a third gives `X'`: the deep case. -/
theorem Deep.of_tX {W : Submodule K (S K)[X]} {p q : (S K)[X]} (hW : Deep W p q) {f g w : (S K)[X]} (hf : f ∈ W)
    (hg : g ∈ W) (hw : w ∈ W)
    (hfg : f * g = 0 ∨ 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ (f * g).natDegree = f.natDegree + g.natDegree)
    (e : tX a = f * g + w) :
    p.natDegree ≠ 8 ∧ q.natDegree ≤ 12 ∧ (q.natDegree = 8 → ρ q.leadingCoeff ≠ 0) := by
  have d8 : (f * g + w).natDegree = 8 := e ▸ natDegree_tX h2 h3
  have c8 : ∀ {u v : (S K)[X]}, tX a = u + v → ρ (fX a) = ρ (u.coeff 8) + ρ (v.coeff 8) := fun h => by
    rw [← map_add, ← coeff_add, ← h, coeff_tX, if_pos rfl]
  have p5 := hW.five
  have p8 := hW.quad.1
  have lt := hW.lt
  have le := hW.le
  rcases Nat.lt_or_ge 8 (f * g).natDegree with hlt | hle
  · obtain ⟨q8, A, hA, B, ⟨dB, c, eB⟩, e'⟩ := hW.cancel hf hg hw hfg (by omega) (by omega)
    have k := c8 (e.trans e')
    have dA : (p * A).natDegree ≤ 8 := natDegree_le_of_add dB (by rw [add_comm, ← e']; omega)
    have ne : ∀ c', ρ ((p * A).coeff 8) ≠ C c' := fun c' h => fX_ne_const h2 h3 (c' + c) (by rw [k, h, eB, C_add])
    have A0 : A ≠ 0 := fun h0 => ne 0 (by simp [h0])
    have p0 : p ≠ 0 := fun h0 => by simp [h0] at p5
    have dm := natDegree_mul p0 A0
    have d : (p * A).natDegree = 8 := by
      by_contra hd
      exact ne 0 (by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, C_0])
    have tp : ρ ((p * A).coeff 8) = ρ (p.coeff p.natDegree) * ρ (A.coeff A.natDegree) := by
      rw [← d, coeff_natDegree, leadingCoeff_mul, map_mul]; rfl
    have n8 : p.natDegree ≠ 8 := fun h8 => by
      obtain ⟨c₁, e₁⟩ := hW.quad.2
      obtain ⟨c₂, e₂⟩ := ρ_even hA.1 (d := 0) (by omega)
      exact ne (c₁ * c₂) (by rw [tp, h8, show A.natDegree = 0 by omega, e₁, e₂, C_mul])
    have n7 : p.natDegree ≠ 7 := fun h7 =>
      ne 0 (by rw [tp, show A.natDegree = 1 by omega, ρ_one hA.1, mul_zero, C_0])
    exact ⟨n8, by omega, by omega⟩
  · have k := c8 e
    have m := mono_mul (hW.cases hf).1 (hW.cases hg).1 hle
    have ne : ρ (w.coeff 8) ≠ 0 := fun h0 => not_mono_fX' h2 h3 (a := a) (by rwa [k, h0, add_zero])
    have dw : w.natDegree = 8 := by
      have := natDegree_le_of_add (w := w) hle d8.le
      by_contra hd
      exact ne (by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero])
    have n8 : p.natDegree ≠ 8 := fun h8 => by
      have low : ∀ {y : (S K)[X]}, y ∈ W → y.natDegree < 8 → y ∈ Low K := fun hy hd => by
        rcases (hW.cases hy).2 with ⟨-, d | d⟩ | d
        · exact d
        · omega
        · omega
      obtain ⟨α, l, hl, rfl⟩ := ((hW.cases hw).2.resolve_right fun d => by omega).1
      have m₁ : f * g ∈ Quad K := by
        rcases hfg with h0 | hfg
        · rw [h0]; exact zero_mem _
        · exact mul_mem_Quad (low hf (by omega)) (low hg (by omega))
      obtain ⟨-, c, ec⟩ := add_mem m₁ (add_mem ((Quad K).smul_mem α hW.quad) (Low.quad hl))
      exact fX_ne_const h2 h3 c (by rw [← ec, ← e, coeff_tX, if_pos rfl])
    rcases (hW.cases hw).2 with ⟨-, d | d⟩ | ⟨d, β, eβ⟩
    · have := d.2; omega
    · omega
    · refine ⟨n8, by omega, fun _ h0 => ne ?_⟩
      rw [← dw, coeff_natDegree, eβ, ρ_smul, h0, mul_zero]

omit h2 h3 in
theorem ρ_four_eq_zero {f g : (S K)[X]} (hf : f ∈ Low K) (hg : g ∈ Low K) (ne : (f * g).coeff 8 ≠ 0)
    (c₀ : ((f * g).coeff 8).coeff 0 = 0) (c₁ : ((f * g).coeff 8).coeff 1 = 0) : ρ (f.coeff 4) = 0 := by
  rw [coeff_eight hf hg] at ne c₀ c₁
  obtain ⟨c, e⟩ := ρ_even hf.1 (d := 4) (by omega)
  have e₀ : (f.coeff 4).coeff 0 = 0 := by
    by_contra h0
    rw [mul_coeff_zero] at c₀
    have z₀ := (mul_eq_zero.1 c₀).resolve_left h0
    rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons] at c₁
    simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
      Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, z₀, mul_zero, add_zero] at c₁
    have z₁ := (mul_eq_zero.1 c₁).resolve_left h0
    refine right_ne_zero_of_mul ne (Polynomial.ext fun j => ?_)
    match j with
    | 0 => exact z₀
    | 1 => exact z₁
    | j + 2 => exact (good hg.1).1 4 _ (by omega)
  have := ρ_coeff (f.coeff 4) 0
  rw [e, e₀, coeff_C_zero, eval_zero] at this
  rw [e, this, C_0]

/-- What it says of the first two multiplications that a third gives `X'`: the flat case. -/
theorem Flat.of_tX {W : Submodule K (S K)[X]} (hW : Flat W) (im : ∀ y ∈ W, y ∈ Im K) {f g w : (S K)[X]} (hf : f ∈ W)
    (hg : g ∈ W) (hw : w ∈ W)
    (hfg : f * g = 0 ∨ 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ (f * g).natDegree = f.natDegree + g.natDegree)
    (e : tX a = f * g + w) : ∃ h : S K, h.natDegree ≤ 2 ∧ Mono (ρ h) ∧ (∀ y ∈ W, ∃ β : K, y.coeff 8 = β • h) ∧
      ¬(ρ h = 0 ∧ h ≠ 0 ∧ h.coeff 0 = 0 ∧ h.coeff 1 = 0) := by
  have k : fX a = (f * g).coeff 8 + w.coeff 8 := by rw [← coeff_add, ← e, coeff_tX, if_pos rfl]
  obtain ⟨dw, c, ew⟩ := hW.quad w hw
  have d8 : (f * g).natDegree ≤ 8 := natDegree_le_of_add dw (by rw [add_comm, ← e]; exact natDegree_tX_le)
  have ne : ∀ c', ρ ((f * g).coeff 8) ≠ C c' := fun c' h =>
    fX_ne_const h2 h3 (c' + c) (by rw [k, map_add, h, ew, C_add])
  replace hfg := hfg.resolve_left fun h0 => ne 0 (by simp [h0])
  have d : (f * g).natDegree = 8 := by
    by_contra hd
    exact ne 0 (by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, C_0])
  wlog f5 : 5 ≤ f.natDegree generalizing f g
  · rw [mul_comm f] at e k d8 ne d hfg
    refine this hg hf e k d8 ne ⟨hfg.2.1, hfg.1, by omega⟩ d ?_
    by_contra g5
    obtain ⟨-, c', e'⟩ := mul_mem_Quad (f := g) (g := f) ⟨im g hg, by omega⟩ ⟨im f hf, by omega⟩
    exact ne c' e'
  obtain ⟨f₁, hf₁, g₁, hg₁, f₂, hf₂, g₂, hg₂, mem⟩ := hW
  obtain ⟨α, β, l, hl, el⟩ := mem f hf
  wlog hα : α ≠ 0 generalizing f₁ g₁ f₂ g₂ α β
  · refine this f₂ hf₂ g₂ hg₂ f₁ hf₁ g₁ hg₁ (fun y hy => ?_) β α (by rw [el]; abel) fun hβ => ?_
    · obtain ⟨α', β', l', hl', rfl⟩ := mem y hy
      exact ⟨β', α', l', hl', by abel⟩
    · rw [not_not.1 hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at el
      have := hl.2
      rw [← el] at this
      omega
  have l8 : ∀ {l : (S K)[X]}, l ∈ Low K → l.coeff 8 = 0 := fun h =>
    coeff_eq_zero_of_natDegree_lt (h.2.trans_lt (by norm_num))
  have rel : (f₁ * g₁).coeff 8 = (-(α⁻¹ * β)) • (f₂ * g₂).coeff 8 := by
    have := congrArg (·.coeff 8) el
    simp only [coeff_eq_zero_of_natDegree_lt (show f.natDegree < 8 by omega), coeff_add, coeff_smul, l8 hl,
      add_zero] at this
    rw [neg_smul, mul_smul, eq_neg_of_add_eq_zero_right this.symm, smul_neg, neg_neg, inv_smul_smul₀ hα]
  have all : ∀ y ∈ W, ∃ β' : K, y.coeff 8 = β' • (f₂ * g₂).coeff 8 := fun y hy => by
    obtain ⟨α', β', l', hl', rfl⟩ := mem y hy
    exact ⟨α' * -(α⁻¹ * β) + β', by
      rw [coeff_add, coeff_add, coeff_smul, coeff_smul, l8 hl', rel, add_zero, add_smul, mul_smul]⟩
  obtain ⟨-, c₂, e₂⟩ := mul_mem_Quad hf₂ hg₂
  refine ⟨_, by have := natDegree_coeff (mul_mem hf₂.1 hg₂.1) 8; omega, by rw [e₂]; exact .C _, all, ?_⟩
  rintro ⟨z, n0, z₀, z₁⟩
  obtain ⟨β', eβ⟩ := all w hw
  refine not_mono_fX' h2 h3 (a := a) ?_
  rw [k, map_add, eβ, ρ_smul, z, mul_zero, add_zero]
  refine mono_mul ?_ (Low.mono ⟨im g hg, by omega⟩) d8
  by_cases f6 : f.natDegree = 6
  swap
  · exact mono_of_le (im f hf) (by omega)
  by_cases hβ : β = 0
  · rw [hβ, zero_smul, add_zero] at el
    have p5 : 5 ≤ (f₁ * g₁).natDegree := by
      have := natDegree_add_le (α • (f₁ * g₁)) l
      have := natDegree_smul_le α (f₁ * g₁)
      have := hl.2
      rw [← el] at *
      omega
    rw [el]
    exact (first_level p5 (by rw [leadingCoeff_mul, map_mul]; exact (Low.mono hf₁).mul (Low.mono hg₁)) hl α).1
  have n1 : (f₁ * g₁).coeff 8 ≠ 0 := by
    rw [rel]; exact smul_ne_zero (neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hα) hβ)) n0
  have y₀ : ((f₁ * g₁).coeff 8).coeff 0 = 0 := by rw [rel, coeff_smul, z₀, smul_zero]
  have y₁ : ((f₁ * g₁).coeff 8).coeff 1 = 0 := by rw [rel, coeff_smul, z₁, smul_zero]
  obtain ⟨s₁, t₁⟩ := coeff_six hf₁ hg₁ (ρ_four_eq_zero hf₁ hg₁ n1 y₀ y₁)
    (ρ_four_eq_zero hg₁ hf₁ (mul_comm f₁ g₁ ▸ n1) (mul_comm f₁ g₁ ▸ y₀) (mul_comm f₁ g₁ ▸ y₁))
  obtain ⟨s₂, t₂⟩ := coeff_six hf₂ hg₂ (ρ_four_eq_zero hf₂ hg₂ n0 z₀ z₁)
    (ρ_four_eq_zero hg₂ hf₂ (mul_comm f₂ g₂ ▸ n0) (mul_comm f₂ g₂ ▸ z₀) (mul_comm f₂ g₂ ▸ z₁))
  refine ⟨α * s₁ + β * s₂, 2, ?_⟩
  rw [leadingCoeff, f6, el, coeff_add, coeff_add, coeff_smul, coeff_smul,
    coeff_eq_zero_of_natDegree_lt (hl.2.trans_lt (by norm_num)), add_zero, map_add, ρ_smul, ρ_smul, t₁, t₂,
    C_mul_monomial, C_mul_monomial, map_add]

theorem Deep.with_tX {W : Submodule K (S K)[X]} {p q : (S K)[X]} (hW : Deep W p q) (p8 : p.natDegree ≠ 8)
    {y : (S K)[X]} (hy : y ∈ W ⊔ Submodule.span K {tX a}) :
    (8 < y.natDegree → y.natDegree = q.natDegree) ∧ (y.natDegree ≠ 8 → Mono (ρ y.leadingCoeff)) ∧
      (y.natDegree = 8 → ∃ s β : K, y.leadingCoeff = s • fX a + β • if q.natDegree = 8 then q.leadingCoeff else 0) := by
  obtain ⟨s, v, hv, rfl⟩ := (mem_step (K := K) (A := (S K)[X])).1 hy
  obtain ⟨m, c⟩ := hW.cases hv
  have := hW.quad.1
  have ds := (natDegree_smul_le s (tX a)).trans natDegree_tX_le
  rcases Nat.lt_or_ge 8 v.natDegree with lt | le
  · obtain ⟨d, e⟩ := top_add (f := v) (g := s • tX a) (by omega)
    rw [add_comm, d, e]
    refine ⟨fun _ => ?_, fun _ => m, fun _ => by omega⟩
    rcases c with ⟨-, d | d⟩ | d
    · have := d.2; omega
    · omega
    · exact d.1
  have d := natDegree_add_le (s • tX a) v
  have c8 : (s • tX a + v).coeff 8 = s • fX a + v.coeff 8 := by rw [coeff_add, coeff_smul, coeff_tX, if_pos rfl]
  refine ⟨fun _ => by omega, fun h => ?_, fun h => ?_⟩
  · by_cases hs : s = 0
    · rwa [hs, zero_smul, zero_add]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)] at c8
      refine absurd ?_ (not_mono_fX h2 h3 (a := a) (neg_ne_zero.2 hs))
      rw [neg_smul, neg_eq_of_add_eq_zero_right c8.symm]
      exact mono_coeff m le
  · rw [leadingCoeff, h, c8]
    by_cases v8 : v.natDegree = 8
    · rcases c with ⟨-, d | d⟩ | ⟨d, β, e⟩
      · have := d.2; omega
      · omega
      · exact ⟨s, β, by rw [if_pos (by omega), ← e, leadingCoeff, v8]⟩
    · exact ⟨s, 0, by rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]⟩

include ha in
/-- After `X'` as the third value, a fourth product gives no such value. -/
theorem not_high_four {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) 2 W)
    {f₃ g₃ f g F : (S K)[X]} (hf₃ : f₃ ∈ W) (hg₃ : g₃ ∈ W) (hX : tX a ∈ W ⊔ Submodule.span K {f₃ * g₃})
    (imX : tX a ∈ Im K) (hf : f ∈ W ⊔ Submodule.span K {tX a}) (hg : g ∈ W ⊔ Submodule.span K {tX a})
    (hF : F ∈ W ⊔ Submodule.span K {tX a} ⊔ Submodule.span K {f * g}) : ¬High a F := fun hi => by
  have ms := fun V w x => mem_step (K := K) (A := (S K)[X]) (V := V) (w := w) (x := x)
  have im : ∀ y ∈ W ⊔ Submodule.span K {tX a}, y ∈ Im K := fun y hy => by
    obtain ⟨s, v, hv, rfl⟩ := (ms _ _ _).1 hy
    exact add_mem (Subalgebra.smul_mem _ imX s) (reach_im h v hv)
  obtain ⟨f₃, hf₃, g₃, hg₃, w₃, hw₃, e₃, hfg₃⟩ := step_form (reach_im h) hf₃ hg₃ hX
  obtain ⟨f, hf, g, hg, w, hw, rfl, hfg⟩ := step_form im hf hg hF
  obtain ⟨t, d⟩ := hi.three h2 h3
  rcases flat_or_deep h with hW | ⟨p, q, hW⟩
  · have le : ∀ y ∈ W ⊔ Submodule.span K {tX a}, y.natDegree ≤ 8 := fun y hy => by
      obtain ⟨s, v, hv, rfl⟩ := (ms _ _ _).1 hy
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans natDegree_tX_le) (hW.quad v hv).1)
    obtain ⟨f₁, g₁, s, e⟩ := top_of_lt (w := w) (by have := le w hw; omega) hfg
    rcases hi with ⟨d', γ, hγ, e'⟩ | ⟨d', β, hβ, e'⟩ | ⟨d', -⟩
    · obtain ⟨r, dr, mr, all, no⟩ := hW.of_tX h2 h3 (reach_im h) hf₃ hg₃ hw₃ hfg₃ e₃
      have top : ∀ y ∈ W ⊔ Submodule.span K {tX a}, y.natDegree = 8 →
          ∃ s β : K, y.leadingCoeff = s • fX a + β • r := fun y hy dy => by
        obtain ⟨s, v, hv, rfl⟩ := (ms _ _ _).1 hy
        obtain ⟨β, eβ⟩ := all v hv
        exact ⟨s, β, by rw [leadingCoeff, dy, coeff_add, coeff_smul, coeff_tX, if_pos rfl, eβ]⟩
      have := le f hf
      have := le g hg
      obtain ⟨s₁, β₁, e₁⟩ := top f hf (by omega)
      obtain ⟨s₂, β₂, e₂⟩ := top g hg (by omega)
      rw [e₁, e₂] at e
      exact no (fL'_eq_mul h2 h3 ha hγ dr mr (e.trans e'))
    · exact fN_ne_mul h2 h3 ha hβ (im f hf) (im g hg) f₁ g₁ (by omega) (e.trans e')
    · have := le f hf
      have := le g hg
      omega
  · obtain ⟨p8, q12, q8⟩ := hW.of_tX h2 h3 hf₃ hg₃ hw₃ hfg₃ e₃
    obtain ⟨bf, mf, tf⟩ := hW.with_tX h2 h3 p8 hf
    obtain ⟨bg, mg, tg⟩ := hW.with_tX h2 h3 p8 hg
    obtain ⟨bw, mw, -⟩ := hW.with_tX h2 h3 p8 hw
    rcases hi with ⟨d', γ, hγ, e'⟩ | ⟨d', β, hβ, e'⟩ | ⟨d', -⟩
    rotate_left 2
    · obtain ⟨f₁, g₁, s, e⟩ := top_of_lt (w := w) (by omega) hfg
      rw [← e, map_mul] at t
      exact Three.not_mono ((mf (by omega)).mul (mg (by omega))) t
    · obtain ⟨f₁, g₁, s, e⟩ := top_of_lt (w := w) (by omega) hfg
      by_cases f8 : f.natDegree = 8
      · obtain ⟨s₁, β₁, e₁⟩ := tf f8
        obtain ⟨s₂, β₂, e₂⟩ := tg (by omega)
        rw [e₁, e₂] at e
        have := fL'_eq_mul h2 h3 ha hγ (h := if q.natDegree = 8 then q.leadingCoeff else 0) (by
            split_ifs with h8
            · have := natDegree_coeff hW.im q.natDegree
              rw [coeff_natDegree] at this; omega
            · simp) (by
            split_ifs
            · exact hW.mono_q
            · simpa using Mono.zero) (e.trans e')
        split_ifs at this with h8
        · exact q8 h8 this.1
        · exact this.2.1 rfl
      · rw [← e, map_mul] at t
        exact Three.not_mono ((mf f8).mul (mg (by omega))) t
    rcases Nat.lt_or_ge w.natDegree 12 with lt | ge
    · obtain ⟨f₁, g₁, s, e⟩ := top_of_lt (w := w) (by omega) hfg
      exact fN_ne_mul h2 h3 ha hβ (im f hf) (im g hg) f₁ g₁ (by omega) (e.trans e')
    have dw : w.natDegree = 12 := by omega
    have le : (f * g).natDegree ≤ 12 := natDegree_le_of_add dw.le (by rw [add_comm]; omega)
    have mw' : Mono (ρ (w.coeff 12)) := mono_coeff (mw (by omega)) dw.le
    rw [leadingCoeff, d', coeff_add] at t e'
    rw [map_add] at t
    by_cases z : (f * g).natDegree = 12
    swap
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_add] at t
      exact Three.not_mono mw' t
    replace hfg := hfg.resolve_left fun h0 => by simp [h0] at z
    by_cases n8 : f.natDegree ≠ 8 ∧ g.natDegree ≠ 8
    · exact Three.not_add (mono_mul (mf n8.1) (mg n8.2) le) mw' t
    obtain ⟨s, c, e⟩ : ∃ s c : K, ρ ((f * g).coeff 12) = C c * ρ (s • fX a) := by
      rw [← z, coeff_natDegree, leadingCoeff_mul, map_mul]
      by_cases f8 : f.natDegree = 8
      · obtain ⟨s, β, e⟩ := tf f8
        obtain ⟨c, ec⟩ := ρ_even (im g hg) (d := g.natDegree) (by omega)
        exact ⟨s, c, by rw [e, if_neg (by omega), smul_zero, add_zero, leadingCoeff, ec, mul_comm]⟩
      · obtain ⟨s, β, e⟩ := tg (by omega)
        obtain ⟨c, ec⟩ := ρ_even (im f hf) (d := f.natDegree) (by omega)
        exact ⟨s, c, by rw [e, if_neg (by omega), smul_zero, add_zero, leadingCoeff, ec]⟩
    obtain ⟨c', j, ej⟩ := mw'
    have k := congrArg ρ e'
    rw [map_add, e, ej, ρ_smul, ρ_smul, ρ_fX, ρ_fN] at k
    have k₀ := congrArg (·.coeff 0) k
    have k₂ := congrArg (·.coeff 2) k
    have k₄ := congrArg (·.coeff 4) k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_monomial] at k₀ k₂ k₄
    have j4 : j = 4 := by
      by_contra hj
      simp [hj] at k₄
      exact hβ k₄.symm
    subst j4
    norm_num at k₀ k₂
    exact mul_ne_zero (ne_zero_of_eq h2 h3 (c := 54) 1 3 (by norm_num)) hβ (by linear_combination 2 * k₀ - 9 * k₂)

/-- `N'` under `G`. -/
noncomputable def tN (a : K) : (S K)[X] := C (fN a) * X ^ 12
/-- `L'` under `G`. -/
noncomputable def tL (a : K) : (S K)[X] := C (fL' a) * X ^ 16

theorem high_comb {α β γ δ : K} (h : ¬(β = 0 ∧ γ = 0 ∧ δ = 0)) :
    High a (α • tX a + β • tN a + γ • tL a + δ • tN a ^ 2) := by
  have top : ∀ {c : K} {s : S K} {d : ℕ} {r : (S K)[X]}, Three (ρ (c • s)) → r.natDegree < d →
      (r + c • (C s * X ^ d)).natDegree = d ∧ (r + c • (C s * X ^ d)).leadingCoeff = c • s := fun {c s d r} t lt => by
    have n0 : c • s ≠ 0 := fun h0 => t.1 (by simp [h0])
    have e : c • (C s * X ^ d) = C (c • s) * X ^ d := by rw [← smul_C, smul_mul_assoc]
    have dd := natDegree_C_mul_X_pow d _ n0
    obtain ⟨d₁, e₁⟩ := top_add (f := C (c • s) * X ^ d) (g := r) (by omega)
    rw [e, add_comm, d₁, e₁, dd, leadingCoeff_C_mul_X_pow]
    exact ⟨rfl, rfl⟩
  have d₁ := (natDegree_smul_le α (tX a)).trans natDegree_tX_le
  have d₂ : (β • tN a).natDegree ≤ 12 := (natDegree_smul_le β _).trans (natDegree_C_mul_X_pow_le ..)
  have d₃ : (γ • tL a).natDegree ≤ 16 := (natDegree_smul_le γ _).trans (natDegree_C_mul_X_pow_le ..)
  have := natDegree_add_le (α • tX a) (β • tN a)
  have := natDegree_add_le (α • tX a + β • tN a) (γ • tL a)
  by_cases hδ : δ = 0
  swap
  · obtain ⟨d, e⟩ := top (d := 24) (r := α • tX a + β • tN a + γ • tL a) (three_fN_sq h2 h3 (a := a) hδ) (by omega)
    rw [show tN a ^ 2 = C (fN a ^ 2) * X ^ 24 by rw [tN, map_pow]; ring]
    exact .inr (.inr ⟨d, δ, hδ, e⟩)
  rw [hδ, zero_smul, add_zero]
  by_cases hγ : γ = 0
  · have hβ : β ≠ 0 := fun hβ => h ⟨hβ, hγ, hδ⟩
    obtain ⟨d, e⟩ := top (d := 12) (r := α • tX a) (three_fN h2 h3 (a := a) hβ) (by omega)
    rw [hγ, zero_smul, add_zero]
    exact .inr (.inl ⟨d, β, hβ, e⟩)
  · obtain ⟨d, e⟩ := top (d := 16) (r := α • tX a + β • tN a) (three_fL' h2 h3 (a := a) hγ) (by omega)
    exact .inl ⟨d, γ, hγ, e⟩

include ha in
/-- If `X'` and `m + 1` independent combinations of `N', L', N'²` are known, there were at least `m + 5` products. -/
theorem bound {k m : ℕ} {W : Submodule K (S K)[X]} (h : Reach (K := K) (A := (S K)[X]) (Low K) k W) (hX : tX a ∈ W)
    (t : Fin (m + 1) → (S K)[X]) (ht : ∀ i, t i ∈ W)
    (H : ∀ (α : K) (c : Fin (m + 1) → K), c ≠ 0 → High a (α • tX a + ∑ i, c i • t i)) : m + 5 ≤ k := by
  by_contra hk
  obtain ⟨W', h', le'⟩ := h.pad (j := 4 + m) (by omega)
  obtain ⟨W₄, h₄, r₄⟩ := h'.split
  have imX := reach_im h _ hX
  obtain ⟨W₃, f, g, h₃, hf, hg, rfl⟩ := h₄.succ_inv
  obtain ⟨W₂, f₃, g₃, h₂, hf₃, hg₃, rfl⟩ := h₃.succ_inv
  obtain ⟨c, hc, m₃⟩ := ((Reach.base.step hf hg).trans r₄).reachSum.exists_relation (m := m + 2) (by omega)
    (Fin.cons (tX a) t) (Fin.cases (le' hX) fun i => le' (ht i))
  obtain ⟨d, hd, m₄⟩ := r₄.reachSum.exists_relation (m := m + 1) (by omega) t fun i => le' (ht i)
  rw [Fin.sum_univ_succ] at m₃
  simp only [Fin.cons_zero, Fin.cons_succ] at m₃
  have z : ∀ i : Fin (m + 1), c i.succ = 0 := by
    by_contra hn
    exact not_high_three h2 h3 ha h₂ hf₃ hg₃ m₃ (H _ _ fun h0 => hn (congrFun h0))
  have c0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => Fin.cases h0 z i)
  simp only [z, zero_smul, Finset.sum_const_zero, add_zero, Submodule.smul_mem_iff _ c0] at m₃
  have le := step_le (K := K) (R := (S K)[X]) m₃ (tX_notMem h2 h3 h₂)
  refine not_high_four h2 h3 ha h₂ hf₃ hg₃ m₃ imX (le hf) (le hg) (sup_le_sup_right le _ m₄) ?_
  simpa using H 0 d hd

end NistP.LowerBound.TopForms
