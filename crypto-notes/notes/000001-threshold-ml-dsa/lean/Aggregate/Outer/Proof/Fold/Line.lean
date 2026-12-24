import Aggregate.Outer.Statement.Fold

open Polynomial

namespace Aggregate.Iop

namespace LineAux

variable {E : Type} [Field E] {N T : ℕ}

theorem lin_add (α β : E × E) : lin (α + β) = lin α + lin β := by
  simp only [lin, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem lin_smul (c : E) (α : E × E) : lin (c • α) = C c * lin α := by
  simp only [lin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
  ring

theorem lin_eval (α : E × E) (x : E) : (lin α).eval x = α.1 + α.2 * x := by
  simp [lin]

theorem lin_eq_zero {α : E × E} (h : lin α = 0) : α = 0 := by
  have h0 := congrArg (fun p : E[X] => p.coeff 0) h
  have h1 := congrArg (fun p : E[X] => p.coeff 1) h
  simp [lin, coeff_C] at h0 h1
  exact Prod.ext h0 h1

theorem lin_add_ne_zero [CharP E 2] {α β : E × E} (h : β ≠ α) : lin α + lin β ≠ 0 := by
  intro h0
  rw [← lin_add] at h0
  have h1 := lin_eq_zero h0
  have hf : α.1 + β.1 = 0 := congrArg Prod.fst h1
  have hs : α.2 + β.2 = 0 := congrArg Prod.snd h1
  exact h (Prod.ext (CharTwo.add_eq_zero.mp hf).symm (CharTwo.add_eq_zero.mp hs).symm)

theorem member_eq [CharP E 2] {p₁ p₂ p p' : (E × E) × (Fin T → E[X])} (hne : p₁.1 ≠ p₂.1)
    (h : OnLine p₁ p₂ p) (h' : OnLine p₁ p₂ p') (he : p.1 = p'.1) : p = p' := by
  refine Prod.ext he (funext fun t => ?_)
  have e := h t
  rw [he, ← h' t] at e
  exact add_right_cancel (mul_left_cancel₀ (lin_add_ne_zero hne) e)

def InSpace (D : ℕ) (δ : E[X]) (U : Fin T → E[X]) (d : E × E) : Prop :=
  ∃ Q : Fin T → E[X], (∀ t, (Q t).natDegree ≤ D) ∧ ∀ t, δ * Q t = lin d * U t

theorem InSpace.add {D : ℕ} {δ : E[X]} {U : Fin T → E[X]} {d d' : E × E}
    (h : InSpace D δ U d) (h' : InSpace D δ U d') : InSpace D δ U (d + d') := by
  obtain ⟨Q, hQ, e⟩ := h
  obtain ⟨Q', hQ', e'⟩ := h'
  refine ⟨fun t => Q t + Q' t, fun t => natDegree_add_le_of_degree_le (hQ t) (hQ' t), fun t => ?_⟩
  rw [lin_add, mul_add, e t, e' t, add_mul]

theorem InSpace.smul {D : ℕ} {δ : E[X]} {U : Fin T → E[X]} {d : E × E} (c : E)
    (h : InSpace D δ U d) : InSpace D δ U (c • d) := by
  obtain ⟨Q, hQ, e⟩ := h
  refine ⟨fun t => C c * Q t, fun t => (natDegree_C_mul_le c (Q t)).trans (hQ t), fun t => ?_⟩
  rw [lin_smul, mul_left_comm, e t, mul_assoc]

omit [Field E] in
theorem encard_le_field [Fintype E] {A : Type} {S : Set A} (f : A → E) (hf : Set.InjOn f S) :
    S.encard ≤ Fintype.card E := by
  have h := Set.encard_le_encard_of_injOn (t := Set.univ) (Set.mapsTo_univ f S) hf
  rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h

theorem encard_le_choose {xs : Fin N → E} (hxs : Function.Injective xs) {D a : ℕ}
    {w : Fin (T + T) → Fin N → E} (W : Fin (T + T) → E[X]) (hW : ∀ t, (W t).natDegree ≤ D)
    {S : Set ((E × E) × (Fin T → E[X]))} (hS : S ⊆ pretenders xs D a w)
    (hform : ∀ p ∈ S, ∀ t, p.2 t = lo W t + lin p.1 * hi W t) :
    S.encard ≤ N.choose 2 := by
  classical
  set S₀ : Set (Fin N) := {x | ∀ t, (W t).eval (xs x) = w t x} with hS₀
  have hrows : ∀ p : (E × E) × (Fin T → E[X]), ∃ s : Finset (Fin N), p ∈ S →
      s.card = 2 ∧ ∀ x ∈ s, (∀ t, (p.2 t).eval (xs x) = mix xs p.1 w t x) ∧ x ∉ S₀ := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨⟨_, hA⟩, hno⟩ := hS hp
      have hlt : S₀.ncard < a := by
        by_contra hge
        exact hno ⟨W, ⟨hW, not_lt.mp hge⟩, hform p hp⟩
      have hd := Set.le_ncard_sdiff S₀ {x | ∀ t, (p.2 t).eval (xs x) = mix xs p.1 w t x}
      have h2 : 1 < ({x | ∀ t, (p.2 t).eval (xs x) = mix xs p.1 w t x} \ S₀).ncard := by omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff).mp h2
      refine ⟨{x, y}, fun _ => ⟨Finset.card_pair hxy, fun v hv => ?_⟩⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hx
      · rw [Finset.mem_singleton.mp hv]
        exact hy
    · exact ⟨∅, fun h => absurd h hp⟩
  choose f hf using hrows
  have hval : ∀ p ∈ S, ∀ p' ∈ S, ∀ x, x ∉ S₀ →
      (∀ t, (p.2 t).eval (xs x) = mix xs p.1 w t x) →
      (∀ t, (p'.2 t).eval (xs x) = mix xs p'.1 w t x) →
      (lin p.1).eval (xs x) = (lin p'.1).eval (xs x) := by
    intro p hp p' hp' x hx h h'
    by_contra hne
    apply hx
    have key : ∀ t, (lo W t).eval (xs x) = lo w t x ∧ (hi W t).eval (xs x) = hi w t x := by
      intro t
      have e := h t
      have e' := h' t
      rw [hform p hp t, eval_add, eval_mul] at e
      rw [hform p' hp' t, eval_add, eval_mul] at e'
      simp only [mix] at e e'
      have hz : ((lin p.1).eval (xs x) - (lin p'.1).eval (xs x)) *
          ((hi W t).eval (xs x) - hi w t x) = 0 := by linear_combination e - e'
      have hh : (hi W t).eval (xs x) = hi w t x :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
      refine ⟨?_, hh⟩
      rw [hh] at e
      exact add_right_cancel e
    intro t
    induction t using Fin.addCases with
    | left t => exact (key t).1
    | right t => exact (key t).2
  have hinj : Set.InjOn f S := by
    intro p hp p' hp' he
    obtain ⟨hc, hm⟩ := hf p hp
    obtain ⟨_, hm'⟩ := hf p' hp'
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ f p := by simp [hs]
    have hy : y ∈ f p := by simp [hs]
    have ex := hval p hp p' hp' x (hm x hx).2 (hm x hx).1 (hm' x (he ▸ hx)).1
    have ey := hval p hp p' hp' y (hm y hy).2 (hm y hy).1 (hm' y (he ▸ hy)).1
    rw [lin_eval, lin_eval] at ex ey
    have hz : (p.1.2 - p'.1.2) * (xs x - xs y) = 0 := by linear_combination ex - ey
    have hb : p.1.2 = p'.1.2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hxs.ne hxy)))
    have ha : p.1.1 = p'.1.1 := by
      rw [hb] at ex
      exact add_right_cancel ex
    have h1 : p.1 = p'.1 := Prod.ext ha hb
    refine Prod.ext h1 (funext fun t => ?_)
    rw [hform p hp t, hform p' hp' t, h1]
  have hmaps : Set.MapsTo f S
      (↑(Finset.powersetCard 2 (Finset.univ : Finset (Fin N))) : Set (Finset (Fin N))) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hf p hp).1⟩)
  have h := Set.encard_le_encard_of_injOn hmaps hinj
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h

end LineAux

open Aggregate.Iop.LineAux in
theorem fold_line : FoldLineStmt := by
  intro E _ _ _ N T D a xs w p₁ p₂ hxs h₁ _ hne
  set S := {p | p ∈ pretenders xs D a w ∧ OnLine p₁ p₂ p} with hS
  have hδ : lin p₂.1 + lin p₁.1 ≠ 0 := lin_add_ne_zero hne
  have hdeg₁ : ∀ t, (p₁.2 t).natDegree ≤ D := h₁.1.1
  have hin : ∀ p ∈ S,
      InSpace D (lin p₂.1 + lin p₁.1) (fun t => p₂.2 t + p₁.2 t) (p.1 + p₁.1) := by
    intro p hp
    refine ⟨fun t => p.2 t + p₁.2 t,
      fun t => natDegree_add_le_of_degree_le (hp.1.1.1 t) (hdeg₁ t), fun t => ?_⟩
    rw [lin_add]
    exact hp.2 t
  have hsum : ∀ p ∈ S, ∀ p' ∈ S,
      InSpace D (lin p₂.1 + lin p₁.1) (fun t => p₂.2 t + p₁.2 t) (p.1 - p'.1) := by
    intro p hp p' hp'
    have h := (hin p hp).add ((hin p' hp').smul (-1))
    have e : p.1 + p₁.1 + (-1 : E) • (p'.1 + p₁.1) = p.1 - p'.1 := by
      rw [neg_one_smul]
      abel
    rwa [e] at h
  have hq : (Fintype.card E : ℕ∞) ≤ (bigK (Fintype.card E) N : ℕ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  by_cases hA : InSpace D (lin p₂.1 + lin p₁.1) (fun t => p₂.2 t + p₁.2 t) (1, 0)
  swap
  · refine (encard_le_field (fun p => p.1.2) ?_).trans hq
    intro p hp p' hp' he
    refine member_eq hne hp.2 hp'.2 (Prod.ext ?_ he)
    by_contra hc
    have h := (hsum p hp p' hp').smul (p.1.1 - p'.1.1)⁻¹
    have e : (p.1.1 - p'.1.1)⁻¹ • (p.1 - p'.1) = (1, 0) := by
      have he' : p.1.2 = p'.1.2 := he
      ext
      · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hc)]
      · simp [he']
    exact hA (e ▸ h)
  by_cases hB : InSpace D (lin p₂.1 + lin p₁.1) (fun t => p₂.2 t + p₁.2 t) (0, 1)
  swap
  · refine (encard_le_field (fun p => p.1.1) ?_).trans hq
    intro p hp p' hp' he
    refine member_eq hne hp.2 hp'.2 (Prod.ext he ?_)
    by_contra hc
    have h := (hsum p hp p' hp').smul (p.1.2 - p'.1.2)⁻¹
    have e : (p.1.2 - p'.1.2)⁻¹ • (p.1 - p'.1) = (0, 1) := by
      have he' : p.1.1 = p'.1.1 := he
      ext
      · simp [he']
      · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hc)]
    exact hB (e ▸ h)
  obtain ⟨F, hF, eF⟩ := hA
  obtain ⟨Q, hQ, eQ⟩ := hB
  have eF' : ∀ t, (lin p₂.1 + lin p₁.1) * F t = p₂.2 t + p₁.2 t := by
    intro t
    simpa [lin] using eF t
  have hXF : ∀ t, (X * F t).natDegree ≤ D := by
    intro t
    have e : (lin p₂.1 + lin p₁.1) * Q t = (lin p₂.1 + lin p₁.1) * (X * F t) := by
      rw [mul_left_comm, eF' t]
      simpa [lin] using eQ t
    rw [← mul_left_cancel₀ hδ e]
    exact hQ t
  have hG : ∀ t, (p₁.2 t + lin p₁.1 * F t).natDegree ≤ D := by
    intro t
    have e : lin p₁.1 * F t = C p₁.1.1 * F t + C p₁.1.2 * (X * F t) := by
      simp only [lin]
      ring
    rw [e]
    exact natDegree_add_le_of_degree_le (hdeg₁ t) (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (hF t)) ((natDegree_C_mul_le _ _).trans (hXF t)))
  have hW : ∀ t, ((Fin.append (fun t => p₁.2 t + lin p₁.1 * F t) F) t).natDegree ≤ D := by
    intro t
    induction t using Fin.addCases with
    | left t =>
      rw [Fin.append_left]
      exact hG t
    | right t =>
      rw [Fin.append_right]
      exact hF t
  refine (encard_le_choose hxs (Fin.append (fun t => p₁.2 t + lin p₁.1 * F t) F) hW
    (S := S) (fun p hp => hp.1) ?_).trans (Nat.cast_le.mpr (le_max_right _ _))
  intro p hp t
  have e : (lin p₂.1 + lin p₁.1) * (p.2 t + p₁.2 t) =
      (lin p₂.1 + lin p₁.1) * ((lin p.1 + lin p₁.1) * F t) := by
    rw [mul_left_comm, eF' t]
    exact hp.2 t
  have e' := mul_left_cancel₀ hδ e
  have h2 : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  simp only [lo, hi, Fin.append_left, Fin.append_right]
  linear_combination e' - p₁.2 t * h2

end Aggregate.Iop
