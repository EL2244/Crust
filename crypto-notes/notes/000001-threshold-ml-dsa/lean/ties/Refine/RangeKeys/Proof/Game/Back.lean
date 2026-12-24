import Refine.RangeKeys.Proof.Game.Order
import RangeKeys.Proof.DrawBack
import Common.Tools.Given
import Common.Tools.Mean
/-! # The draw back serves the code's sampler -/
noncomputable section
namespace Refine.RangeKeys.Code
open Common Classical Function Bridge
open scoped ENNReal

/-- Drawn cells at their places, and uniform cells elsewhere. -/
theorem scatter {Z K V : Type} [Fintype Z] [Fintype K] [Fintype V] [AddCommGroup V] [DecidableEq Z] [DecidableEq K]
    (p : Z → K) (hp : Injective p) (t : (Z → V) → Prop) (ht : ∃ b, t b) :
    (given (unif (Z → V)) t).bind (fun b => (unif (K → V)).map (Function.extend p b)) = given (unif (K → V)) (fun D => t (D ∘ p)) := by
  have comp : ∀ (b : Z → V) (r : K → V), Function.extend p b r ∘ p = b := fun b r => funext fun z => hp.extend_apply b r z
  let e : (Z → V) × (K → V) ≃ (K → V) × (Z → V) :=
    { toFun := fun y => (Function.extend p y.1 y.2, y.2 ∘ p)
      invFun := fun y => (y.1 ∘ p, Function.extend p y.2 y.1)
      left_inv := fun y => Prod.ext (comp _ _) (funext fun k => by
        by_cases h : ∃ z, p z = k
        · obtain ⟨z, rfl⟩ := h; simp [hp.extend_apply]
        · simp [Function.extend_apply' _ _ _ h])
      right_inv := fun y => Prod.ext (funext fun k => by
        by_cases h : ∃ z, p z = k
        · obtain ⟨z, rfl⟩ := h; simp [hp.extend_apply]
        · simp [Function.extend_apply' _ _ _ h]) (comp _ _) }
  have one : ∀ (b : Z → V) (D : K → V), ((unif (K → V)).map (Function.extend p b)) D =
      if b = D ∘ p then (Fintype.card (Z → V) : ℝ≥0∞) * (Fintype.card (K → V) : ℝ≥0∞)⁻¹ else 0 := fun b D => by
    rw [PMF.map_apply]
    simp only [unif_apply]
    split_ifs with c
    · subst c
      have : ∀ r : K → V, (D = Function.extend p (D ∘ p) r) ↔ ∃ w : Z → V, Function.extend p w D = r := fun r => by
        constructor
        · intro h
          refine ⟨r ∘ p, ?_⟩
          have := e.left_inv (D ∘ p, r)
          have h2 := congrArg Prod.snd this
          simp only [e] at h2
          rw [← h] at h2; exact h2
        · rintro ⟨w, rfl⟩
          have := congrArg Prod.fst (e.right_inv (D, w))
          simp only [e] at this
          exact this.symm
      simp only [this]
      rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have inj : Injective fun w : Z → V => Function.extend p w D := fun w w' h => by
        have := congrArg (· ∘ p) h; simpa only [comp] using this
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ inj]
      congr 1; ext r; simp
    · refine ENNReal.tsum_eq_zero.2 fun r => if_neg fun h => c ?_
      rw [h, comp]
  have nZ : (Fintype.card (Z → V) : ℝ≥0∞) ≠ 0 := by simp
  have tZ : (Fintype.card (Z → V) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have plain : (unif (Z → V)).bind (fun b => (unif (K → V)).map (Function.extend p b)) = unif (K → V) := by
    ext D
    rw [PMF.bind_apply, tsum_eq_single (D ∘ p) (fun b hb => by rw [one, if_neg hb, mul_zero]), one, if_pos rfl, unif_apply, unif_apply,
      ← mul_assoc, ENNReal.inv_mul_cancel nZ tZ, one_mul]
  have mass : (unif (K → V)).toOuterMeasure {D | t (D ∘ p)} = (unif (Z → V)).toOuterMeasure {b | t b} := by
    conv_lhs => rw [← plain]
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun b => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases c : t b
    · rw [Set.indicator_of_mem (show b ∈ {b | t b} from c), show Function.extend p b ⁻¹' {D | t (D ∘ p)} = Set.univ from
        Set.eq_univ_of_forall fun r => by simpa [comp] using c]
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]
    · rw [Set.indicator_of_notMem (show b ∉ {b | t b} from c), show Function.extend p b ⁻¹' {D | t (D ∘ p)} = ∅ from
        Set.eq_empty_of_forall_notMem fun r => by simpa [comp] using c]
      simp
  have nz : (unif (Z → V)).toOuterMeasure {b | t b} ≠ 0 :=
    event_ne_zero_iff.2 ⟨ht.choose, ht.choose_spec, PMF.mem_support_uniformOfFintype _⟩
  ext D
  rw [PMF.bind_apply, tsum_eq_single (D ∘ p) (fun b hb => by rw [one, if_neg hb, mul_zero]), one, if_pos rfl, given_apply nz,
    given_apply (mass ▸ nz), mass, unif_apply, unif_apply]
  split_ifs
  · rw [mul_right_comm, ← mul_assoc, ENNReal.inv_mul_cancel nZ tZ, one_mul]
  · simp

/-- The blocks as one table of bytes. -/
def flatB : _root_.RangeKeys.Sampler.Blocks ≃ (Spots → Fin 256) where
  toFun := spread
  invFun f := (fun i j c => f (.inl (i, j, c)), fun i j c => f (.inr (i, j, c)))
  left_inv _ := rfl
  right_inv f := funext fun z => by rcases z with z | z <;> rfl

theorem given_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (t : β → Prop) (ht : ∃ b, t b) :
    (given (unif α) (fun a => t (e a))).map e = given (unif β) t := by
  have m : (unif β).toOuterMeasure {b | t b} = (unif α).toOuterMeasure {a | t (e a)} := by
    rw [← unif_map_equiv e, PMF.toOuterMeasure_map_apply]; rfl
  have nz : (unif β).toOuterMeasure {b | t b} ≠ 0 :=
    event_ne_zero_iff.2 ⟨ht.choose, ht.choose_spec, PMF.mem_support_uniformOfFintype _⟩
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) (fun a ha => if_neg fun h => ha (by rw [h]; simp)), if_pos (by simp),
    given_apply nz, given_apply (m ▸ nz), m, unif_apply, unif_apply, Fintype.card_congr e]
  simp

theorem drawServes : Code.Serves := fun Y hY lab x => by
  intro a hx
  obtain ⟨p, hp, sp, e⟩ := reorders Y hY a
  refine ⟨p, sp, ?_⟩
  have sh : ∀ b, (_root_.RangeKeys.Sampler.dealing Y.G Y.row 8).shape a b =
      _root_.RangeKeys.Sampler.shapeOf (Y.rowWeights a.val).1 (Y.rowWeights a.val).2 b := fun b => by
    show (if a.val < Y.G.ks then _ else _) = _
    unfold Setting.rowWeights; split <;> rfl
  have e' : ∀ D, Y.sam a D = _root_.RangeKeys.Sampler.shapeOf (Y.rowWeights a.val).1 (Y.rowWeights a.val).2 (flatB.symm (D ∘ p)) :=
    fun D => (e D).trans (sh _)
  refine (@_root_.RangeKeys.Sampler.unif_subtype Bits _ _ (Y.sam a · = x) _
    (fun b => or_iff_left fun no : ∀ b', Y.sam a b' ≠ x => hx.elim no) _ ⟨⟨hx.choose, .inl hx.choose_spec⟩⟩).trans ?_
  obtain ⟨D₀, h₀⟩ := hx
  have hx' : ∃ b, _root_.RangeKeys.Sampler.shapeOf (Y.rowWeights a.val).1 (Y.rowWeights a.val).2 b = x := ⟨_, (e' D₀).symm.trans h₀⟩
  rw [_root_.RangeKeys.Sampler.back_eq _ _ x hx']
  let t : (Spots → Fin 256) → Prop := fun f =>
    _root_.RangeKeys.Sampler.shapeOf (Y.rowWeights a.val).1 (Y.rowWeights a.val).2 (flatB.symm f) = x
  have ht : ∃ f, t f := ⟨D₀ ∘ p, (e' D₀).symm.trans h₀⟩
  have s := scatter p hp t ht
  have g := given_equiv flatB t ht
  rw [← g, PMF.bind_map] at s
  have l : (fun D : Bits => Y.sam a D = x) = fun D => t (D ∘ p) := funext fun D => by rw [e']
  rw [l]
  convert s.symm using 1; rfl

end Refine.RangeKeys.Code
