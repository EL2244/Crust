import Pingo.Scores.Proof.Twist.Plan
import Pingo.Scores.Proof.Shells
import Glaze.Witness.Haar

/-! # Lemma R: the rotation behind the words is exact

A product of factors, each of which sends its first place to a uniform direction and reads its own coins alone, sends each unit
vector to a uniform one (Stewart, 1980). The proof is by induction on the length. -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Classical Glaze
open scoped ENNReal RealInnerProductSpace

section General
variable {n : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The unit vector at place `i`. -/
abbrev axis (i : Fin n) : Vec n := EuclideanSpace.single i 1
/-- The reflection that sends `v` to its negative. -/
abbrev house (v : Vec n) : Vec n ≃ₗᵢ[ℝ] Vec n := (ℝ ∙ v)ᗮ.reflection
/-- The map fixes the places below `t`. -/
def Fixes (t : ℕ) (Q : Vec n ≃ₗᵢ[ℝ] Vec n) : Prop := ∀ i : Fin n, i.val < t → Q (axis i) = axis i
/-- The measure is invariant under the maps that fix the places below `t`. -/
def Invariant (t : ℕ) (ν : Measure (Vec n)) : Prop := ∀ Q : Vec n ≃ₗᵢ[ℝ] Vec n, Fixes t Q → ν.map Q = ν

theorem house_apply (v y : Vec n) : house v y = y - (2 * (⟪v, y⟫ / ‖v‖ ^ 2)) • v := by
  rw [house, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, two_mul, add_smul, two_smul]
  rfl

theorem measurable_house : Measurable fun p : Vec n × Vec n => house p.1 p.2 := by
  simp only [house_apply]; fun_prop

theorem house_of_inner {v y : Vec n} (h : ⟪v, y⟫ = 0) : house v y = y := by rw [house_apply, h]; simp

theorem house_comm {R : Vec n ≃ₗᵢ[ℝ] Vec n} {v : Vec n} (h : R v = v) (y : Vec n) : R (house v y) = house v (R y) := by
  rw [house_apply, house_apply, map_sub, map_smul, h, ← R.inner_map_map v y, h]

theorem Fixes.trans {t : ℕ} {Q R : Vec n ≃ₗᵢ[ℝ] Vec n} (h : Fixes t Q) (h' : Fixes t R) : Fixes t (Q.trans R) := fun i hi => by
  rw [LinearIsometryEquiv.trans_apply, h i hi, h' i hi]

/-- A mean over an invariant measure reads the map only at the place `t`. -/
theorem lintegral_fixes {t : Fin n} {ν : Measure (Vec n)} (hν : Invariant (t + 1) ν) {G : Vec n ≃ₗᵢ[ℝ] Vec n} (hG : Fixes t G)
    {f : Vec n → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f (G y) ∂ν = ∫⁻ y, f (house (axis t - G (axis t)) y) ∂ν := by
  set K := house (axis t - G (axis t))
  have k : K (axis t) = G (axis t) := Submodule.reflection_sub (G.norm_map _).symm
  have fx : Fixes (t + 1) (G.trans K) := fun i hi => by
    rw [LinearIsometryEquiv.trans_apply]
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with e | l
    · rw [Fin.ext e, ← k]; exact Submodule.reflection_reflection _ _
    · rw [hG i l]
      refine house_of_inner ?_
      have z : ⟪axis t, axis i⟫ = 0 := by
        rw [EuclideanSpace.inner_single_left]; simp [(Fin.ne_of_gt l : t ≠ i)]
      rw [inner_sub_left, z, ← hG i l, G.inner_map_map, z, sub_zero]
  have m : Measurable fun y => f (K y) := hf.comp K.continuous.measurable
  rw [← hν _ fx, lintegral_map m (G.trans K).continuous.measurable, hν _ fx]
  exact lintegral_congr fun y => by rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_reflection]

/-- One factor: it fixes the places below `t`, and sends the place `t` to an invariant direction. -/
structure Step (t : Fin n) (ξ : Measure X) (F : X → Vec n ≃ₗᵢ[ℝ] Vec n) : Prop where
  meas : Measurable fun p : X × Vec n => F p.1 p.2
  fix : ∀ x, Fixes t (F x)
  inv : Invariant t (ξ.map fun x => F x (axis t))

theorem Step.invariant {t : Fin n} {ξ : Measure X} {F : X → Vec n ≃ₗᵢ[ℝ] Vec n} (h : Step t ξ F) {ν : Measure (Vec n)}
    [SFinite ν] (hν : Invariant (t + 1) ν) : Invariant t ((ξ.prod ν).map fun p => F p.1 p.2) := fun Q hQ => by
  have mQ := Q.continuous.measurable
  have md : Measurable fun x => F x (axis t) := h.meas.comp (measurable_id.prodMk measurable_const)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mg : Measurable fun d : Vec n => ∫⁻ y, f (house (axis t - d) y) ∂ν :=
    (hf.comp (measurable_house.comp (f := fun p : Vec n × Vec n => (axis t - p.1, p.2)) (by fun_prop))).lintegral_prod_right'
  rw [lintegral_map hf mQ, lintegral_map (f := fun y => f (Q y)) (hf.comp mQ) h.meas, lintegral_map hf h.meas,
    lintegral_prod (fun p : X × Vec n => f (Q (F p.1 p.2))) (hf.comp (mQ.comp h.meas)).aemeasurable,
    lintegral_prod (fun p : X × Vec n => f (F p.1 p.2)) (hf.comp h.meas).aemeasurable]
  calc _ = ∫⁻ x, ∫⁻ y, f (house (axis t - Q (F x (axis t))) y) ∂ν ∂ξ :=
        lintegral_congr fun x => lintegral_fixes hν ((h.fix x).trans hQ) hf
    _ = ∫⁻ d, ∫⁻ y, f (house (axis t - d) y) ∂ν ∂(ξ.map fun x => F x (axis t)).map Q := by
        rw [lintegral_map mg mQ, lintegral_map (f := fun d => ∫⁻ y, f (house (axis t - Q d) y) ∂ν) (mg.comp mQ) md]
    _ = _ := by
        rw [h.inv Q hQ, lintegral_map mg md]
        exact lintegral_congr fun x => (lintegral_fixes hν (h.fix x) hf).symm

theorem measurable_chain {ι : Type} {F : ι → X → Vec n ≃ₗᵢ[ℝ] Vec n} (h : ∀ s, Measurable fun p : X × Vec n => F s p.1 p.2) :
    ∀ l : List ι, Measurable fun p : (ι → X) × Vec n => l.foldr (fun s y => F s (p.1 s) y) p.2
  | [] => measurable_snd
  | s :: l => (h s).comp (f := fun p : (ι → X) × Vec n => (p.1 s, l.foldr (fun s y => F s (p.1 s) y) p.2))
      (((measurable_pi_apply s).comp measurable_fst).prodMk (measurable_chain h l))

theorem invariant_top (ν : Measure (Vec n)) : Invariant n ν := fun Q hQ => by
  have : (Q : Vec n → Vec n) = id := funext fun y => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, hQ _ (Fin.is_lt _)]
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
    simp only [EuclideanSpace.basisFun_apply] at this
    exact this
  rw [this, Measure.map_id]

theorem invariant_chain (a : Vec n) : ∀ (k o : ℕ) (h : o + k = n) (ξ : Fin k → Measure X) [∀ s, IsProbabilityMeasure (ξ s)]
    (F : Fin k → X → Vec n ≃ₗᵢ[ℝ] Vec n), (∀ s : Fin k, Step ⟨o + s, by omega⟩ (ξ s) (F s)) →
    Invariant o ((Measure.pi ξ).map fun ω => (List.finRange k).foldr (fun s y => F s (ω s) y) a)
  | 0, o, h, ξ, _, F, _ => by obtain rfl : o = n := h; exact invariant_top _
  | k + 1, o, h, ξ, _, F, hF => by
    have ih := invariant_chain a k (o + 1) (by omega) (fun s => ξ s.succ) (fun s => F s.succ) fun s => by
      convert hF s.succ using 2; rw [Fin.val_succ]; omega
    have mc : Measurable fun ω : Fin k → X => (List.finRange k).foldr (fun s y => F s.succ (ω s) y) a :=
      (measurable_chain (F := fun s : Fin k => F s.succ) (fun s => (hF s.succ).meas) _).comp
        (f := fun ω : Fin k → X => (ω, a)) (by fun_prop)
    have st := (hF 0).invariant ih
    have mp := measurePreserving_piFinSuccAbove ξ 0
    have e := (((MeasurePreserving.id (ξ 0)).prod ⟨mc, rfl⟩).comp mp).map_eq
    simp only [Fin.zero_succAbove] at e
    rw [← e, Measure.map_map (hF 0).meas ((measurable_id.prodMap mc).comp mp.measurable)] at st
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact st

/-- An invariant probability on the sphere is the uniform one. -/
theorem eq_sphereLaw {ν : Measure (Vec n)} [IsProbabilityMeasure ν] (h : Invariant 0 ν) (one : ∀ᵐ y ∂ν, ‖y‖ = 1) :
    ν = sphereLaw n := by
  obtain ⟨_, hH, hm⟩ := Witness.haar_exists n
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  calc ∫⁻ y, f y ∂ν = ∫⁻ g, ∫⁻ y, f (Unitary.linearIsometryEquiv g y) ∂ν ∂Witness.haarRot n := by
        have : ∀ g : Witness.Rot n, ∫⁻ y, f (Unitary.linearIsometryEquiv g y) ∂ν = ∫⁻ y, f y ∂ν := fun g => by
          rw [← lintegral_map hf (Unitary.linearIsometryEquiv g).continuous.measurable, h _ fun _ hi => absurd hi (Nat.not_lt_zero _)]
        simp [this]
    _ = ∫⁻ y, ∫⁻ g, f (Unitary.linearIsometryEquiv g y) ∂Witness.haarRot n ∂ν :=
        lintegral_lintegral_swap (f := fun (g : Witness.Rot n) (y : Vec n) => f (Unitary.linearIsometryEquiv g y))
          (hf.comp hm).aemeasurable
    _ = ∫⁻ _y, ∫⁻ z, f z ∂sphereLaw n ∂ν := lintegral_congr_ae (one.mono fun y hy => by
        rw [← forcedDirection n _ _ _ hH hm y hy, lintegral_map hf (by exact hm.comp (measurable_id.prodMk measurable_const))])
    _ = _ := by simp

theorem map_eq_sphereLaw (τ : Measure X) [IsProbabilityMeasure τ] (R : X → Vec n ≃ₗᵢ[ℝ] Vec n)
    (mr : Measurable fun p : X × Vec n => R p.1 p.2) {a : Vec n} (ha : ‖a‖ = 1) (h : Invariant 0 (τ.map (R · a))) :
    τ.map (R · a) = sphereLaw n := by
  have ma : Measurable fun ω => R ω a := by exact mr.comp (measurable_id.prodMk measurable_const)
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := τ) ma.aemeasurable).2 inferInstance
  refine eq_sphereLaw h ?_
  rw [ae_map_iff ma.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  exact .of_forall fun ω => by rw [LinearIsometryEquiv.norm_map, ha]

theorem map_cond (μ : Measure X) {f : X → Y} (hf : Measurable f) {s : Set Y} (hs : MeasurableSet s) :
    (μ[|f ⁻¹' s]).map f = (μ.map f)[|s] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable, Measure.restrict_map hf hs, Measure.map_apply hf hs]

/-- The direction of an invariant vector, given that it is long. -/
theorem invariant_direction {t : ℕ} {ν : Measure (Vec n)} (h : Invariant t ν) (c : ℝ) :
    Invariant t ((ν[|{x | c ≤ ‖x‖}]).map fun x => ‖x‖⁻¹ • x) := fun Q hQ => by
  have ms : MeasurableSet {x : Vec n | c ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have mQ := Q.continuous.measurable
  have e : (ν[|{x | c ≤ ‖x‖}]).map Q = ν[|{x | c ≤ ‖x‖}] := by
    have := map_cond ν mQ ms
    rwa [h Q hQ, show Q ⁻¹' {x | c ≤ ‖x‖} = {x | c ≤ ‖x‖} by ext x; simp] at this
  conv_rhs => rw [← e]
  rw [Measure.map_map mQ (by fun_prop), Measure.map_map (by fun_prop) mQ]
  congr 1; funext x; simp

/-- The sign at one place. -/
def flip (t : Fin n) (b : Prop) : Vec n ≃ₗᵢ[ℝ] Vec n := if b then house (axis t) else .refl ℝ _

theorem flip_apply (t : Fin n) (b : Prop) (y : Vec n) (i : Fin n) : flip t b y i = if i = t ∧ b then -y i else y i := by
  unfold flip
  by_cases hb : b
  · rw [if_pos hb, house_apply, EuclideanSpace.inner_single_left]
    by_cases e : i = t
    · subst e; simp [hb]; ring
    · simp [e]
  · simp [hb]

theorem flip_of_zero {t : Fin n} (b : Prop) {v : Vec n} (h : v t = 0) : flip t b v = v := by
  ext i; rw [flip_apply]; split_ifs with c
  · rw [c.1, h, neg_zero]
  · rfl

theorem foldr_trans (H : Fin n → Vec n ≃ₗᵢ[ℝ] Vec n) (D : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) :
    ∀ l : List (Fin n), l.foldr (fun t O => O.trans (H t)) D y = l.foldr (fun t z => H t z) (D y)
  | [] => rfl
  | t :: l => congrArg (H t) (foldr_trans H D y l)

theorem foldr_flip (b : Fin n → Prop) (y : Vec n) (i : Fin n) : ∀ l : List (Fin n), l.Nodup →
    l.foldr (fun t z => flip t (b t) z) y i = if i ∈ l ∧ b i then -y i else y i
  | [], _ => by simp
  | t :: l, h => by
    rw [List.foldr_cons, flip_apply, foldr_flip b y i l h.of_cons]
    by_cases e : i = t
    · subst e; simp [(List.nodup_cons.1 h).1]
    · simp [e]

variable {v : Fin n → Vec n} (hv : ∀ s i, i < s → v s i = 0)
include hv
theorem flip_foldr (t : Fin n) (b : Prop) (z : Vec n) : ∀ l : List (Fin n), (∀ s ∈ l, t < s) →
    l.foldr (fun s z => house (v s) z) (flip t b z) = flip t b (l.foldr (fun s z => house (v s) z) z)
  | [], _ => rfl
  | s :: l, h => by
    rw [List.foldr_cons, List.foldr_cons, flip_foldr t b z l fun s' hs => h s' (List.mem_cons_of_mem _ hs),
      house_comm (flip_of_zero b (hv s t (h s List.mem_cons_self)))]

theorem foldr_gather (b : Fin n → Prop) (y : Vec n) : ∀ l : List (Fin n), l.Pairwise (· < ·) →
    l.foldr (fun s z => house (v s) z) (l.foldr (fun t z => flip t (b t) z) y) =
      l.foldr (fun s z => house (v s) (flip s (b s) z)) y
  | [], _ => rfl
  | t :: l, h => by
    simp only [List.foldr_cons]
    rw [flip_foldr hv t _ _ l (List.pairwise_cons.1 h).1, foldr_gather b y l h.of_cons]
end General

/-! ## The factors of the rotation -/

/-- The computed sign of vector `t` is one. -/
def Plus (t : Fin 257) (w : Reals) : Prop := 0 ≤ Game.Spec.vector t (words w) t
/-- The exact mirror of vector `t`. -/
def mirrorOf (t : Fin 257) (w : Reals) : Vec 257 := ideal t w + (if Plus t w then ‖ideal t w‖ else -‖ideal t w‖) • axis t
/-- Factor `t`: the sign at place `t`, then the reflection. -/
def factor (t : Fin 257) (w : Reals) : Vec 257 ≃ₗᵢ[ℝ] Vec 257 := (flip t (Plus t w)).trans (house (mirrorOf t w))

theorem sign_eq (ω : Fin 257 → Reals) (t : Fin 257) : (computed ω).sign t = if Plus t (ω t) then (1 : ℤ) else -1 := by
  by_cases h : Plus t (ω t)
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

theorem sign_iff (ω : Fin 257 → Reals) (t : Fin 257) : (computed ω).sign t = 1 ↔ Plus t (ω t) := by
  rw [sign_eq]
  split_ifs with h <;> simp [h]

theorem mirror'_eq (ω : Fin 257 → Reals) (t : Fin 257) : mirror' ω t = mirrorOf t (ω t) := by
  have e : ((computed ω).sign t : ℝ) * ‖ideal t (ω t)‖ = if Plus t (ω t) then ‖ideal t (ω t)‖ else -‖ideal t (ω t)‖ := by
    rw [sign_eq]; split_ifs <;> simp
  rw [mirror', mirrorOf, e]
  generalize (if Plus t (ω t) then ‖ideal t (ω t)‖ else -‖ideal t (ω t)‖) = s
  congr 1; ext i; by_cases h : i = t <;> simp [h]

theorem mirrorOf_zero (t : Fin 257) (w : Reals) {i : Fin 257} (h : i < t) : mirrorOf t w i = 0 := by
  have a : ideal t w i = 0 := if_neg (not_le.2 h)
  rw [mirrorOf]
  generalize (if Plus t w then ‖ideal t w‖ else -‖ideal t w‖) = s
  simp [a, h.ne]

theorem rot_apply (ω : Fin 257 → Reals) (y : Vec 257) : rot ω y = (List.finRange 257).foldr (fun s z => factor s (ω s) z) y := by
  rw [rot, foldr_trans fun t => (ℝ ∙ mirror' ω t)ᗮ.reflection]
  simp only [mirror'_eq]
  refine Eq.trans (congrArg (List.foldr _ · _) ?_) (foldr_gather (v := fun s => mirrorOf s (ω s))
    (fun s i h => mirrorOf_zero s _ h) (fun s => Plus s (ω s)) y _ (List.pairwise_lt_finRange 257))
  ext i
  rw [foldr_flip _ _ _ _ (List.nodup_finRange 257), LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : Plus i (ω i)
  · simp [(sign_iff ω i).2 h, h]
  · simp [mt (sign_iff ω i).1 h, h]

theorem factor_axis (t : Fin 257) (w : Reals) (h : ideal t w ≠ 0) : factor t w (axis t) = ‖ideal t w‖⁻¹ • ideal t w := by
  have n0 := norm_ne_zero_iff.2 h
  set s := if Plus t w then ‖ideal t w‖ else -‖ideal t w‖ with hs
  have r : house (mirrorOf t w) (ideal t w) = -(s • axis t) := by
    rw [mirrorOf, ← hs, ← sub_neg_eq_add]
    refine Submodule.reflection_sub ?_
    rw [norm_neg, norm_smul, hs]; split_ifs <;> simp
  have f : flip t (Plus t w) (axis t) = ‖ideal t w‖⁻¹ • -(s • axis t) := by
    ext i
    rw [flip_apply]
    by_cases e : i = t
    · subst e; rw [hs]; by_cases p : Plus i w <;> simp [p, n0]
    · clear_value s; simp [e]
  rw [factor, LinearIsometryEquiv.trans_apply, f, map_smul, ← r, Submodule.reflection_reflection]

theorem slack_lt : slack < 1 := by unfold slack; norm_num
theorem len_pos_stewart (t : Fin 257) : 0 < len t := Nat.sub_pos_of_lt t.2
theorem edge_pos (t : Fin 257) : 0 < √(len t) / 2 * (1 - slack) :=
  mul_pos (div_pos (sqrt_pos.2 (Nat.cast_pos.2 (len_pos_stewart t))) two_pos) (sub_pos.2 slack_lt)

theorem wide_prob (hw : WordLaw) (hi : IdealLaw) (t : Fin 257) : IsProbabilityMeasure ((base t)[|wide t]) := by
  haveI := (hw.2.2.2.2 t).1
  haveI := chiLaw_prob (len_pos_stewart t)
  refine cond_isProbabilityMeasure fun z => ?_
  have c := edge_pos t
  have a := Proof.tail_lt (len_pos_stewart t) c.le (lt_add_one _)
  have e : base t (wide t) = chiLaw (len t) (Set.Ici (√(len t) / 2 * (1 - slack))) := by
    rw [← (hi t).2.1, Measure.map_apply (hi t).1.norm measurableSet_Ici]; rfl
  have b : tail (len t) (√(len t) / 2 * (1 - slack)) = 0 := by
    rw [tail, measureReal_def, measure_mono_null Set.Ioi_subset_Ici_self (e ▸ z), ENNReal.toReal_zero]
  exact (b ▸ a).not_ge measureReal_nonneg

theorem step_factor (hw : WordLaw) (hi : IdealLaw) (t : Fin 257) : Step t ((base t)[|wide t]) (factor t) := by
  have mi := (hi t).1
  have mw : Measurable words := Measurable.of_eval fun j => hw.2.1.comp (measurable_pi_apply j)
  have mp : MeasurableSet {w | Plus t w} :=
    mw (MeasurableSet.of_discrete (s := {x | 0 ≤ Game.Spec.vector t x t}))
  have mm : Measurable (mirrorOf t) := mi.add ((Measurable.ite mp mi.norm mi.norm.neg).smul_const _)
  have mf : Measurable fun p : Reals × Vec 257 => flip t (Plus t p.1) p.2 := by
    have : (fun p : Reals × Vec 257 => flip t (Plus t p.1) p.2) = fun p => if Plus t p.1 then house (axis t) p.2 else p.2 :=
      funext fun p => by unfold flip; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (measurable_fst mp) ((house (axis t)).continuous.measurable.comp measurable_snd) measurable_snd
  refine ⟨measurable_house.comp (f := fun p : Reals × Vec 257 => (mirrorOf t p.1, flip t (Plus t p.1) p.2))
    ((mm.comp measurable_fst).prodMk mf), fun w i h => ?_, ?_⟩
  · rw [factor, LinearIsometryEquiv.trans_apply, flip_of_zero _ (by simp [(Fin.ne_of_gt h : t ≠ i)])]
    refine house_of_inner ?_
    rw [EuclideanSpace.inner_single_right, mirrorOf_zero t w h]; simp
  · have ms : MeasurableSet {x : Vec 257 | √(len t) / 2 * (1 - slack) ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
    have inv := invariant_direction (t := t) (ν := (base t).map (ideal t)) (fun Q hQ => (hi t).2.2 Q hQ) (√(len t) / 2 * (1 - slack))
    rw [← map_cond _ mi ms, Measure.map_map (by fun_prop) mi] at inv
    have e : (fun w => factor t w (axis t)) =ᵐ[(base t)[|wide t]] (fun x : Vec 257 => ‖x‖⁻¹ • x) ∘ ideal t :=
      ae_cond_of_forall_mem (mi ms) fun w hw => factor_axis t w (norm_pos_iff.1 ((edge_pos t).trans_le hw))
    rw [Measure.map_congr e]
    exact inv

theorem rotExact_of (hw : WordLaw) (hi : IdealLaw) : RotExact := by
  haveI := wide_prob hw hi
  have mc := measurable_chain (fun t => (step_factor hw hi t).meas) (List.finRange 257)
  have mr : Measurable fun p : (Fin 257 → Reals) × Vec 257 => rot p.1 p.2 := by simp only [rot_apply]; exact mc
  refine ⟨inferInstance, fun a ha => map_eq_sphereLaw _ rot mr ha ?_, mr⟩
  simp only [rot_apply]
  exact invariant_chain a 257 0 rfl _ factor fun s => by
    have e : (⟨0 + s, by omega⟩ : Fin 257) = s := Fin.ext (Nat.zero_add _)
    rw [e]; exact step_factor hw hi s

end Pingo.Scores.Twist
