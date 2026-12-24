import LowerBounds.Exact.Proof.Attempt
import Common.Regularity.Proof.Plan
/-! # The view of one attempt against its simulation

The law of a view is a mean over the nonce of an indicator. The view reads, for each coefficient, a mark that depends on
the cells of `w` and on one shifted value, so `Pieces` compares it with the view on a uniform `w`, and `SameSizes` then
removes the key from the marks, since shifts do not change the sizes of the pieces. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

/-- A mean over vectors of indices is a mean over the vectors of their images. -/
theorem expect_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {φ : α → β} (hφ : Function.Injective φ)
    {S : Finset β} (hS : ∀ x, x ∈ S ↔ ∃ a, φ a = x) (F : (ι → β) → ℝ) :
    𝔼 v : ι → α, F (fun i => φ (v i)) = 𝔼 y ∈ Fintype.piFinset fun _ => S, F y := by
  refine expect_nbij (fun v i => φ (v i)) (fun v _ => ?_) (fun _ _ => rfl) (fun v _ v' _ h => ?_) fun y hy => ?_
  · exact Fintype.mem_piFinset.2 fun i => (hS _).2 ⟨_, rfl⟩
  · exact funext fun i => hφ (congrFun h i)
  · choose v hv using fun i => (hS _).1 (Fintype.mem_piFinset.1 hy i)
    exact ⟨v, by simp, funext hv⟩

/-- The coefficient `j` of the nonce's range, as an element of `F_q`. -/
def nonceAt (j : Fin 1048576) : Fq := ((-524287 + j.val : ℤ) : Fq)
theorem nonceAt_injective : Function.Injective nonceAt := fun i j h =>
  Fin.ext (span_injOn (-524287) (by norm_num [q]) (mem_range.2 i.2) (mem_range.2 j.2) h)
theorem mem_span_nonce (x : Fq) : x ∈ span (-524287) 1048576 ↔ ∃ j, nonceAt j = x := by
  simp only [span, mem_image, mem_range, nonceAt]
  exact ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j, j.2, e⟩⟩
theorem modq_boxInt (v : Vec 5 (Fin 1048576)) : modq (fun i => (-524287 : ℤ) + (v i).val) = fun i => nonceAt (v i) := by
  funext i; simp [modq, nonceAt]

/-- A chance under the image of a uniform draw is the mean of an indicator. -/
theorem measure_map_unif {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (E : Set β) :
    (((PMF.uniformOfFintype α).map f).toOuterMeasure E).toReal = 𝔼 a, if f a ∈ E then (1 : ℝ) else 0 := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (Set.indicator_le_self _ _ a |>.trans (PMF.coe_le_one _ _)), expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a ∈ E
  · rw [Set.indicator_of_mem (show a ∈ f ⁻¹' E from h), PMF.uniformOfFintype_apply, if_pos h, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
  · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' E from h), if_neg h, ENNReal.toReal_zero, zero_div]

theorem om_le_one {β : Type} (p : PMF β) (E : Set β) : p.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x

theorem measure_bind_unif {α β : Type} [Fintype α] [Nonempty α] (f : α → PMF β) (E : Set β) :
    (((PMF.uniformOfFintype α).bind f).toOuterMeasure E).toReal = 𝔼 a, ((f a).toOuterMeasure E).toReal := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one _ _)),
    expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- The challenge hash and the challenge at the cells `a`. -/
def ctAt (H : Bytes → Out) (mu : Bytes) (a : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode a))
def cAt (H : Bytes → Out) (mu : Bytes) (a : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctAt H mu a))
/-- The view that the marks give. -/
def out (H : Bytes → Out) (mu : Bytes) (x : Vec 6 (ZMod 16) × Vec 5 Bool × Vec 6 (Option Bool)) : View :=
  (x.1, ctAt H mu x.1, x.2.1, x.2.2)

theorem bind_pure' {β γ : Type} (p : PMF β) (F : β → γ) : p.bind (fun b => PMF.pure (F b)) = p.map F :=
  PMF.bind_pure_comp F p

/-- The view of an attempt on the nonce `y`, as marks. -/
def keyedMarks (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) :=
  view hi (fun a i => zMark (scale (cAt H mu a) (modq s.1) i))
    (fun a k => lowMark (scale (cAt H mu a) (modq s.2) k) (scale (cAt H mu a) (modq (low (image A s))) k)) y (A.app y)

theorem law_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) :
    law (Prod.fst <$> attempt (fixedHash H) A s mu) =
      (boxInt 5 (-524287) 1048575).map fun b => out H mu (keyedMarks H A s mu (modq b)) := by
  rw [law_map]
  simp only [attempt, challengeOf, fixedHash, prog_pure_bind, law_sample_bind, law_pure]
  rw [bind_pure', PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b => ?_)
  simp only [Function.comp, out, keyedMarks, view, pattern, ctAt, cAt, highBits_fun, makeHint_fun,
    lowBits_fun, hi, zMark, lowMark, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  rfl

/-- The view of a simulated attempt, as marks: no shift on `z` or on the low part. -/
def flatMarks (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (z : Vec 5 Fq) (u : Vec 6 Fq) :=
  view hi (fun _ _ => zMark 0) (fun a k => lowMark 0 (scale (cAt H mu a) (modq (low t)) k)) z u

theorem law_simulate (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) :
    law (simulate (fixedHash H) t mu) = (boxInt 5 (-524287) 1048575).bind fun b =>
      (PMF.uniformOfFintype (Vec 6 Fq)).map fun u => out H mu (flatMarks H t mu (modq b) u) := by
  simp only [simulate, challengeOf, fixedHash, prog_pure_bind, law_sample_bind, law_pure]
  refine congrArg _ (funext fun b => ?_)
  rw [bind_pure']
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  simp only [out, flatMarks, view, pattern, ctAt, cAt, zMark, lowMark, add_zero, sub_zero, highBits_fun, makeHint_fun]
  rfl

theorem modq_box (v : Vec 5 (Fin (1048575 + 1))) :
    modq (fun i => (-524287 : ℤ) + (v i).val) = fun i => nonceAt (v i) := by
  funext i; simp [modq, nonceAt]

theorem measure_box {β : Type} (G : Vec 5 Fq → β) (E : Set β) :
    (((boxInt 5 (-524287) 1048575).map fun b => G (modq b)).toOuterMeasure E).toReal =
      𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576, if G y ∈ E then (1 : ℝ) else 0 := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.map_comp, measure_map_unif]
  simp only [Function.comp, modq_box]
  exact expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce (fun y => if G y ∈ E then (1 : ℝ) else 0)

theorem measure_box_bind {β : Type} (G : Vec 5 Fq → Vec 6 Fq → β) (E : Set β) :
    (((boxInt 5 (-524287) 1048575).bind fun b => (PMF.uniformOfFintype (Vec 6 Fq)).map fun u => G (modq b) u).toOuterMeasure
      E).toReal = 𝔼 y ∈ Fintype.piFinset fun _ => span (-524287) 1048576, 𝔼 u, if G y u ∈ E then (1 : ℝ) else 0 := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.bind_map, measure_bind_unif]
  simp only [Function.comp, modq_box, measure_map_unif]
  exact expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce
    (fun y => 𝔼 u, if G y u ∈ E then (1 : ℝ) else 0)

theorem oneAttempt_of (pieces : Pieces) (same : SameSizes) (envY : EnvY) (envF : EnvF) : OneAttempt := by
  intro H A s mu h1 h2
  refine ciSup_le fun E => ?_
  rw [law_attempt, law_simulate, measure_box (fun y => out H mu (keyedMarks H A s mu y)),
    measure_box_bind (fun y u => out H mu (flatMarks H (image A s) mu y u))]
  let D : Vec 6 (ZMod 16) × Vec 5 Bool × Vec 6 (Option Bool) → ℝ := fun x => if out H mu x ∈ E then 1 else 0
  have hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1 := fun x => by simp only [D]; split_ifs <;> norm_num
  have key := pieces _ _ _ A (span (-524287) 1048576) hi (fun a i => zMark (scale (cAt H mu a) (modq s.1) i))
    (fun a k => lowMark (scale (cAt H mu a) (modq s.2) k) (scale (cAt H mu a) (modq (low (image A s))) k)) psiY psiF D
    ⟨nonceAt 0, (mem_span_nonce _).2 ⟨0, rfl⟩⟩ (fun a i => z_envelope envY (small_key _ h1 i))
    (fun a k => low_envelope envF (mem_cell hi (a k)) (small_key _ h2 k) (small_low _ _ k)) hD
  rw [same _ _ _ _ _ _ (fun _ _ => zMark 0) _ (fun a k => lowMark 0 (scale (cAt H mu a) (modq (low (image A s))) k))] at key
  · exact key
  · exact fun a i b => (z_card (small_key _ h1 i) b).trans (z_card small_zero b).symm
  · exact fun a k c => low_card (mem_cell hi (a k)) (small_key _ h2 k) small_zero (small_low _ _ k) c

theorem expect_boole {β : Type} (S : Finset β) (P : β → Prop) :
    (𝔼 y ∈ S, if P y then (1 : ℝ) else 0) = #{y ∈ S | P y} / #S := by
  rw [expect_eq_sum_div_card, sum_boole]

theorem card_filter_congr {β : Type} (S : Finset β) (P Q : β → Prop) [DecidablePred Q] (h : ∀ y, P y ↔ Q y) :
    #{y ∈ S | P y} = #{y ∈ S | Q y} :=
  congrArg Finset.card (Finset.ext fun y => by simp only [Finset.mem_filter, h])

theorem hat_le {β : Type} [Fintype β] {psi : Fq → ℝ} {S : Finset Fq} {mark : Fq → β} (h : Envelope psi S mark)
    (x : Fq) : ‖hat S x‖ ≤ #S * psi x := by
  refine le_trans ?_ (h x)
  rw [show hat S x = ∑ b, hat {s ∈ S | mark s = b} x by
    simp only [hat]; exact (Finset.sum_fiberwise S mark _).symm]
  exact norm_sum_le _ _

/-- The values with the high part `a`. -/
def cellSet (a : ZMod 16) : Finset Fq := {w | hi w = a}
theorem mem_cellSet (a : ZMod 16) (s : Fq) : s ∈ cellSet a ↔ hi s = a := by simp [cellSet]

theorem cellMass_of (one : OneMatrix) (envY : EnvY) (envF : EnvF) : CellMass := by
  intro A a share
  have hY := hat_le (z_envelope envY small_zero)
  have hW := fun k => hat_le (low_envelope envF (mem_cellSet (a k)) small_zero
    (show Common.Regularity.Small 0 200704 from ⟨0, by simp, by norm_num⟩))
  have e1 := measure_box (fun y => highBits (A.app y)) {a}
  rw [PMF.toOuterMeasure_apply_singleton] at e1
  rw [e1]
  have key := one A (fun _ => span (-524287) 1048576) (fun k => cellSet (a k))
    (fun _ => ⟨nonceAt 0, (mem_span_nonce _).2 ⟨0, rfl⟩⟩)
  have hcard : (#(span (-524287) 1048576) : ℝ) = 1048576 := by rw [card_span _ (by norm_num [q])]; norm_num
  have hP : ∀ y : Vec 5 Fq, highBits (A.app y) ∈ ({a} : Set (Vec 6 (ZMod 16))) ↔ ∀ k, A.app y k ∈ cellSet (a k) := by
    intro y
    rw [Set.mem_singleton_iff, funext_iff]
    exact forall_congr' fun k => by rw [highBits_form]; exact (mem_cellSet (a k) _).symm
  rw [expect_boole, card_filter_congr _ _ _ hP, Fintype.card_piFinset, Nat.cast_prod]
  refine key.trans ?_
  rw [show share * fine A = ∑ v ∈ univ.erase 0, share * ((∏ k, psiF (v k)) * ∏ i, psiY (adj A v i)) by
    rw [← mul_sum]; rfl]
  refine sum_le_sum fun v _ => ?_
  rw [show share = ∏ k, (#(cellSet (a k)) / q : ℝ) from rfl, ← mul_assoc, ← prod_mul_distrib]
  have nW : ∀ k, 0 ≤ (#(cellSet (a k)) / q : ℝ) * psiF (v k) := fun k => by
    rw [div_mul_eq_mul_div]; exact div_nonneg ((norm_nonneg _).trans (hW k (v k))) (Nat.cast_nonneg _)
  have d0 : ∀ (S : Finset Fq) (x : Fq) (c : ℕ), 0 ≤ ‖hat S x‖ / (c : ℝ) := fun S x c =>
    div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  refine mul_le_mul (prod_le_prod₀ (fun k _ => d0 _ _ _) fun k _ => ?_) (prod_le_prod₀ (fun i _ => d0 _ _ _)
    fun i _ => ?_) (prod_nonneg fun i _ => d0 _ _ _) (prod_nonneg fun k _ => nW k)
  · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num [q])]
    exact hW k (v k)
  · rw [div_le_iff₀ (by rw [hcard]; norm_num), mul_comm]
    exact hY _

/-! ## The same bound for every test with values in [0, 1] -/

/-- The mean of `D` under `μ`. -/
def E {β : Type} (μ : PMF β) (D : β → ℝ) : ℝ := ∑' x, (μ x).toReal * D x

theorem E_map_unif {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (D : β → ℝ) :
    E ((PMF.uniformOfFintype α).map f) D = 𝔼 a, D (f a) := by
  classical
  unfold E
  have hs : ∀ x, ((PMF.uniformOfFintype α).map f x).toReal * D x =
      ∑ a, if f a = x then (Fintype.card α : ℝ)⁻¹ * D x else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by split_ifs <;> simp, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : x = f a
    · rw [if_pos h, if_pos h.symm, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  simp only [hs]
  rw [Summable.tsum_finsetSum fun a _ => summable_of_ne_finset_zero (s := {f a}) fun x hx => by
      rw [mem_singleton] at hx; rw [if_neg fun e => hx e.symm], expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (f a) fun x hx => if_neg fun e => hx e.symm, if_pos rfl, inv_mul_eq_div]

theorem E_bind_unif {α β : Type} [Fintype α] [Nonempty α] (g : α → PMF β) (D : β → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) :
    E ((PMF.uniformOfFintype α).bind g) D = 𝔼 a, E (g a) D := by
  classical
  have summ : ∀ a, Summable fun x => ((g a) x).toReal * D x := fun a =>
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hD x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hD x).2)
      (ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top))
  unfold E
  have hs : ∀ x, (((PMF.uniformOfFintype α).bind g) x).toReal * D x =
      ∑ a, (Fintype.card α : ℝ)⁻¹ * (((g a) x).toReal * D x) := by
    intro x
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_assoc]
  simp only [hs]
  rw [Summable.tsum_finsetSum fun a _ => (summ a).mul_left _, expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [tsum_mul_left, inv_mul_eq_div]

theorem oneAttempt_E (pieces : Pieces) (same : SameSizes) (envY : EnvY) (envF : EnvF) (H : Bytes → Out) (A : Mat)
    (s : Pair) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (D : View → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) :
    |E (law (Prod.fst <$> attempt (fixedHash H) A s mu)) D - E (law (simulate (fixedHash H) (image A s) mu)) D| ≤
      fine A / 2 := by
  rw [law_attempt, law_simulate, boxInt, PMF.monad_map_eq_map, PMF.map_comp, PMF.bind_map, E_map_unif,
    E_bind_unif _ _ hD]
  simp only [Function.comp, E_map_unif, modq_box]
  rw [expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce (fun y => D (out H mu (keyedMarks H A s mu y))),
    expect_pi (φ := nonceAt) nonceAt_injective mem_span_nonce
      (fun y => 𝔼 u, D (out H mu (flatMarks H (image A s) mu y u)))]
  have key := pieces _ _ _ A (span (-524287) 1048576) hi (fun a i => zMark (scale (cAt H mu a) (modq s.1) i))
    (fun a k => lowMark (scale (cAt H mu a) (modq s.2) k) (scale (cAt H mu a) (modq (low (image A s))) k)) psiY psiF
    (fun x => D (out H mu x)) ⟨nonceAt 0, (mem_span_nonce _).2 ⟨0, rfl⟩⟩ (fun a i => z_envelope envY (small_key _ h1 i))
    (fun a k => low_envelope envF (mem_cell hi (a k)) (small_key _ h2 k) (small_low _ _ k)) (fun x => hD _)
  rw [same _ _ _ _ _ _ (fun _ _ => zMark 0) _ (fun a k => lowMark 0 (scale (cAt H mu a) (modq (low (image A s))) k))
    (fun x => D (out H mu x))] at key
  · exact key
  · exact fun a i b => (z_card (small_key _ h1 i) b).trans (z_card small_zero b).symm
  · exact fun a k c => low_card (mem_cell hi (a k)) (small_key _ h2 k) small_zero (small_low _ _ k) c

end LowerBounds.Exact
