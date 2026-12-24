import RimeCapped.Proof.Copy.Mixed
/-! # The late box that knows the piece and the late box with a copy -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {x φ : Centre} {b : Books ρ}

/-- The weight of z on the coset of w, before it is normalised. -/
def weightOn (A : Mat) (V u : Centre) (w : Vec 6 Fq) (z : Pair) : ℝ≥0∞ := ind (image A z = w) * .ofReal (bell V (cast z - u))
/-- The least factor that normalises a coset. -/
def least (κ : Choice) : ℝ≥0∞ := .ofReal ((1 + κ.ε) / q ^ 1536)⁻¹
theorem mass_between (F : Fit ρ κ) (G : Good ρ κ A) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (u : Centre) (I : Places ρ.m) (w : Vec 6 Fq)
    (z : Pair) : least κ * weightOn A (lowered e I) u w z ≤ onCoset e A u I w z ∧
      onCoset e A u I w z ≤ .ofReal κ.e1 * least κ * weightOn A (lowered e I) u w z := by
  rw [onCoset_apply F G h0 h1, weightOn, least]
  split_ifs with c
  swap
  · simp [ind_neg c]
  have lo := le_cosetReal F G (F.above h0 h1 I) u w
  have hi := cosetReal_le F G (F.above h0 h1 I) u w
  have pos := cosetReal_pos F G (F.above h0 h1 I) u w
  have e0 := F.smoothing.2.1.1
  have e1 := sub_pos.2 F.eps_lt_one
  have hQ := qpow_pos
  have nn := bell_nonneg (lowered e I) (cast z - u)
  generalize (q : ℝ) ^ 1536 = Q at lo hi hQ ⊢
  have k : κ.e1 * ((1 + κ.ε) / Q)⁻¹ = ((1 - κ.ε) / Q)⁻¹ := by rw [Choice.e1]; field_simp
  rw [ind_pos c, one_mul, ← ENNReal.ofReal_mul (zero_le_one.trans F.one_le_e1), k, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul (bell _ _)]
  constructor <;> refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ ?_ ?_) nn)
  exacts [pos, hi, by positivity, lo]

/-- The number of responses that may still leave. -/
def spare (b : Books ρ) : ℕ := ρ.Qa - b.next + #b.slots
theorem near_late (F : Fit ρ κ) (G : Good ρ κ A) (x φ : Centre) (p : Box.Player ρ Prop) : ∀ T b e, Tidy b e →
    known A x φ p T b e ≤ .ofReal κ.e1 ^ spare b * mixed A x φ p T b e ∧
      mixed A x φ p T b e ≤ .ofReal κ.e1 ^ spare b * known A x φ p T b e := by
  have one : (1 : ℝ≥0∞) ≤ .ofReal κ.e1 := ENNReal.one_le_ofReal.2 F.one_le_e1
  refine copy_induction F A x φ (M := fun p T b e => known A x φ p T b e ≤ .ofReal κ.e1 ^ spare b * mixed A x φ p T b e ∧
    mixed A x φ p T b e ≤ .ofReal κ.e1 ^ spare b * known A x φ p T b e) ?_ ?_ ?_ ?_ ?_ p
  · intro a T b e
    rw [mixed_ret, show known A x φ (.ret a) T b e = ind a from worth_ret ..]
    exact ⟨le_mul_of_one_le_left' (one_le_pow₀ one), le_mul_of_one_le_left' (one_le_pow₀ one)⟩
  · intro p T b e β l p' T' b' e' _ eq eq' ih
    have s (a) (ha : a ∈ l.support) : spare (b' a) = spare b := by rw [spare, (ih a ha).1.next, (ih a ha).1.slots, spare]
    rw [mixed_mix eq fun a ha => (ih a ha).1, eq', ← mean_mul, ← mean_mul]
    exact ⟨mean_mono _ fun a ha => s a ha ▸ (ih a ha).2.1, mean_mono _ fun a ha => s a ha ▸ (ih a ha).2.2⟩
  · intro p p' T b e t o eq eq' ih
    have s : spare (b.opened 1) = spare b := by
      have := o.1
      rw [spare, spare, Books.card_opened t.sound.below, show (b.opened 1).next = b.next + 1 from rfl]; omega
    rwa [mixed_slot F t o eq, eq', ← s]
  · intro p p' T b e ℓ t o eq eq' ih
    have s : spare (b.closed {ℓ}) ≤ spare b := by rw [spare, spare, ← Books.card_closed o]; exact Nat.le_succ _
    rw [mixed_close F t o eq, eq']
    exact ⟨ih.1.trans (mul_le_mul_left (pow_le_pow_right₀ one s) _), ih.2.trans (mul_le_mul_left (pow_le_pow_right₀ one s) _)⟩
  intro p p' T b e j u c I w t hu o hc eq eq' ih
  have s : spare b = spare (b.answered u.slot I c) + 1 := by rw [spare, spare, ← Books.card_answered o.2 I c]; rfl
  set h := turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ with hh
  have total (k : ℝ≥0∞) : ∫⁻ ω, ∫⁻ ξ, ∑' z, k * weightOn A (lowered ρ.η I) (centreOf ρ c φ (slotsOf x ω u.slot) (ω.at true j)) w z *
      onTape false A φ 0 ω (p' z) T (b.answered u.slot I c) e (poolOf x b ξ + slotsOf x ω u.slot - usedOf I c φ z, slotsOf x ω)
      ∂standard ∂tapes ρ = ∑' z, k * weightOn A (lowered 0 I) h w z * mixed A x φ (p' z) T (b.answered u.slot I c) e := by
    have m (z : Pair) := (measurable_weighted (A := A) (x := x) (φ := φ) (p := p' z) (T := T) (b := b) (e := e) I c z u.slot j
      (b.answered u.slot I c)).const_mul (k * ind (image A z = w))
    simp only [weightOn, mul_assoc k, mul_assoc (ind _)]
    simp only [← mul_assoc k (ind _)]
    refine (lintegral_congr fun ω => lintegral_tsum fun z => ((m z).comp measurable_prodMk_left).aemeasurable).trans ?_
    refine (lintegral_tsum fun z => (m z).lintegral_prod_right'.aemeasurable).trans (tsum_congr fun z => ?_)
    have m' := measurable_weighted (A := A) (x := x) (φ := φ) (p := p' z) (T := T) (b := b) (e := e) I c z u.slot j
      (b.answered u.slot I c)
    refine (lintegral_congr fun ω => lintegral_const_mul _ (m'.comp measurable_prodMk_left)).trans ?_
    exact (lintegral_const_mul _ m'.lintegral_prod_right').trans (congrArg _ (mixed_release F t hu o hc I z))
  have copy := mass_between F G F.shares.2.2.1 le_rfl (I := I) (w := w)
  have own := mass_between F G le_rfl F.shares.2.2.1 h I w
  have lo : ∑' z, least κ * weightOn A (lowered 0 I) h w z * mixed A x φ (p' z) T (b.answered u.slot I c) e ≤ mixed A x φ p T b e := by
    rw [← total]
    exact lintegral_mono fun ω => lintegral_mono fun ξ =>
      (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (copy _ z).1 _).trans_eq (eq 0 ω (poolOf x b ξ, slotsOf x ω)).symm
  have hi : mixed A x φ p T b e ≤
      ∑' z, .ofReal κ.e1 * least κ * weightOn A (lowered 0 I) h w z * mixed A x φ (p' z) T (b.answered u.slot I c) e := by
    rw [← total]
    exact lintegral_mono fun ω => lintegral_mono fun ξ =>
      (eq 0 ω (poolOf x b ξ, slotsOf x ω)).trans_le (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (copy _ z).2 _)
  rw [eq', s, pow_succ, mean]
  refine ⟨le_trans ?_ (mul_le_mul_right lo _), hi.trans ?_⟩ <;> rw [← ENNReal.tsum_mul_left] <;> refine ENNReal.tsum_le_tsum fun z => ?_
  · exact (mul_le_mul' (own z).2 (ih z).1).trans_eq (by ring)
  · calc _ = .ofReal κ.e1 * (least κ * weightOn A (lowered 0 I) h w z * mixed A x φ (p' z) T (b.answered u.slot I c) e) := by ring
      _ ≤ _ := (mul_le_mul_right (mul_le_mul' (own z).1 (ih z).2) _).trans_eq (by ring)

theorem lateCopy : LateCopy := by
  intro ρ κ F A G x φ p T k known' copied
  have t := Tidy.empty F
  have e : copied = mixed A x φ p T .empty fun _ => none := by
    have m : Measurable fun v : Centre × Tape ρ =>
        onTape false A φ 0 v.2 p T .empty (fun _ => none) (poolOf x (.empty : Books ρ) v.1, slotsOf x v.2) :=
      measurable_late measurable_snd ((measurable_poolOf x _).comp measurable_fst) (measurable_slotsOf measurable_snd)
    refine Eq.trans (lintegral_congr fun v => ?_) (lintegral_prod_symm _ m.aemeasurable)
    rw [run_copy]
    exact onTape_congr F A φ p T t _ _ ⟨(poolOf_empty F x v.1).symm, by simp [Books.empty], fun _ _ => rfl, fun _ _ => rfl⟩
  have hk : ENNReal.ofReal κ.e1 ^ spare (.empty : Books ρ) ≤ k := by
    rw [← ENNReal.ofReal_pow (zero_le_one.trans F.one_le_e1), show spare (.empty : Books ρ) = ρ.Qa from rfl]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans F.one_le_e1) (by linarith [add_one_le_exp (κ.e1 - 1)]) _
  have h := near_late F G x φ p T _ _ t
  rw [e]
  exact ⟨h.1.trans (mul_le_mul_left hk _), h.2.trans (mul_le_mul_left hk _)⟩
end RimeCapped
