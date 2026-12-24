import RimeCapped.Proof.Any.Copy.Mixed
/-! # Any T of N: the late box that knows the piece and the late box with a copy -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ h : ℕ} {A : Mat} {e : ℝ}

theorem lowered_summed (e : ℝ) (I : Places G.ρ.m) : lowered (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) I = widened (h + 1) e I := by
  have : (h : ℝ) + 1 ≠ 0 := by positivity
  refine Prod.ext (funext fun _ => ?_) (funext fun p => ?_) <;> simp only [lowered, widened, var, Row.summed, Nat.cast_add_one]
  · field_simp
  · split_ifs <;> field_simp
theorem above_widened (F : RimeCapped.Fit G.ρ κ) (h0 : 0 ≤ e) (h1 : e ≤ G.ρ.η) (I : Places G.ρ.m) :
    Above κ I (widened (h + 1) e I) := by
  have one : (1 : ℝ) ≤ (h + 1 : ℕ) := Nat.one_le_cast.2 h.succ_pos
  exact (F.above h0 h1 I).mono (fun _ => (one_sub_mul _ _).trans_le (sub_le_sub_right (le_mul_of_one_le_left F.variances.1.le one) _))
    fun p => sub_le_sub_right (le_mul_of_one_le_left (F.var_pos I p).le one) _
theorem mass_between (F : RimeCapped.Fit G.ρ κ) (hA : Good G.ρ κ A) (h0 : 0 ≤ e) (h1 : e ≤ G.ρ.η) (u : Centre) (I : Places G.ρ.m)
    (w : Vec 6 Fq) (z : Pair) :
    least κ * weightOn A (widened (h + 1) e I) u w z ≤ onCoset (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) A u I w z ∧
      onCoset (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) A u I w z ≤ .ofReal κ.e1 * least κ * weightOn A (widened (h + 1) e I) u w z := by
  have ab := above_widened (h := h) F h0 h1 I
  have pos := cosetReal_pos F hA ab u w
  have mass := (ab.positive F).given_apply u pos z
  rw [← lowered_summed] at mass
  rw [show onCoset (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) A u I w z = _ from mass, lowered_summed, weightOn, least]
  split_ifs with c
  swap
  · simp [ind_neg c]
  have lo := le_cosetReal F hA ab u w
  have hi := cosetReal_le F hA ab u w
  have e0 := F.smoothing.2.1.1
  have e1 := sub_pos.2 F.eps_lt_one
  have hQ := qpow_pos
  have nn := bell_nonneg (widened (h + 1) e I) (cast z - u)
  generalize (q : ℝ) ^ 1536 = Q at lo hi hQ ⊢
  have k : κ.e1 * ((1 + κ.ε) / Q)⁻¹ = ((1 - κ.ε) / Q)⁻¹ := by rw [Choice.e1]; field_simp
  rw [ind_pos c, one_mul, ← ENNReal.ofReal_mul (zero_le_one.trans F.one_le_e1), k, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul (bell _ _)]
  constructor <;> refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ ?_ ?_) nn)
  exacts [pos, hi, by positivity, lo]

theorem near_late (F : Fit G κ ℓ) (hA : Good G.ρ κ A) (x φ : Centre) (p : Box.Player G Prop) : ∀ T d g, Tidy d g →
    known A x φ p T d ≤ .ofReal κ.e1 ^ d.spare * mixed A x φ p T d g ∧
      mixed A x φ p T d g ≤ .ofReal κ.e1 ^ d.spare * known A x φ p T d := by
  have R := F.row.1
  have one : (1 : ℝ≥0∞) ≤ .ofReal κ.e1 := ENNReal.one_le_ofReal.2 R.one_le_e1
  have more {a b : ℝ≥0∞} {i j : ℕ} (s : i ≤ j) (l : a ≤ .ofReal κ.e1 ^ i * b) : a ≤ .ofReal κ.e1 ^ j * b :=
    l.trans (mul_le_mul_left (pow_le_pow_right₀ one s) _)
  refine copy_induction F A x φ (M := fun p T d g => known A x φ p T d ≤ .ofReal κ.e1 ^ d.spare * mixed A x φ p T d g ∧
    mixed A x φ p T d g ≤ .ofReal κ.e1 ^ d.spare * known A x φ p T d) ?_ ?_ ?_ ?_ ?_ p
  · intro a T d g
    rw [mixed_ret, show known A x φ (.ret a) T d = ind a from worth_ret ..]
    exact ⟨le_mul_of_one_le_left' (one_le_pow₀ one), le_mul_of_one_le_left' (one_le_pow₀ one)⟩
  · intro p T d g β l p' T' d' eq eq' ih
    rw [mixed_mix eq, eq', ← mean_mul, ← mean_mul]
    exact ⟨mean_mono _ fun a _ => more (ih a).1.spare (ih a).2.1, mean_mono _ fun a _ => more (ih a).1.spare (ih a).2.2⟩
  · intro p p' T d d' g m _ t' o eq eq' ih
    rwa [mixed_slot F t' o eq, eq', ← o.spare]
  · intro p p' T d d' g m t t' o eq eq' ih
    rw [mixed_close F t t' o eq, eq']
    exact ⟨more o.spare ih.1, more o.spare ih.2⟩
  intro p p' T d d' g m n h c I shift w t _ hn hc t' eq eq' ih
  set u := turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ + shift with hu
  set g' : Ledger G := (g.1 - 1, (h + 1, I, c) :: g.2) with hg
  have total (k : ℝ≥0∞) : ∫⁻ ω, ∫⁻ ξ, ∑' z, k * weightOn A (widened (h + 1) G.ρ.η I)
      (centreOf G.ρ c φ (slotsOf x ω m) (ω.cell true n) + shift) w z * onTape false A φ 0 ω (p' z) T (d' z) g'
        (poolOf x g ξ + slotsOf x ω m - takenOf (h + 1) I c φ shift z, slotsOf x ω) ∂standard ∂tapes G =
      ∑' z, k * weightOn A (widened (h + 1) 0 I) u w z * mixed A x φ (p' z) T (d' z) g' := by
    have w' (z : Pair) := measurable_weighted (A := A) (x := x) (φ := φ) (p := p' z) (T := T) (d := d' z) (g := g) (g' := g') (m := m)
      (n := n) (c := c) (widened (h + 1) G.ρ.η I) shift (takenOf (h + 1) I c φ shift z) z
    have w'' (z : Pair) := (w' z).const_mul (k * ind (image A z = w))
    simp only [weightOn, mul_assoc k, mul_assoc (ind _)]
    simp only [← mul_assoc k (ind _)]
    refine (lintegral_congr fun ω => lintegral_tsum fun z => ((w'' z).comp measurable_prodMk_left).aemeasurable).trans ?_
    refine (lintegral_tsum fun z => (w'' z).lintegral_prod_right'.aemeasurable).trans (tsum_congr fun z => ?_)
    refine (lintegral_congr fun ω => lintegral_const_mul _ ((w' z).comp measurable_prodMk_left)).trans ?_
    exact (lintegral_const_mul _ (w' z).lintegral_prod_right').trans
      (congrArg _ (mixed_release F t hn hc h.succ_pos (t' z).1 (t' z).2.1 (t' z).2.2 shift z))
  have copy := mass_between (h := h) R hA R.shares.2.2.1 le_rfl (I := I) (w := w)
  have own := mass_between (h := h) R hA le_rfl R.shares.2.2.1 u I w
  have lo : ∑' z, least κ * weightOn A (widened (h + 1) 0 I) u w z * mixed A x φ (p' z) T (d' z) g' ≤ mixed A x φ p T d g := by
    rw [← total]
    exact lintegral_mono fun ω => lintegral_mono fun ξ =>
      (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (copy _ z).1 _).trans_eq (eq 0 ω (poolOf x g ξ, slotsOf x ω)).symm
  have hi : mixed A x φ p T d g ≤
      ∑' z, .ofReal κ.e1 * least κ * weightOn A (widened (h + 1) 0 I) u w z * mixed A x φ (p' z) T (d' z) g' := by
    rw [← total]
    exact lintegral_mono fun ω => lintegral_mono fun ξ =>
      (eq 0 ω (poolOf x g ξ, slotsOf x ω)).trans_le (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (copy _ z).2 _)
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero (t' 0).2.1.fewer.ne_zero
  have ih' (z : Pair) := And.intro (more (Nat.lt_add_one_iff.1 (hs ▸ (t' z).2.1.fewer)) (ih z).1)
    (more (Nat.lt_add_one_iff.1 (hs ▸ (t' z).2.1.fewer)) (ih z).2)
  rw [eq', hs, pow_succ, mean]
  refine ⟨le_trans ?_ (mul_le_mul_right lo _), hi.trans ?_⟩ <;> rw [← ENNReal.tsum_mul_left] <;> refine ENNReal.tsum_le_tsum fun z => ?_
  · exact (mul_le_mul' (own z).2 (ih' z).1).trans_eq (by ring)
  · calc _ = .ofReal κ.e1 * (least κ * weightOn A (widened (h + 1) 0 I) u w z * mixed A x φ (p' z) T (d' z) g') := by ring
      _ ≤ _ := (mul_le_mul_right (mul_le_mul' (own z).1 (ih' z).2) _).trans_eq (by ring)

theorem lateCopy : LateCopy := by
  intro G κ ℓ F A hA x φ p T k known' copied
  have R := F.row.1
  have t := Tidy.empty F
  have e : copied = mixed A x φ p T .empty (0, []) := by
    have m : Measurable fun v : Centre × Tape G =>
        onTape false A φ 0 v.2 p T .empty (0, []) (poolOf x ((0, []) : Ledger G) v.1, slotsOf x v.2) :=
      measurable_late measurable_snd ((measurable_poolOf x _).comp measurable_fst) (measurable_slotsOf measurable_snd)
    refine Eq.trans (lintegral_congr fun v => ?_) (lintegral_prod_symm _ m.aemeasurable)
    rw [run_copy]
    exact onTape_congr F A φ p T t _ _
      ⟨(poolOf_empty R x v.1).symm, by simp [Desk.Open, Desk.empty, Books.empty], fun _ _ => rfl, fun _ _ => rfl⟩
  have hk : ENNReal.ofReal κ.e1 ^ (Desk.empty : Desk G).spare ≤ k := by
    have s : (Desk.empty : Desk G).spare = holders G * G.ρ.Qa := by
      rw [← F.card_holders, ← smul_eq_mul, ← sum_const]; rfl
    rw [← ENNReal.ofReal_pow (zero_le_one.trans R.one_le_e1), s]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Nat.cast_mul, exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans R.one_le_e1) (by linarith [add_one_le_exp (κ.e1 - 1)]) _
  have h := near_late F hA x φ p T _ _ t
  rw [e]
  exact ⟨h.1.trans (mul_le_mul_left hk _), h.2.trans (mul_le_mul_left hk _)⟩
end RimeCapped.Any
