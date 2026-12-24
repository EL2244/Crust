import Whiteout.Proof.Spectrum
import Whiteout.Statement.Simulator.Scheme
/-! # The integer ledger keeps the budget, and the widths fit -/

noncomputable section
namespace Whiteout
open Common Classical Finset Function MeasureTheory
open scoped Matrix ENNReal
variable {N : ℕ} [NeZero N] {S : Setting N} (hS : S.Valid) {R : Rule N} (hR : R.Valid) (A : Mat)
theorem margin_eq (N : ℕ) : General.Good.margin N N = 5292 * N := by unfold General.Good.margin; rw [if_neg (lt_irrefl _), min_self]; omega

omit [NeZero N] in
theorem f_lt (hS : S.Valid) : S.f < N := hS.2.1.trans_le hS.2.2.1

omit [NeZero N] in
theorem slack_ge (hS : S.Valid) :
    (1 : ℝ) ≤ 49 * S.P.budget - ((N : ℝ) - S.f) * General.Good.bsig N S.f N S.P.budget - 9 * (General.Good.wS N N * 392) := by
  have h1 := (facts hS.1).nums
  have h2 := hS.2.2.2.1
  have := General.Good.margin_ok (SL := N) (B := S.P.budget) (f_lt hS) (by rw [margin_eq]; omega)
  rw [General.Good.wF, if_neg (lt_irrefl _)] at this
  linarith

omit [NeZero N] in
theorem allowance_le (hS : S.Valid) : S.allowance ≤ General.Good.bsig N S.f N S.P.budget := by
  rw [General.Good.bsig, margin_eq]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hS.2.2.2.2.2) _)

theorem weigh_ge (d he x : ℕ) {y : ℝ} (hy : 2 ^ 8 * y ≤ x) :
    (d : ℝ) / 1024 / (he : ℝ) ^ 2 * y ≤ ((64 * x * d ⌈/⌉ he ^ 2 : ℕ) : ℝ) / 2 ^ 24 := by
  rcases Nat.eq_zero_or_pos he with rfl | h0
  · simp
  have hp : 0 < he ^ 2 := by positivity
  have h1 : 64 * x * d ≤ he ^ 2 * (64 * x * d ⌈/⌉ he ^ 2) := le_smul_ceilDiv hp
  have h2 : (64 * x * d : ℝ) ≤ (he : ℝ) ^ 2 * (64 * x * d ⌈/⌉ he ^ 2 : ℕ) := by exact_mod_cast h1
  have hh : (0 : ℝ) < (he : ℝ) ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hh (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hy hd]

theorem val_le (s : Session N) (j : Fin 128) (e : General.Entry Base.Ring.Chal) :
    (led hS hR A).val s j e ≤ (S.charge s j (entry e) : ℝ) / 2 ^ 24 := by
  have hw : (led hS hR A).wt s = (S.P.dilution s.cls : ℝ) / 1024 / ((#s.signers - S.f : ℕ) : ℝ) ^ 2 := by
    rw [dilution_eq]; rfl
  rcases e with _ | _ | c | _
  · simp [General.Led.val, entry, Setting.charge]
  · change (led hS hR A).wt s * 392 ≤ _
    rw [hw]; exact weigh_ge _ _ _ (y := 392) (by norm_num)
  · change (led hS hR A).wt s * Base.Ring.specAt c.1 (Base.Ring.zz j) ≤ _
    rw [hw]; exact weigh_ge _ _ _ (spectrum_ge c j)
  · change (led hS hR A).wt s * 65536 ≤ _
    rw [hw]; exact weigh_ge _ _ _ (y := 65536) (by exact_mod_cast spectrum_big j)

theorem diag (w : Session N → ℝ) (c : Session N → Option Base.Ring.Chal) (b : ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : ∀ j, ∑ s, w s * (led hS hR A).specO (c s) j ≤ b) :
    (b • (led hS hR A).W0 - ∑ s, w s • (led hS hR A).gram (c s)).PosSemidef := by
  let z : Option Base.Ring.Chal → Fin 256 → ℤ := fun o => match o with | none => 0 | some c => c.1
  have hs : ∀ o (j : Fin 128), (led hS hR A).specO o j = Base.Ring.specAt (z o) (Base.Ring.zz j) := by
    rintro (_ | o) j
    · simp [General.Led.specO, z, Base.Ring.specAt]
    · rfl
  have hC : ∀ o, (par hS hR A).CzO o = Base.Ring.mulZ (z o) := by
    rintro (_ | o)
    · exact General.Slots.mulZ_zero.symm
    · rfl
  have := Base.Ring.slot_psd w hw (fun s => z (c s)) b (fun ζ hζ => by
    obtain ⟨j, rfl⟩ := General.Slots.slot_eq hζ
    simpa only [hs] using h j) S.P.σ₁ S.P.σ₂
  simp only [General.Led.gram, hC]
  exact this

omit [NeZero N] in
theorem cls_ok (k : Class N) : Base.Good.ClassOK S.P.σ₁ S.P.σ₂ 1 k (facts hS.1).v1 (facts hS.1).v2 :=
  (facts hS.1).cls k (cls_le hS k).1 (cls_le hS k).2

theorem sound : (led hS hR A).Sound where
  s0_pos := Smoothing.blocks_pos (Nat.cast_pos.2 (facts hS.1).nums.1) (Nat.cast_pos.2 (facts hS.1).nums.2.1)
  dil_pos k := (cls_ok hS k).1
  spec_nonneg _ _ := sq_nonneg _
  Bc_pos := by norm_num [led]
  FL_nonneg := by norm_num [led]
  Bsig_nonneg := Nat.cast_nonneg _
  wS_pos := General.Good.wS_pos NeZero.one_le NeZero.one_le
  wF_pos := by norm_num [led]
  x_pos := one_pos
  slack_nonneg := zero_le_one.trans (slack_ge hS)
  f_le_N := by change S.f ≤ Fintype.card (Fin N); simpa using (f_lt hS).le
  wS_ge s ha _ := by
    have h1 : 1 ≤ #s.2.1 - S.f := by have := ha.1; have := hS.2.1; omega
    have hk : (s.1.2.1 : ℕ) ≤ N := (mem_Icc.1 s.1.2.1.2).2
    exact General.Good.wS_ge NeZero.one_le (General.Good.Valid.dil_lt (cls_valid hS s.1.2.1)) hk h1
      (hk.trans (le_of_le_of_eq (Nat.le_mul_of_pos_right _ h1) (congrArg (· * _) (if_pos hk).symm)))
  wF_ge _ _ h := absurd trivial h
  ok e s h j := by
    have h1 : ((∑ s', S.charge s' j (entry (e s')) + S.charge s j .reserved : ℕ) : ℝ) ≤
        ((2 ^ 24 * General.Good.bsig N S.f N S.P.budget : ℕ) : ℝ) :=
      Nat.cast_le.2 ((h j).trans (Nat.mul_le_mul_left _ (allowance_le hS)))
    have h2 := sum_le_sum fun s' (_ : s' ∈ univ) => val_le hS hR A s' j (e s')
    have h3 := val_le hS hR A s j .reserved
    have h4 : (par hS hR A).resv s = .reserved := if_pos trivial
    rw [← sum_div] at h2
    push_cast at h1
    rw [h4]
    refine (add_le_add h2 h3).trans ?_
    rw [← add_div, div_le_iff₀ (by norm_num)]
    change _ ≤ (General.Good.bsig N S.f N S.P.budget : ℝ) * _
    simp only [entry] at h1 ⊢
    linarith
  filter s t w c k _ h (j : Fin 128) := by
    have h1 := spectrum_ge (c k) j
    have h2 : (spectrum (c k).1 j : ℝ) ≤ ((2 ^ 8 * 392 : ℕ) : ℝ) := Nat.cast_le.2 (hR.2.2.2 s t w _ k h j)
    push_cast at h2
    change Base.Ring.specAt (c k).1 (Base.Ring.zz j) ≤ 392
    linarith
  diag := diag hS hR A

theorem sb_eq (k : Class N) : (wid hS).sb k = Base.Ring.blk √(Base.Good.hide1 S.P.σ₁ 1 k) √(Base.Good.hide2 S.P.σ₂ 1 k) := by
  rw [← hide₁_eq, ← hide₂_eq]; rfl

theorem Dm_eq (k : Class N) {g : ℕ} (hg : 1 ≤ g) :
    ((par hS hR A).Dm k g).toMeasure = AdaptiveHints.Proof.D (fun i => √(g : ℝ) * (wid hS).sb k i) 0 := by
  refine (Base.Ring.Dpmf_toMeasure _ _ (mul_pos (General.Slots.rt_pos g) (var_pos hS k).1) (mul_pos (General.Slots.rt_pos g) (var_pos hS k).2)).trans ?_
  congr 1
  funext i
  rw [General.Slots.rt_eq hg]
  rcases i with i | i <;> rfl

theorem widths_one {p σ B : ℕ} (hp : 0 < p) (hσ : 0 < σ) (hB : 0 < B) (h : 9 * (p ^ 2 * (49 * B) + σ ^ 2) ≤ p ^ 4 * (49 * B)) :
    AdaptiveHints.Proof.Rounded.Widths p (σ / √(49 * B)) √(1 / (p : ℝ) ^ 2 + 49 * B / σ ^ 2)⁻¹
      √((p : ℝ) ^ 4 / (p ^ 2 + (σ / √(49 * B)) ^ 2)) ∧ 3 ≤ √((p : ℝ) ^ 4 / (p ^ 2 + (σ / √(49 * B)) ^ 2)) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hσ' : (0 : ℝ) < σ := Nat.cast_pos.2 hσ
  have hB' : (0 : ℝ) < 49 * B := by have : (0 : ℝ) < B := Nat.cast_pos.2 hB; positivity
  have h' : 9 * ((p : ℝ) ^ 2 * (49 * B) + σ ^ 2) ≤ p ^ 4 * (49 * B) := by exact_mod_cast h
  have e : ((σ : ℝ) / √(49 * B)) ^ 2 = σ ^ 2 / (49 * B) := by rw [div_pow, Real.sq_sqrt hB'.le]
  have := Base.Ring.widths_of (p := p) (g := σ / √(49 * B)) hp' (by positivity) (by
    rw [e, ← mul_le_mul_iff_left₀ hB']
    calc _ = 9 * ((p : ℝ) ^ 2 * (49 * B) + σ ^ 2) := by field_simp
      _ ≤ _ := h')
  convert this using 3
  rw [e]; field_simp; ring

theorem total_eq : (led hS hR A).B = 49 * S.P.budget := by
  change (((Fintype.card (Fin N) : ℕ) : ℝ) - S.f) * General.Good.bsig N S.f N S.P.budget + (49 * S.P.budget -
    ((N : ℝ) - S.f) * General.Good.bsig N S.f N S.P.budget - 9 * (General.Good.wS N N * 392)) + 9 * (General.Good.wS N N * 392) = _
  rw [Fintype.card_fin]; ring

theorem widths_all (i : Base.Ring.Ix) : AdaptiveHints.Proof.Rounded.Widths ((wid hS).pi i) (copy S.P i) ((wid hS).a i) ((wid hS).sm i) ∧
    3 ≤ (wid hS).sm i := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (facts hS.1).nums
  rcases i with i | i
  · exact widths_one (p := 64) (by norm_num) h1 h4 (facts hS.1).room.1
  · exact widths_one h3 h2 h4 (facts hS.1).room.2

theorem hyp : General.Hyp (par hS hR A) (led hS hR A) (wid hS) where
  sound := sound hS hR A
  α_ge := by norm_num [wid]
  sb_pos k := Smoothing.blocks_pos (var_pos hS k).1 (var_pos hS k).2
  Dm_eq k _ hg := Dm_eq hS hR A k hg
  Dk_eq := Base.Ring.Dpmf_toMeasure _ _ (by norm_num) (Nat.cast_pos.2 (facts hS.1).nums.2.2.1)
  room s ha i := by
    have h1 : 1 ≤ #s.2.1 - S.f := by have := ha.1; have := hS.2.1; omega
    have := (General.Good.class_he (cls_ok hS s.1.2.1) (facts hS.1).pos.1 (facts hS.1).pos.2.1 h1 i).1
    rw [Base.Good.sbOf_eq, ← sb_eq hS] at this
    exact this
  smooth s ha _ := ⟨⟨0, one_pos⟩, fun i => by
    have h1 : 1 ≤ #s.2.1 - S.f := by have := ha.1; have := hS.2.1; omega
    have := (General.Good.class_he (cls_ok hS s.1.2.1) (facts hS.1).pos.1 (facts hS.1).pos.2.1 h1 i).2.1
    rw [Base.Good.sbOf_eq, ← sb_eq hS] at this
    exact this⟩
  widths i := by
    have := (widths_all hS i).1
    unfold General.Led.sg
    rw [total_eq]
    exact this
  sm_ge i := (widths_all hS i).2

theorem mgf : (led hS hR A).Mgf := fun j : Fin 128 => by
  calc _ ≤ ∑ _x : Seed, (1 : ℝ) := sum_le_sum fun x _ => Real.exp_le_one_iff.2 (by
        have := General.Slots.spec_le ((par hS hR A).SIB x) (j : Fin 128)
        change 1 * (Base.Ring.specAt ((par hS hR A).SIB x).1 (Base.Ring.zz (j : Fin 128)) - 65536) ≤ 0
        linarith)
    _ = _ := by simp

theorem epsSpec_le : (led hS hR A).epsSpec ≤ 2⁻¹ ^ 1000 := by
  have hsl := slack_ge hS
  change (Fintype.card (Fin 128) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(1 * (49 * S.P.budget - ((N : ℝ) - S.f) *
    General.Good.bsig N S.f N S.P.budget - 9 * (General.Good.wS N N * 392)) / (1 / 19720)))) ≤ _
  generalize (49 * S.P.budget - ((N : ℝ) - S.f) * General.Good.bsig N S.f N S.P.budget - 9 * (General.Good.wS N N * 392) : ℝ) = s at hsl
  have h1 : Real.exp (-(1 * s / (1 / 19720))) ≤ 1 / 2 ^ 1007 := by
    have : (1 / 2 ^ 1007 : ℝ) = Real.exp (-(((1007 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_lt_d9
    rw [one_mul, div_div_eq_mul_div, div_one]
    push_cast
    nlinarith
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h1)).trans (le_of_eq ?_)
  rw [Base.Good.ofReal_two_pow, Fintype.card_fin, show (1007 : ℕ) = 7 + 1000 from rfl, pow_add, ← mul_assoc,
    show ((128 : ℕ) : ℝ≥0∞) = 2 ^ 7 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp),
    one_pow, one_mul]

end Whiteout
end
