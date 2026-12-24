import Common.LowBits.Proof.Prog
import Whiteout.Proof.Base.Counting
import Whiteout.Proof.Budget
import Whiteout.Proof.General.AsCaller
import Whiteout.Proof.General.CapExtract
import Whiteout.Proof.General.CapTop
import Whiteout.Proof.General.Defer
import Whiteout.Proof.General.DeferSmooth
import Whiteout.Proof.General.Lazy
import Whiteout.Proof.General.Masks
import Whiteout.Proof.General.Program
import Whiteout.Proof.General.Tables
import Whiteout.Proof.General.Tail
/-! # Smoothing, entropy of commitments, and all hops for a good matrix -/

noncomputable section
namespace Whiteout
open Common Classical Finset Function MeasureTheory
open scoped Matrix ENNReal
variable {N : ℕ} [NeZero N] {S : Setting N} (hS : S.Valid) {R : Rule N} (hR : R.Valid) {A : Mat}

theorem flat_inj {n : ℕ} {T : Type} : Injective (flat : (Fin n × Fin 256 → T) → Vec n T) :=
  LeftInverse.injective unflat_flat

theorem smoothAt {v1 v2 : ℝ} (h : Base.Good.SmoothMatrix v1 v2 A) {T : Type} :
    AdaptiveHints.Proof.SmoothAt (abar A) (fun _ : T => Base.Good.widths v1 v2) (1 / 2 ^ 240) where
  onto w := by obtain ⟨x, hx⟩ := h.onto (unflat w); exact ⟨x, by rw [abar_eq, hx, flat_unflat]⟩
  pos _ := h.pos ()
  nonneg := h.nonneg
  lt_one := h.lt_one
  eps_le _ := by
    have e : AdaptiveHints.Proof.dualLat (abar A) = AdaptiveHints.Proof.dualLat (Base.Ring.AbarOf A) := by
      ext ξ
      refine forall_congr' fun x => imp_congr_left ?_
      rw [abar_eq]
      exact (flat_inj (n := 6)).eq_iff (b := 0)
    have := h.eps_le ()
    unfold AdaptiveHints.Proof.eps at this ⊢
    rw [e]; exact this

theorem card_vec : Fintype.card (Vec 6 Fq) = Base.Negacyclic.Q ^ 1536 :=
  (Fintype.card_congr (flatL 6).toEquiv.symm).trans Base.Good.card_G

theorem mass (h : Base.Good.SmoothMatrix (facts hS.1).v1 (facts hS.1).v2 A) (k : Class N) {g : ℕ} (hg : 1 ≤ g) (w : Vec 6 Fq) :
    Base.Pr ((par hS hR A).Dm k g) (fun r => abar A r = w) ≤
      ENNReal.ofReal ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)) / (Base.Negacyclic.Q ^ 1536 : ℕ) := by
  have hle : ∀ i, Base.Good.widths (facts hS.1).v1 (facts hS.1).v2 i ≤ √(g : ℝ) * (wid hS).sb k i := fun i => by
    have h1 : (1 : ℝ) ≤ √(g : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hg)
    have h2 := (hyp hS hR A).sb_pos k i
    have h3 := (Base.Good.class_fields (cls_ok hS k) (facts hS.1).pos.1 (facts hS.1).pos.2.1).1 i
    rw [← sb_eq hS] at h3
    exact h3.trans (le_mul_of_one_le_left h2.le h1)
  have := Base.Good.point_mass (smoothAt h (T := Unit)) () hle 0 w
  rw [← Dm_eq hS hR A k hg, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    card_vec] at this
  exact this

theorem ncard_flat (E : Vec 6 Fq → Prop) : {w | E w}.ncard ≤ {x : Base.Ring.GG | E (flat x)}.ncard :=
  Set.ncard_le_ncard_of_injOn unflat (fun w hw => by simpa using hw) (LeftInverse.injective flat_unflat).injOn
    (Set.toFinite _)

omit [NeZero N] in
theorem dropped_le (k : ℕ) : S.P.dropped k ≤ 12 := Nat.findGreatest_le 12

omit [NeZero N] in
theorem cut_val (k : Class N) (w : Vec 6 Fq) (i) : (S.cut k w i).val = (w i).val / 2 ^ S.P.dropped k :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ((ZMod.val_lt (w i)).trans (by norm_num)))

omit [NeZero N] in
theorem count_cut (k : Class N) (o : Class N × Opening) :
    {w : Vec 6 Fq | (k, S.cut k w) = o}.ncard ≤ 2 ^ (12 * 1536) := by
  refine (ncard_flat _).trans ?_
  calc _ ≤ {x : Base.Ring.GG | Base.Good.Trunc (S.P.dropped k) x = unflat fun i => (o.2 i).val}.ncard := by
        refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
        obtain rfl : (k, S.cut k (flat x)) = o := hx
        funext p
        simp only [unflat, cut_val, flat_at, Base.Good.Trunc]
    _ ≤ 2 ^ (S.P.dropped k * 1536) := by rw [Base.Good.ncard_eq]; exact Base.Good.card_fibre _ _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (dropped_le _))

omit [NeZero N] in
theorem lift_cut (k : Class N) (x : Base.Ring.GG) : S.lift k (S.cut k (flat x)) =
    flat (Base.Good.Lift (S.P.dropped k) (Base.Good.Trunc (S.P.dropped k) x)) := by
  funext i
  simp only [Setting.lift, cut_val]
  rfl

theorem adm_of_near {x : Base.Ring.GG} {w1 : Vec 6 (ZMod 16)} (h : Near (flat x) w1) : Base.Good.Adm (261888 + 256) x (unflat w1) := by
  refine le_trans (le_of_eq ?_) h
  refine card_equiv finProdFinEquiv fun p => ?_
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, centred, Pi.sub_apply, flat_at]
  rfl

omit [NeZero N] in
theorem count_near (hR : R.Valid) (s : Session N) (k : Class N) (t v : Vec 6 Fq) (g : ZMod 512) (w1 : Vec 6 (ZMod 16)) :
    {w : Vec 6 Fq | w1 ∈ Set.range (R.candidates s t (v + rot g (S.lift k (S.cut k w))))}.ncard ≤ Base.Good.N2 := by
  obtain ⟨sh, hsh⟩ := hR.2.2.1 s t
  refine (ncard_flat _).trans ?_
  calc _ ≤ {x : Base.Ring.GG | ∃ κ, Base.Good.Adm (261888 + 256) (unflat v + Base.Ring.rotG (signed g) (Base.Good.Lift (S.P.dropped k)
        (Base.Good.Trunc (S.P.dropped k) x)) + unflat (sh κ)) (unflat w1)}.ncard := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro x ⟨j, rfl⟩
        obtain ⟨κ, hκ⟩ := hsh (v + rot g (S.lift k (S.cut k (flat x)))) j
        refine ⟨κ, adm_of_near ?_⟩
        convert hκ using 1
        rw [lift_cut, rot_flatG]
        conv_rhs => rw [← flat_unflat v, ← flat_unflat (sh κ)]
        rfl
    _ ≤ Base.Good.N2 := by
        rw [Base.Good.ncard_eq]
        exact Base.Good.card_adm _ (Base.Good.lift_trunc_close (dropped_le _)) (Base.Ring.rotG (signed g))
          ⟨Base.Good.shiftPerm (signed g).2, fun x p => by rw [Base.Ring.rotG_apply]; exact Base.Good.mulG_mono_abs _ x p⟩
          _ (by simp) _ _

theorem entropy (h : Base.Good.SmoothMatrix (facts hS.1).v1 (facts hS.1).v2 A) : General.Entropy (par hS hR A) (2⁻¹ ^ 16000) (2⁻¹ ^ 5000) := by
  have hε : (1 / 2 ^ 240 : ℝ) ≤ 1 / 2 := by simpa using Base.Good.pow_anti (a := 1) (b := 240) (by norm_num)
  have hp : 0 < Base.Negacyclic.Q ^ 1536 := Nat.pow_pos (by norm_num)
  refine ⟨fun k o => ?_, fun s t v v' i w1 hhe => ?_, hR.2.1⟩
  · exact (Base.Good.pr_le_card ((par hS hR A).Dm k 1) (abar A) (mass hS hR h k le_rfl)
      (fun w => (k, S.cut k w) = o) (count_cut k o)).trans (Base.Good.bound_pow h.nonneg hε Base.Good.num_wh hp)
  · refine (Base.Good.pr_le_card ((par hS hR A).Dm s.kc ((par hS hR A).he s)) (abar A) (mass hS hR h _ hhe)
      (fun w => w1 ∈ Set.range (R.candidates s t (v + rot (R.spin s i)
        (S.lift s.kc (S.cut s.kc ((turnG (R.spin s i)).symm (w - v'))))))) (N := Base.Good.N2) ?_).trans
      (Base.Good.bound_pow h.nonneg hε Base.Good.num_w1 hp)
    exact le_trans (General.Good.ncard_comp (fun w : Vec 6 Fq => (turnG (R.spin s i)).symm (w - v'))
      ((turnG (R.spin s i)).symm.injective.comp sub_left_injective)
      (fun w => w1 ∈ Set.range (R.candidates s t (v + rot (R.spin s i) (S.lift s.kc (S.cut s.kc w))))))
      (count_near hR s s.kc t v _ w1)

theorem defer (h : Base.Good.SmoothMatrix (facts hS.1).u1 (facts hS.1).u2 A) :
    General.Defer (par hS hR A) (General.DeferSmooth.cD 3 (1 / 2 ^ 240) (Fintype.card Base.Ring.Ix)) := by
  refine General.DeferSmooth.defer_of_smoothAt (par hS hR A) (wid hS).sb (fun k _ hg => Dm_eq hS hR A k hg)
    (smoothAt h (T := Unit)) (by norm_num) fun k _ _ _ => ⟨⟨(), fun i => ?_⟩, fun i => General.DeferSmooth.three_le ?_⟩
  · have := (facts hS.1).half k (cls_le hS k).1 (cls_le hS k).2 i
    rwa [Base.Good.sbOf_eq, ← sb_eq hS] at this
  · obtain ⟨a, b, -⟩ := cls_valid hS k
    rw [sb_eq]
    rcases i with i | i
    · exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 100 ^ 2 ≤ Base.Good.hide1 S.P.σ₁ 1 k))
    · exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 100 ^ 2 ≤ Base.Good.hide2 S.P.σ₂ 1 k))

/-- The matrices at which both smoothing conditions hold. -/
def Smooths (hS : S.Valid) (A : Mat) : Prop :=
  Base.Good.SmoothMatrix (facts hS.1).v1 (facts hS.1).v2 A ∧ Base.Good.SmoothMatrix (facts hS.1).u1 (facts hS.1).u2 A

omit [NeZero N] in
theorem bad_le : (unif Mat).toOuterMeasure {A | ¬ Smooths hS A} ≤ 2⁻¹ ^ 200 + 2⁻¹ ^ 200 := by
  obtain ⟨h1, h2, h3, h4⟩ := (facts hS.1).pos
  refine le_trans ?_ (add_le_add (Base.Good.bad_le h1 h2 (facts hS.1).smooth)
    (Base.Good.bad_le h3 h4 (facts hS.1).defer))
  refine le_trans (measure_mono fun A hA => ?_) (measure_union_le _ _)
  exact not_and_or.1 hA

section
open Whiteout.General Whiteout.General.Cap AdaptiveHints.Proof ProbabilityTheory
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} {L : Led P} {w : Wid τ} (B : Adv τ) (H : Hyp P L w) (c n : ℕ)

theorem measurable_B1 : Measurable (B1c B H c n) :=
  (Measure.measurable_coe (measurableSet_WinX P B)).comp ((Measure.measurable_bind' (capOut B H c n).measurable).comp
    (Rounded.measurable_mapK P.Abar L.sg w.a fun i => (H.widths i).sm_pos))

theorem measurable_B1_left (t : τ.G) : Measurable fun f => B1c B H c n (f, t) :=
  (measurable_B1 B H c n).comp measurable_prodMk_right

theorem B1_le_one (x) : B1c B H c n x ≤ 1 := by
  have := isProbabilityMeasure_D (fun i => (H.widths i).sm_pos) x.1
  rw [B1c, Measure.bind_apply (measurableSet_WinX P B) (capOut B H c n).aemeasurable]
  refine (lintegral_mono fun _ => prob_le_one).trans ?_
  rw [lintegral_one, Rounded.mapK, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  exact prob_le_one

theorem real_eq : ∫⁻ x, B1c B H c n x ∂(Rounded.inReal P.Abar w.a) =
    ∫⁻ e, B1c B H c n (Rounded.frac e, P.Abar (Rounded.rnd e)) ∂Gd 0 w.a :=
  lintegral_map (measurable_B1 B H c n)
    (Rounded.measurable_frac.prodMk ((measurable_of_countable P.Abar).comp Rounded.measurable_rnd))

theorem ideal_eq : ∫⁻ x, B1c B H c n x ∂(Rounded.inIdeal (General.unif τ.G).toMeasure w.a) =
    ∫⁻ e, mean (Common.unif τ.G) (fun t => B1c B H c n (Rounded.frac e, t)) ∂Gd 0 w.a := by
  rw [Rounded.inIdeal, lintegral_prod _ (measurable_B1 B H c n).aemeasurable,
    lintegral_map (measurable_B1 B H c n).lintegral_prod_right' Rounded.measurable_frac]
  refine lintegral_congr fun e => ?_
  rw [lintegral_countable', mean]
  refine tsum_congr fun t => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t), mul_comm]
  rfl

theorem ideal_le (emb ζ sol) (hX : Extract P emb ζ sol) :
    ∫⁻ e, mean (Common.unif τ.G) (fun t => B1c B H c n (Rounded.frac e, t)) ∂Gd 0 w.a ≤
      solveProb P emb ζ (B2c B H sol c) n :=
  (ideal_eq B H c n).symm.trans_le (step8c B H emb ζ sol hX c n)

end

theorem ratio_le {y u : ℝ} (hy : y ≤ 1 + 1 / 1000) (h0 : 0 < y) (hu : u ≤ 1 / 1000) : 257 / 258 ≤ (1 - u) * y⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ h0]; linarith

/-- A draw is accepted with probability at least 1/258, so the cap is almost never met. -/
theorem miss_le {c : ℕ} (hc : 131072 ≤ c) : (1 - General.Cap.m0c (wid hS)) ^ c ≤ 2⁻¹ ^ 500 := by
  have hd := AdaptiveHints.Proof.delta_nonneg 3
  have hd1 := AdaptiveHints.Proof.one_sub_delta_pos (α := 3) (by norm_num)
  have h1 : (1 + AdaptiveHints.Proof.delta 3) ^ 2816 ≤ 1 + 1 / 1000 := by
    have hr : AdaptiveHints.Proof.r0 3 2816 ≤ 1 / 2000 :=
      Base.Good.r0_three_le'.trans (one_div_le_one_div_of_le (by norm_num) (by norm_num))
    calc _ ≤ ((1 + AdaptiveHints.Proof.delta 3) / (1 - AdaptiveHints.Proof.delta 3)) ^ 2816 := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [le_div_iff₀ hd1]; nlinarith
      _ = Real.exp (AdaptiveHints.Proof.r0 3 2816) := by
          rw [AdaptiveHints.Proof.r0, Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ Real.exp (1 / 2000) := Real.exp_le_exp.2 hr
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h2 : (257 / 258 : ℝ) ≤ AdaptiveHints.Proof.loS 3 (1 / 2 ^ 240) 2816 := by
    have e : (1 / 2 ^ 240 : ℝ) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by norm_num)
    exact ratio_le h1 (pow_pos (AdaptiveHints.Proof.one_add_delta_pos 3) _) e
  have h3 : ENNReal.ofReal (1 / 258) ≤ General.Cap.m0c (wid hS) := by
    have hc : Fintype.card Base.Ring.Ix = 2816 := by simp
    change _ ≤ ENNReal.ofReal (AdaptiveHints.Proof.loS 3 (1 / 2 ^ 240) (Fintype.card Base.Ring.Ix)) / (((256 : ℕ) : ℝ≥0∞) + 1)
    rw [hc, show ((256 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal 257 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    clear h1
    generalize AdaptiveHints.Proof.loS 3 (1 / 2 ^ 240) 2816 = y at h2 ⊢
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : 1 - General.Cap.m0c (wid hS) ≤ ENNReal.ofReal (257 / 258) := by
    rw [show (257 / 258 : ℝ) = 1 - 1 / 258 by norm_num, ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    exact tsub_le_tsub_left h3 _
  have h5 : (257 / 258 : ℝ) ^ 200 ≤ 1 / 2 := by norm_num
  calc _ ≤ ENNReal.ofReal (257 / 258) ^ c := pow_le_pow_left' h4 c
    _ ≤ ENNReal.ofReal (257 / 258) ^ (200 * 500) :=
        pow_le_pow_of_le_one zero_le (ENNReal.ofReal_le_one.2 (by norm_num)) (by omega)
    _ ≤ _ := by
        rw [pow_mul, ← ENNReal.ofReal_pow (by norm_num)]
        refine pow_le_pow_left' ((ENNReal.ofReal_le_ofReal h5).trans_eq ?_) _
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

open Whiteout.General in
/-- All hops of the general proof, for a matrix that smooths, up to the real input of MLWE. -/
theorem hops (h : Smooths hS A) (B : Adv (ty N)) {c : ℕ} (hc : 131072 ≤ c) (n : ℕ) :
    win0 (par hS hR A) B n ≤ eps1 (τ := ty N) (2⁻¹ ^ 16000) n +
      DeferSmooth.cD 3 (1 / 2 ^ 240) (Fintype.card Base.Ring.Ix) ^ n * (eps4 (τ := ty N) (2⁻¹ ^ 5000) n + 2⁻¹ ^ 1000 +
        R6 (wid hS) n * R7 (wid hS) * (n * 2⁻¹ ^ 500 +
          ∫⁻ e, Cap.B1c B (hyp hS hR A) c n
            (AdaptiveHints.Proof.Rounded.frac e, abar A (AdaptiveHints.Proof.Rounded.rnd e)) ∂AdaptiveHints.Proof.Gd 0 (wid hS).a)) := by
  refine (good_A (hyp hS hR A) (Lazy.hop01 _ _) (hop12 _ _) (hop2d _ _) (hopd3 _ _) (Program.hop34 _ _) (Tail.hop4F _ _ _)
    (step46 B _ (step45 B _) (stepReq _ (Clock.ledgerInv _ B _))) (step67 B _) (mgf hS hR A) (epsSpec_le hS hR A)
    (smoothAt h.1) (entropy hS hR h.1) (defer hS hR h.2) n).trans ?_
  refine add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ?_)))
  refine (Cap.B1_le B (hyp hS hR A) (smoothAt h.1) c n).trans ?_
  rw [real_eq]
  exact add_le_add (mul_le_mul' le_rfl (miss_le hS hc)) le_rfl

end Whiteout
end
