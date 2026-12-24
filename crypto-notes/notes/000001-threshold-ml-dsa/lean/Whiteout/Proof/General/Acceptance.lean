import Whiteout.Proof.General.CapDefs
import Whiteout.Proof.General.Chain
import Whiteout.Proof.General.Requirements
/-! # A draw is accepted often -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
open Whiteout.General.Requirements
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} {𝒜 : Adv τ} {L : Led P} {w : Wid τ}

def LedProps (P : Par τ) (𝒜 : Adv τ) (L : Led P) (y : Y4 τ) : Prop :=
  (∀ ct, y.live ct → y.cnt ct) ∧ (∀ j, L.TmS y j ≤ L.B0) ∧
  (∀ ct, y.cnt ct → P.allowed ct.kc ct.2.1.card ∧
    (P.isSel ct → ∀ j, L.specO (y.rcd ct).1 j ≤ L.Bc)) ∧
  (y.op P 𝒜 = 1 → ∀ i ct, y.addr 𝒜 = some (i, ct) → ¬ y.cnt ct ∧
    (P.isSel ct → ∀ j, L.TmS y j + L.wgt ct * L.Bc ≤ L.B0) ∧
    (¬ P.isSel ct → ∀ c, L.fit y ct c → ∀ j, L.TmS y j + L.wgt ct * L.spec c j ≤ L.B0))

lemma props_of_inv (S : L.Sound) {y : Y4 τ} (I : Clock.Inv L y) : LedProps P 𝒜 L y := by
  refine ⟨I.live, fun k => ?_, fun ct h => ⟨(I.opened ct (I.cnt ct h)).1, (I.opened ct (I.cnt ct h)).2.2⟩,
    fun hop i ct ha => ?_⟩
  · have := I.TmS_le S k
    have := Clock.held_le S (I.led k) (I.held S k)
    have := I.flat k
    unfold Led.B0; linarith
  · obtain ⟨h1, h2⟩ := Clock.op_one 𝒜 ha hop
    refine ⟨fun hc => I.not_opened h1 (I.cnt ct hc), fun hs k => ?_, fun hs c hf k => ?_⟩
    · have := I.TmS_le S k
      have := I.flat k
      have r := I.room S h1 h2 k
      rw [if_pos hs] at r
      unfold Led.B0; linarith
    · have := I.TmS_le S k
      have := hf k
      have r := I.room S h1 h2 k
      rw [if_neg hs] at r
      unfold Led.B0; linarith

lemma plainReq_of (H : Hyp P L w) (x : X4 τ) (hP : LedProps P 𝒜 L x.1) :
    (call 𝒜 L).PlainReq (items H) w.sL L.W0 L.B0 9 L.β x := by
  obtain ⟨hlc, hB', hcn, hop⟩ := hP
  have S := H.sound
  have hB := psd_Tm S _ hB'
  have hdl : ∀ r : Rec τ, P.okCt r.2.2 →
      Dl ((layout H).item.C r) ((layout H).item.Γ r) = L.wgt r.2.2 • L.gram r.1 :=
    fun r hr => dl_eq H hr r.1
  unfold Call.PlainReq
  simp only [ledger_eq]
  refine ⟨fun e => ⟨?_, fun u => ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa [call, Dl] using hB
  · change ∀ᵐ x' ∂(plainX P 𝒜 x).toMeasure, _
    refine ae_of_support _ fun x' hx' => ?_
    obtain ⟨f1, f2, f3, f4⟩ := plainX_frame _ hx'
    refine ⟨by simp [call, Dl, Tm_frame f1 f2], fun j => ⟨?_, ?_⟩⟩
    · change x'.1.live j ↔ x.1.live j
      rw [f3]
    · simp only [layout, f2, f4]
  · obtain ⟨i, ct, ha, hk⟩ := op_one (y := x.1) e
    obtain ⟨hnc, hB1, hB2⟩ := hop e i ct ha
    have hsl : x.1.slot P 𝒜 = ct := by simp [Y4.slot, ha]
    have hslot : (call 𝒜 L).slot x = ct := hsl
    have hrec : ∀ a : Aux τ, (call 𝒜 L).mkRec (x, a) =
        (x.1.chal P L.fit ct a.1 a.2, x.1.b.view.1.1, ct) := fun a => by
      simp only [call, hsl]
    have hdl' : ∀ a : Aux τ, Dl ((layout H).item.C ((call 𝒜 L).mkRec (x, a)))
        ((layout H).item.Γ ((call 𝒜 L).mkRec (x, a))) =
        L.wgt ct • L.gram (x.1.chal P L.fit ct a.1 a.2) := fun a => by
      rw [hrec, hdl _ hk]
    have hw := wgt_nonneg S ct
    refine ⟨?_, fun a om => ?_⟩
    · by_cases hs : P.isSel ct
      · refine Or.inl ⟨L.wgt ct * L.Bc, mul_nonneg hw S.Bc_pos.le,
          mul_le_mul_of_nonneg_right (S.wS_ge ct hk hs) S.Bc_pos.le, ?_, pbar_ne H _ ha hs,
          fun a hacc => ⟨?_, ?_⟩⟩
        · have := psd_Tm S x.1 (b := L.B0 - L.wgt ct * L.Bc) fun j => by linarith [hB1 hs j]
          convert this using 1
          rw [sub_smul]; abel
        · obtain ⟨om, hom⟩ := hacc
          have hpick : x.1.pick P i ct a.2 om = a.1 := by
            by_contra hne
            simp [call, ha, hne, hs] at hom
          rw [hdl']
          refine psd_one S ct _ fun j => mul_le_mul_of_nonneg_left ?_ hw
          cases hJ : a.1 with
          | none => simpa [Y4.chal, Led.specO] using S.Bc_pos.le
          | some k =>
            simpa [Y4.chal, Led.specO, hs] using
              S.filter ct _ _ (fun j => P.SIB (a.2 j)) k hs (hpick.trans hJ) j
        · rw [hrec]; exact smooth H _ hk hs
      · refine Or.inr fun a => ⟨fun om => by simp [call, ha, hs], ?_⟩
        rw [hdl']
        refine psd_add S _ hnc _ fun j => ?_
        cases hJ : a.1 with
        | none => simpa [Y4.chal, Led.specO] using hB' j
        | some k =>
          by_cases hf : L.fit x.1 ct (P.SIB (a.2 k))
          · simpa [Y4.chal, Led.specO, hs, hf] using hB2 hs _ hf j
          · simpa [Y4.chal, Led.specO, hs, hf] using hB' j
    · rw [hslot, hdl', hrec]
      simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure, ha]
      refine ⟨by simp [layout, Y4.afterOpen], by simp [layout, Y4.afterOpen, Base.bind2, Base.say, say],
        ?_, fun j hj => ⟨by simp [layout, Y4.afterOpen, Function.update_of_ne hj], ?_⟩⟩
      · rw [Tm_split _ ct, Tm_split x.1 ct, if_neg hnc, zero_smul, zero_add, add_comm,
          Tm_rest (y := x.1) ct (fun j hj => by simp [Y4.afterOpen, Function.update_of_ne hj])
            (fun j hj => by simp [Y4.afterOpen, Function.update_of_ne hj])]
        simp [Y4.afterOpen]
      · simp [layout, Y4.afterOpen, Function.update_of_ne hj, Base.bind2, Base.say, say]
  · obtain ⟨i, ct, whs, r, c, hq, hr, hc, hl⟩ := op_two (y := x.1) e
    have hslot : (call 𝒜 L).slot x = ct := by simp [call, Y4.slot, Y4.addr, hq]
    rw [hslot]
    refine ⟨hl, fun z => ?_⟩
    simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    refine ⟨by simp [layout, Y4.afterReveal, hq, hr, hc], ?_, fun j hj => ⟨?_, ?_⟩⟩
    · exact Tm_frame (by simp [Y4.afterReveal, hq, hr, hc]) (by simp [Y4.afterReveal, hq, hr, hc])
    · simp [layout, Y4.afterReveal, hq, hr, hc, Function.update_of_ne hj]
    · simp [layout, Y4.afterReveal, hq, hr, hc, Base.close, Base.say, say]
  · obtain ⟨i, ct, hq, hl, hs⟩ := op_three (y := x.1) e
    have hslot : (call 𝒜 L).slot x = ct := by simp [call, Y4.slot, Y4.addr, hq]
    have hrc : ((call 𝒜 L).rc (layout H) x).1 = ((x.1.rcd ct).1, x.1.b.view.1.1, ct) := by
      unfold Call.rc; rw [hslot]; rfl
    obtain ⟨hk', hf⟩ := hcn ct (hlc ct hl)
    have hk : P.okCt ct := hk'
    rw [hslot, hrc, hdl (_, _, ct) hk]
    refine ⟨hl, hB, psd_one S ct _ fun j => ?_, smooth H _ hk hs, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hf hs j) (wgt_nonneg S ct)).trans
        (mul_le_mul_of_nonneg_right (S.wS_ge ct hk hs) S.Bc_pos.le)
    simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    refine ⟨by simp [layout, Y4.afterWithdraw, hq], ?_, fun j hj => ⟨?_, ?_⟩⟩
    · rw [Tm_split _ ct, Tm_split x.1 ct, if_pos (hlc ct hl),
        Tm_rest (y := x.1) ct (fun j hj => by simp [Y4.afterWithdraw, hq, Function.update_of_ne hj])
          (fun j hj => by simp [Y4.afterWithdraw, hq])]
      simp [Y4.afterWithdraw, hq]
    · simp [layout, Y4.afterWithdraw, hq, Function.update_of_ne hj]
    · simp [layout, Y4.afterWithdraw, hq, ex_pub]

lemma wSim_01 (H : Hyp P L w) (p : (X4 τ × E τ.κ) × Try τ) :
    ((call 𝒜 L).sel (layout H)).wSim.w p = 0 ∨ ((call 𝒜 L).sel (layout H)).wSim.w p = 1 := by
  simp only [Sel.wSim, Sel.wReal, Call.sel, call]
  split
  · split_ifs <;> simp
  · simp

lemma tryT_acc_eq (H : Hyp P L w) (p : X4 τ × Hid τ) :
    tryT 𝒜 H p {q | (p, q) ∈ accS 𝒜 H} =
      AdaptiveHints.Proof.mass (((call 𝒜 L).sel (layout H)).trySim (layout H).P (layout H).hP)
        ((call 𝒜 L).sel (layout H)).wSim ((p.1.1, fun _ => none), p.2.2) := by
  set σ := (call 𝒜 L).sel (layout H)
  have hS : MeasurableSet {q | (p, q) ∈ accS 𝒜 H} := measurable_prodMk_left (measurableSet_accS 𝒜 H)
  rw [AdaptiveHints.Proof.mass, ← lintegral_indicator_one hS]
  change _ = ∫⁻ q, σ.wSim.w (((p.1.1, fun _ => none), p.2.2), q) ∂(tryT 𝒜 H p)
  refine lintegral_congr fun q => ?_
  rcases wSim_01 H (((p.1.1, fun _ => none), p.2.2), q) with h | h
  · have : q ∉ {q | (p, q) ∈ accS 𝒜 H} := fun hq => hq h
    rw [Set.indicator_of_notMem this, h]
  · have : q ∈ {q | (p, q) ∈ accS 𝒜 H} := by
      change σ.wSim.w _ ≠ 0; rw [h]; exact one_ne_zero
    rw [Set.indicator_of_mem this, h]; rfl

lemma loS_le_one {α ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) : loS α ε m ≤ 1 := by
  unfold loS
  have h1 : (1 : ℝ) ≤ (1 + delta α) ^ m := one_le_pow₀ (by linarith [delta_nonneg α])
  exact mul_le_one₀ (by linarith) (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)

lemma m0c_le_one (hS : Smoothing P w) : m0c w ≤ 1 := by
  unfold m0c
  refine ENNReal.div_le_of_le_mul ?_
  refine (ENNReal.ofReal_le_one.2 (loS_le_one hS.nonneg _)).trans ?_
  rw [one_mul]; exact le_add_self

lemma total_ge (H : Hyp P L w) (x : X4 τ) {i : τ.Pa} {ct : τ.Ct} (ha : x.1.addr 𝒜 = some (i, ct)) :
    (Fintype.card τ.G : ℝ≥0∞) / ((τ.K2 : ℝ≥0∞) + 1) ≤ ((call 𝒜 L).sel (layout H)).total x := by
  have hsl : x.1.slot P 𝒜 = ct := by simp [Y4.slot, ha]
  unfold Sel.total
  change _ ≤ ∫⁻ a, ∑ om, (call 𝒜 L).acc.w ((x, a), om) ∂((auxLaw P 𝒜 x.1).toMeasure)
  rw [lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  by_cases hs : P.isSel ct
  · have hacc : ∀ (a : Aux τ) om, (call 𝒜 L).acc.w ((x, a), om) =
        if x.1.pick P i ct a.2 om = a.1 then 1 else 0 := by
      intro a om
      simp only [call, ha, hs, not_true_eq_false, false_or]
    have hu : ∀ a : Aux τ, unif (Aux τ) a =
        ((τ.K2 + 1 : ℝ≥0∞) * Fintype.card (Fin τ.K2 → τ.CT))⁻¹ := by
      intro a
      simp [unif, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_option]
    simp_rw [hacc, auxLaw, hsl, if_pos hs, hu, ← Finset.sum_mul]
    have hsum : ∑ a : Aux τ, ∑ om, (if x.1.pick P i ct a.2 om = a.1 then (1 : ℝ≥0∞) else 0) =
        Fintype.card τ.G * Fintype.card (Fin τ.K2 → τ.CT) := by
      rw [Finset.sum_comm]
      have h1 : ∀ om : τ.G, ∑ a : Aux τ, (if x.1.pick P i ct a.2 om = a.1 then (1 : ℝ≥0∞) else 0) =
          Fintype.card (Fin τ.K2 → τ.CT) := by
        intro om
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [Finset.sum_ite_eq]
      simp [h1]
    rw [hsum]
    have hF0 : (Fintype.card (Fin τ.K2 → τ.CT) : ℝ≥0∞) ≠ 0 := by simp
    have hFt : (Fintype.card (Fin τ.K2 → τ.CT) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inr hFt) (Or.inr hF0), div_eq_mul_inv]
    apply le_of_eq
    calc (Fintype.card τ.G : ℝ≥0∞) * ((τ.K2 : ℝ≥0∞) + 1)⁻¹
        = (Fintype.card τ.G : ℝ≥0∞) * ((τ.K2 : ℝ≥0∞) + 1)⁻¹ *
          ((Fintype.card (Fin τ.K2 → τ.CT) : ℝ≥0∞) * (Fintype.card (Fin τ.K2 → τ.CT) : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hF0 hFt, mul_one]
      _ = _ := by ring
  · have hacc : ∀ (a : Aux τ) om, (call 𝒜 L).acc.w ((x, a), om) = 1 := by
      intro a om
      simp [call, ha, hs]
    simp_rw [hacc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Finset.mul_sum, sum_pmf, mul_one]
    exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_add_self)

lemma m0c_eq : m0c w = loG w.α w.ε τ.κ τ.G * ((Fintype.card τ.G : ℝ≥0∞) / ((τ.K2 : ℝ≥0∞) + 1)) := by
  have hg : (0 : ℝ) < Fintype.card τ.G := by exact_mod_cast Fintype.card_pos
  have hg0 : (Fintype.card τ.G : ℝ≥0∞) ≠ 0 := by exact_mod_cast hg.ne'
  have hgt : (Fintype.card τ.G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold m0c loG
  rw [ENNReal.ofReal_div_of_pos hg, ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  calc ENNReal.ofReal (loS w.α w.ε (Fintype.card τ.κ)) * ((τ.K2 : ℝ≥0∞) + 1)⁻¹
      = ENNReal.ofReal (loS w.α w.ε (Fintype.card τ.κ)) * ((τ.K2 : ℝ≥0∞) + 1)⁻¹ *
        ((Fintype.card τ.G : ℝ≥0∞)⁻¹ * Fintype.card τ.G) := by
        rw [ENNReal.inv_mul_cancel hg0 hgt, mul_one]
    _ = _ := by ring

theorem capMass (H : Hyp P L w) : CapMass 𝒜 H := by
  intro hS p I hop
  set x : X4 τ := (p.1.1, fun _ => none)
  set σ := (call 𝒜 L).sel (layout H)
  rw [tryT_acc_eq]
  obtain ⟨i, ct, ha, -⟩ := Requirements.op_one (y := p.1.1) hop
  have hN := plainReq_of (𝒜 := 𝒜) H x (props_of_inv H.sound I)
  have hR := Call.req_of_plain (call 𝒜 L) (items H) (hintData 𝒜 H) H.α_ge hS H.W0_posDef
    (by norm_num : (0 : ℝ) < 9) H.β_pos hN
  obtain ⟨-, h1, -, -⟩ := hR
  rcases (h1 hop).1 with hCO | hCC
  · have hm := Sel.mass_sim σ (layout H).hP (by norm_num : (0 : ℝ) ≤ 9) hCO p.2.2
    refine le_trans ?_ hm.1
    rw [m0c_eq]
    gcongr
    exact total_ge H x ha
  · have h1 : ∀ q : Try τ, σ.wSim.w ((x, p.2.2), q) = 1 := fun q => (hCC.2 q.1).1 _
    have : AdaptiveHints.Proof.mass (σ.trySim (layout H).P (layout H).hP) σ.wSim (x, p.2.2) = 1 := by
      unfold AdaptiveHints.Proof.mass
      simp_rw [h1]
      simp
    rw [this]
    exact m0c_le_one hS

end Whiteout.General.Cap
