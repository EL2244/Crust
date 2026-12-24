import Flurry.Witness.Threshold
import Flurry.Witness.Leak
import Flurry.Witness.Samplers
import Flurry.Statement.OneTargetGrid
import Flurry.Proof.OneTarget.End
import Flurry.Proof.OneTarget.Figures
import Common.Ladder.Proof.PlantGap
/-! # Controls for the bound with one target for all keys -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup
open scoped ENNReal

/-- **The premise on `C` is needed here too.** With two corrupt parties of three all other premises hold, the forger of `NeedsThreshold`
wins with certainty, and the bound is under 1/5. The bound keeps its term of SelfTargetMSIS where no offer opens, and there
the solver never reads its target. -/
def OneTargetNeedsThreshold : Prop := (trio {2}).Fit (1 / 2 ^ 77) ∧ OneTarget.atRows.Fit (trio {1, 2}) ∧
  Bounded picky openKem 0 ∧ Moves forger 1 0 0 ∧ (∀ i, Law.Calls Move.isHash (forger i) 3) ∧
  ∀ S : Strings (trio {1, 2}) openKem, Setup.chance S forger = 1 ∧
    OneTarget.bound S (1 / 2 ^ 77) OneTarget.atRows 0 forger 1 0 0 (.counted 3) < 1 / 5
/-- The machine and the player of `BridgeNeedsTerm` meet the premises of the bridge to MLWE-G at the widths 3, and there the claim fails
without its term for MLWE-G. As there, a negligible term in its place is not refuted. -/
def GaussianBridgeNeedsTerm : Prop := narrow.Fits ∧ OneTarget.Splits narrow 3 3 ∧ OneTarget.Caps narrow 1 1 ∧
  (∀ A t, Law.Calls (OneTarget.idle 1) (zero A t) 0) ∧
  rounding (1 + 1) * (rounding 1 * narrow.chance False zero) < narrow.chance True zero
/-- The widths and the cap of the rows are near the best that the premises admit. For 128 parties, the split fails at the widths
25.21 and 5.7 of the secret, and the cap fails at `2^27`. -/
def OneTargetTight : Prop := ∀ T U (C : Finset (Fin 128)), let M := (Rows.setting true 128 T U C).machine 25.28 6
  OneTarget.Splits M 25.2 5.6 ∧ ¬ OneTarget.Splits M 25.21 5.6 ∧ ¬ OneTarget.Splits M 25.2 5.7 ∧
  OneTarget.Caps M 128 (2 ^ 28) ∧ ¬ OneTarget.Caps M 128 (2 ^ 27)

namespace Blind
open Ending
variable {G : Setting}
/-- No byte after the signs is accepted at the first place. -/
def Idle (o : Out) : Prop := ∀ k ∈ univ.filter fun k : Fin 256 => 8 ≤ k.val, 207 < (o k).val
/-- Otherwise the challenge has a coefficient 1 or -1. -/
theorem unit_of (o : Out) (h : ¬ Idle o) : ∃ k, sampleInBall o k = 1 ∨ sampleInBall o k = -1 := by
  let f (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ := if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (if (o (.ofNat _ ((s.2 - 207) / 8))).val.testBit ((s.2 - 207) % 8) then -1 else 1), s.2 + 1) else s
  let P (s : (ℕ → ℤ) × ℕ) : Prop := ∃ k : Fin 256, s.1 k = 1 ∨ s.1 k = -1
  have hit (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (c : s.2 < 256 ∧ j.val ≤ s.2) : P (f s j) :=
    ⟨j, by simp only [f, if_pos c, update_self]; split_ifs <;> simp⟩
  have keep (l : List (Fin 256)) : ∀ s, P s → P (l.foldl f s) := by
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih =>
      refine fun s hs => ih _ ?_
      by_cases c : s.2 < 256 ∧ j.val ≤ s.2
      · exact hit s j c
      · simpa only [f, if_neg c] using hs
  have first (l : List (Fin 256)) (c : ℕ → ℤ) (e : ∃ j ∈ l, j.val ≤ 207) : P (l.foldl f (c, 207)) := by
    induction l with
    | nil => simp at e
    | cons j l ih =>
      by_cases a : j.val ≤ 207
      · exact keep l _ (hit _ j ⟨by norm_num, a⟩)
      · have : f (c, 207) j = (c, 207) := if_neg fun x => a x.2
        rw [List.foldl_cons, this]
        obtain ⟨i, hi, b⟩ := e
        exact ih ⟨i, (List.mem_cons.1 hi).resolve_left fun x => a (x ▸ b), b⟩
  simp only [Idle, mem_filter, mem_univ, true_and, not_forall, not_lt] at h
  obtain ⟨k, k8, hk⟩ := h
  have e : sampleInBall o = fun k : Fin 256 => (((List.ofFn o).drop 8).foldl f (fun _ => 0, 207)).1 k := by
    unfold sampleInBall; generalize (List.ofFn o).drop 8 = l; rfl
  rw [e]
  refine first ((List.ofFn o).drop 8) (fun _ => 0) ⟨o k, List.mem_iff_getElem.2 ⟨k - 8, ?_, ?_⟩, hk⟩
  · rw [List.length_drop, List.length_ofFn]; omega
  · rw [List.getElem_drop, List.getElem_ofFn]; exact congrArg o (Fin.ext (by dsimp only; omega))
theorem idle_mass : mean (unif Out) (fun o => ind (Idle o)) ≤ (48 / 256) ^ 248 := by
  have := Entropy.each_events (fun _ : Fin 256 => unif (Fin 256)) (univ.filter fun k : Fin 256 => 8 ≤ k.val)
    (fun _ _ x => 207 < x.val) (48 / 256) (fun _ _ _ => rfl) fun _ _ => by
      refine (mean_ind_mem_le (unif (Fin 256)) (ε := 256⁻¹) (fun a => by simp [PMF.uniformOfFintype_apply])
        ((univ.filter fun x : Fin 256 => 207 < x.val : Finset _) : Set _) 48 ?_).trans_eq' ?_ |>.trans_eq ?_
      · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by decide +kernel : #(univ.filter fun x : Fin 256 => 207 < x.val) ≤ 48)
      · simp
      · rw [div_eq_mul_inv]; norm_num
  rwa [← unif_pi, show #(univ.filter fun k : Fin 256 => 8 ≤ k.val) = 248 by decide +kernel] at this
theorem short_mass : mean (unif Fq) (fun x => ind (x.valMinAbs.natAbs ≤ 724481)) ≤ 1448963 / 8380417 := by
  have c : {x : Fq | x.valMinAbs.natAbs ≤ 724481}.encard ≤ (1448963 : ℕ) := by
    have sub : {x : Fq | x.valMinAbs.natAbs ≤ 724481} ⊆
        (fun k : Fin 1448963 => ((k.val : ℤ) - 724481 : ℤ) : Fin 1448963 → Fq) '' Set.univ := by
      intro x hx
      replace hx : x.valMinAbs.natAbs ≤ 724481 := hx
      refine ⟨⟨(x.valMinAbs + 724481).toNat, by omega⟩, trivial, ?_⟩
      have : (((x.valMinAbs + 724481).toNat : ℤ) - 724481) = x.valMinAbs := by omega
      exact (congrArg (Int.cast : ℤ → Fq) this).trans (ZMod.coe_valMinAbs x)
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans ?_)
    simp [Set.encard_univ]
  refine (mean_ind_mem_le (unif Fq) (ε := (8380417 : ℝ≥0∞)⁻¹) (fun a => ?_) _ 1448963 c).trans (le_of_eq ?_)
  · simp [PMF.uniformOfFintype_apply, ZMod.card, q]
  · rw [div_eq_mul_inv]; norm_num
/-- For such a challenge, one coefficient of c t is uniform. -/
theorem target_mass {c : Fin 256 → ℤ} {k} (hk : c k = 1 ∨ c k = -1) (a b : Vec 6 Fq) :
    mean (unif (Vec 6 Fq)) (fun t => ind (size (centred (a - (b - scale c t))) ≤ 724481)) ≤ 1448963 / 8380417 := by
  let i : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), (0 : Fin 256))
  let p : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), k)
  have one (u : Fq) : scale c (Pi.single i u : Vec 6 Fq) p = c k * u := by
    have d : p.divNat = 0 ∧ p.modNat = k := Prod.mk.inj (finProdFinEquiv.symm_apply_apply ((0 : Fin 6), k))
    rw [scale, d.1, d.2, ringMul, sum_eq_single 0 (fun e _ ne => by
      rw [Pi.single_eq_of_ne fun x => ne (Prod.mk.inj (finProdFinEquiv.injective x)).2, mul_zero]) (by simp),
      if_pos (Fin.zero_le _), sub_zero, Pi.single_eq_same]
  rw [← mean_const (unif Fq) (mean _ _), mean_congr _ fun u _ => (Turn.unif_add (Pi.single i u) _).symm, mean_comm]
  refine mean_le _ fun t _ => le_trans (mean_mono _ fun u _ => ind_mono fun h => (Ladder.le_size _ p).trans h) ?_
  have ne : (c k : Fq) ≠ 0 := by rcases hk with h | h <;> rw [h] <;> decide
  refine le_trans (le_of_eq ?_) ((mean_unif_equiv ((Equiv.mulLeft₀ _ ne).trans (.addLeft ((a - b + scale c t) p)))
    fun x => ind (x.valMinAbs.natAbs ≤ 724481)).trans_le short_mass)
  refine mean_congr _ fun u _ => congrArg (fun x : Fq => ind (x.valMinAbs.natAbs ≤ 724481)) ?_
  rw [Ladder.scale_add]
  simp only [Pi.sub_apply, Pi.add_apply, one, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addLeft]
  ring
theorem of_length (z : Bytes) (n : ℕ) (h : z.length = n) : ∃ y : Fin n → Fin 256, List.ofFn y = z :=
  h ▸ ⟨z.get, List.ofFn_get z⟩
/-- A solver that never reads its target has an advantage under 0.174. -/
theorem blind (B : Mat → Prog (Bytes ⊕ Own G) (Plain G) World.Target) :
    World.rom.stmsis65 (fun a _ => aside Own.law (B a.2)) ≤ 0.174 := by
  let scan : Prog (Bytes ⊕ Own G) (Plain G) Prop := do
    let y ← sample (unif (Fin 48 → Fin 256)); let o ← call (Sum.inl (List.ofFn y)); pure (Idle o)
  have s : Flurry.chance scan ≤ (48 / 256) ^ 248 := by
    rw [Shift.chance_sample]
    refine mean_le _ fun y _ => le_trans (le_of_eq ?_) idle_mass
    exact (mean_ind_true _).symm.trans ((mean_bind _ _ _).trans (mean_congr _ fun o _ => mean_pure _ _))
  rw [stmsis_eq fun A _ => B A]
  refine (ENNReal.toReal_mono (b := 256 ^ 48 * (48 / 256) ^ 248 + 1448963 / 8380417) (by finiteness)
    ((chance_le (p' := scan) (256 ^ 48) (1448963 / 8380417) fun g => ?_).trans
      (add_le_add (mul_le_mul_right s _) le_rfl))).trans ?_
  · simp only [fx_bind, fx_sample, mean_bind, fx_check, mean_pure, scan, fx_call, fx_pure]
    refine mean_le _ fun A _ => ?_
    rw [mean_comm]
    refine mean_le _ fun x _ => ?_
    by_cases c : Idle (g (.inl (take 48 (g (.inl (x.1 ++ w1Encode x.2.1))))))
    · refine (mean_le _ fun _ _ => ind_le_one _).trans (le_add_right ?_)
      obtain ⟨y, hy⟩ : ∃ y : Fin 48 → Fin 256, List.ofFn y = take 48 (g (.inl (x.1 ++ w1Encode x.2.1))) :=
        of_length _ _ (encodings.2.2.2.2.1 48 _ (by norm_num))
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (mean_ge _ _ y) _)
      rw [hy, ind_pos c, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    · obtain ⟨k, hk⟩ := unit_of _ c
      exact le_add_left ((mean_mono _ fun t _ => ind_mono fun h => h.2.2).trans (target_mass hk _ _))
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
/-- With no opened offer the solver is of that kind. -/
theorem no_offer (𝒜 : Player (trio {1, 2}) (Strong.Many (trio {1, 2}) 1)) : World.rom.stmsis65 (OneTarget.toSis 𝒜) ≤ 0.174 := by
  have e (A t) : OneTarget.solver 𝒜 A t = OneTarget.solver 𝒜 A 0 := by
    unfold OneTarget.solver
    exact congrArg _ (funext fun s => congrArg (fun f => sample (each _ f) >>= _) (funext fun j : Fin 0 => j.elim0))
  rw [show OneTarget.toSis 𝒜 = fun a t => aside Own.law (OneTarget.solver 𝒜 a.2 t) from rfl]
  simp only [fun a : Rho × Mat => e a.2]
  exact blind fun A => OneTarget.solver 𝒜 A 0
set_option exponentiation.threshold 600 in
theorem small_bound (S : Strings (trio {1, 2}) openKem) :
    OneTarget.bound S (1 / 2 ^ 77) OneTarget.atRows 0 forger 1 0 0 (.counted 3) < 1 / 5 := by
  have c (x : ℝ) (h : 0 ≤ x) : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x h
  have p : pairs Over.Γ = ∅ := by decide
  have y := no_offer (toIdeal S forger)
  have y0 : 0 ≤ World.rom.stmsis65 (OneTarget.toSis (toIdeal S forger)) := ENNReal.toReal_nonneg
  simp only [OneTarget.bound, Setup.hashing, Over.no_forgery, sum_const_zero, p, sum_empty, OneTarget.terms, lt_irrefl, if_false, Flurry.terms,
    OneTarget.keyTerms, deferred, range_zero, guarded, Losses.of, Rules.under, Gains.under, Rules.counted, Gains.counted, mine,
    Real.toNNReal_zero, NNReal.coe_zero, id]
  generalize World.rom.stmsis65 (OneTarget.toSis (toIdeal S forger)) = x at y y0
  push_cast
  simp only [zero_div, ite_self, mul_zero, add_zero, zero_add, Real.toNNReal_zero, NNReal.coe_zero, zero_pow two_ne_zero,
    zero_pow three_ne_zero, pow_zero, one_mul, Real.exp_zero]
  rw [c _ (by positivity), c _ (by positivity), c _ (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add], show (2 : ℝ) ^ 384 = 2 ^ 256 * 2 ^ 128 by rw [← pow_add]]
  norm_num
  linarith
end Blind
theorem oneTargetNeedsThreshold : OneTargetNeedsThreshold :=
  have ⟨a, _, b, c, d, e⟩ := needsThreshold
  ⟨a, OneTarget.rowsFit.1 3 2 0 {1, 2} (by norm_num), b, c, d, fun S => ⟨(e S).1, Blind.small_bound S⟩⟩

theorem gaussianBridgeNeedsTerm : GaussianBridgeNeedsTerm := by
  obtain ⟨a, -, b⟩ := bridgeNeedsTerm
  have r : √((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨a, by simp only [OneTarget.Splits, narrow, r]; norm_num, fun _ => by norm_num [narrow], fun _ _ => trivial,
    lt_of_le_of_lt ?_ b⟩
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  simp only [rounding, splitting, ← Real.exp_add]
  have e : 1 / 3 ^ 10 ≤ Real.exp (-2 * Real.pi ^ 2 * 5 ^ 2 / 81) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (-((10 : ℕ) * 1) : ℝ) ≤ _ by nlinarith [Real.pi_lt_d2, Real.pi_pos]))
    rw [Real.exp_neg, Real.exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _)
  have s : 1 / 3 ^ 10 ≤ Ladder.slack 5 := by
    have := pow_nonneg (Real.exp_pos (-2 * Real.pi ^ 2 * 5 ^ 2 / 81)).le 4
    simp only [Ladder.slack]; linarith
  exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem oneTargetTight : OneTargetTight := by
  intro T U C M
  refine ⟨OneTarget.splits rfl rfl, fun h => ?_, fun h => ?_, OneTarget.caps le_rfl, fun h => ?_⟩
  · have a : 2 * 25.28 ≤ 25.21 * √((25.28 : ℝ) ^ 2 - 25.21 ^ 2) := h.2.2.2.2.1
    have : √((25.28 : ℝ) ^ 2 - 25.21 ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  · have a : 2 * 6 ≤ 5.7 * √((6 : ℝ) ^ 2 - 5.7 ^ 2) := h.2.2.2.2.2
    have : √((6 : ℝ) ^ 2 - 5.7 ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  · have a : ((128 : ℕ) : ℝ) * (ShortLived.Draw.spread (Rows.entry 0).y2 ^ 2 - 4) *
        (1 / 6 ^ 2 - 1 / ShortLived.Draw.spread [1, 3] ^ 2) ≤ (2 ^ 27 : ℕ) := h 0
    rw [Rows.sq_piece.2, ShortLived.Draw.spread_sq,
      show ShortLived.Draw.norm2 (Rows.entry 0).y2 = 323768 by decide +kernel] at a
    norm_num at a
/-- With exact samplers the two solvers with samplers are the solver on the grid and the solver with exact draws. -/
def OneTargetExact : Prop := let f : Sampler := fun _ χ => χ
  (∀ (G : Setting) Γ a1 a2 σ1 σ2 (E : Event G) 𝒜 τ,
    OneTarget.toKeyBy f Γ a1 a2 σ1 σ2 E 𝒜 τ = OneTarget.toKeyGrid Γ a1 a2 σ1 σ2 E 𝒜 τ) ∧
  ∀ (G : Setting) w (𝒜 : Player G (Strong.Many G w)), OneTarget.toSisBy f 𝒜 = OneTarget.toSis 𝒜
theorem oneTargetExact : OneTargetExact :=
  ⟨fun _ _ _ _ _ _ _ _ _ => by simp only [OneTarget.toKeyBy, playBy, redraw_exact]; rfl,
    fun _ _ _ => by funext a t; simp only [OneTarget.toSisBy, playBy, redraw_exact]; rfl⟩
section Shift
open Ladder
/-- **The shift is needed.** With no shift, every planted key has the high part of the one target, so all keys that the solver of
SelfTargetMSIS plants look alike to the verifier, and a signature under one would pass under all. -/
def NoShiftShares : Prop := ∀ (A : Mat) (t : Vec 6 Fq) (u v : Vec 6 Fq), u ∈ (plantedKey A t 0).support →
  v ∈ (plantedKey A t 0).support → high u = high v
theorem noShiftShares : NoShiftShares := by
  intro A t u v hu hv
  have z : A.app (modq (0 : Vec 5 ℤ)) = 0 := by funext k; simp [Mat.app, ringMul, modq]
  rw [plantedKey, z, add_zero] at hu hv
  rw [high_refill hu, high_refill hv]
end Shift
end Flurry.Wit
