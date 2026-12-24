import Sylvanite.Proof.Math.Quantum.KeyStepDefs
/-! From KeyGen to the reductions of `Thin.playWith`, for any experiment. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Cost
open Sylvanite.Comp hiding pure

/-- The errors of the steps from KeyGen add up to at most the bound of `After.Steps`. -/
theorem Cost.mid_guess {S : Suite} {r cR : ℚ} {K cv A n T : ℕ}
    (h : S.OmuNums r (cR * (1 + 1 / 2 ^ 20)) K cv) (hcR : 0 ≤ cR)
    (hS : (Fintype.card S.H.Seed : ℝ≥0∞) = 2 ^ num(digestBits)) (hA : A ≤ T) (hn : n ^ 2 ≤ T ^ 3)
    {b g δ e₁ e₂ x : ℝ≥0∞} (hb : b ≤ g * (2 ^ num(level))⁻¹ + T ^ 3 * (512 * (2 ^ num(fpBits - 1))⁻¹))
    (hδ : δ ≤ 2 ^ num(digestBits - 234) * (2 ^ num(digestBits))⁻¹) (h₁ : e₁ ≤ 2 ^ num(digestBits - 244) * (2 ^ num(digestBits))⁻¹)
    (h₂ : e₂ ≤ 2 ^ num(digestBits - 223) * (2 ^ num(digestBits))⁻¹) :
    let κ := (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 + 1 / 2 ^ 20)
    ENNReal.ofReal r * ((deltaPk (2 ^ 41) A + (2 ^ 41 : ℕ) / Fintype.card S.H.Seed
        + ((1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + 1 / 2 ^ 216) + κ * δ)
      + κ * ((1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * (x + ((n : ℝ≥0∞) ^ 2 / (2 * S.P.p) + b + δ))
        + e₁ + e₂))
      ≤ K * (x + (g + 1) / 2 ^ num(level)) + (T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ 207) := by
  obtain ⟨-, ⟨p1, p2⟩, -, he, c0, ⟨r0, r1⟩, cK, ⟨K3, K13⟩, -, -⟩ := h
  have hK := factor_le p2 he r0 c0 cK
  have e20 : ENNReal.ofReal ((cR * (1 + 1 / 2 ^ 20) : ℚ) : ℝ) =
      ENNReal.ofReal cR * (1 + 1 / 2 ^ 20) := by
    push_cast
    rw [ofReal_mul (by exact_mod_cast hcR), ofReal_add (by norm_num) (by positivity),
      ofReal_div_of_pos (by positivity), ofReal_pow (by norm_num)]; simp
  rw [e20, ← mul_assoc (1 + 1 / 2 ^ 104)] at hK
  have hρ : ENNReal.ofReal r ≤ 256 := by
    rw [← ENNReal.ofReal_ofNat]; exact ofReal_le_ofReal (by exact_mod_cast r1)
  generalize ENNReal.ofReal r = ρ at *
  have hw := wideMax_tiny p1
  intro κ
  have h0 : (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) ≤ κ * (2 ^ num(level))⁻¹ := by
    simp only [κ]
    rw [mul_assoc _ (1 + 1 / 2 ^ 20 : ℝ≥0∞)]
    refine mul_le_mul' le_rfl ?_
    rw [add_mul, one_mul, add_comm]
    refine add_le_add le_rfl ?_
    rw [one_div, one_div, ← ENNReal.mul_inv (a := 2 ^ 20) (by simp) (by simp), ← pow_add]
    exact ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  set k := (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1)
  have k1 : 1 ≤ k := one_le_pow₀ le_self_add
  have hK : ρ * κ * k ≤ K := hK
  have hκ : ρ * κ ≤ K := le_trans (le_mul_of_one_le_right' k1) hK
  have hp : (2 * (S.P.p : ℝ≥0∞))⁻¹ ≤ Consts.wideMax S.P :=
    le_trans (ENNReal.inv_le_inv.2 (by rw [two_mul]; exact le_self_add)) le_self_add
  clear p1 p2 cK c0 r0 r1
  have tA : (A : ℝ≥0∞) ≤ T := by exact_mod_cast hA
  have st : (n : ℝ≥0∞) ^ 2 / (2 * S.P.p) + b ≤ T ^ 3 * (513 * (2 ^ num(fpBits - 1))⁻¹) + g * (2 ^ num(level))⁻¹ := by
    rw [div_eq_mul_inv]
    calc _ ≤ (T : ℝ≥0∞) ^ 3 * (2 ^ num(fpBits - 1))⁻¹ + _ :=
          add_le_add (mul_le_mul' (by exact_mod_cast hn) (hp.trans hw)) hb
      _ = _ := by ring
  have K' : (K : ℝ≥0∞) ≤ 2 ^ 13 := by exact_mod_cast K13
  have a1 : (K : ℝ≥0∞) * 513 * (2 ^ num(fpBits - 1))⁻¹ ≤ (2 ^ num(fpBits / 2 * 2 - 24))⁻¹ :=
    two_pow_inv_le _ num(fpBits % 2 + 23) (by grw [K']; norm_num) rfl
  have a2 : (256 : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 18))⁻¹ := two_pow_inv_le _ 18 (by norm_num) rfl
  have a3 : (256 * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216)) + K * (2 * 2 ^ num(digestBits - 234) + 2 ^ num(digestBits - 244) + 2 ^ num(digestBits - 223))
      : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ 207)⁻¹ := two_pow_inv_le _ num(digestBits - 207) (by grw [K']; norm_num) rfl
  have a4 : ((2 : ℝ≥0∞) ^ 1198)⁻¹ ≤ (2 ^ num(digestBits))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
  have e216 : ((2 : ℝ≥0∞) ^ 216)⁻¹ = 2 ^ num(digestBits - 216) * (2 ^ num(digestBits))⁻¹ := inv_two_pow 216 num(digestBits - 216) rfl
  clear_value κ k
  generalize (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) = z at *
  simp only [deltaPk, hS, div_eq_mul_inv, one_mul, e216, Nat.cast_pow, Nat.cast_ofNat] at st ⊢
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = u at *
  calc _ ≤ ρ * (((2 * 2 ^ 41 + 2) * u + T * u + 2 ^ 41 * u + (κ * (2 ^ num(level))⁻¹
          + 2 ^ num(digestBits - 216) * u) + κ * (2 ^ num(digestBits - 234) * u)) + κ * (k * (x + (T ^ 3 * (513 * (2 ^ num(fpBits - 1))⁻¹)
          + g * (2 ^ num(level))⁻¹ + 2 ^ num(digestBits - 234) * u)) + 2 ^ num(digestBits - 244) * u + 2 ^ num(digestBits - 223) * u)) := by
        gcongr _ * (_ + ?_ + _ + (?_ + _) + _ * ?_ + _ * (_ * (_ + (?_ + ?_)) + ?_ + ?_))
        exact mul_le_mul' tA a4
    _ = ρ * κ * k * x + (ρ * κ * k * (g * (2 ^ num(level))⁻¹) + ρ * κ * (2 ^ num(level))⁻¹)
          + (T ^ 3 * (ρ * κ * k * 513 * (2 ^ num(fpBits - 1))⁻¹) + T * (ρ * u)
          + (ρ * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216)) + ((ρ * κ * 2 ^ num(digestBits - 234) + ρ * κ * k * 2 ^ num(digestBits - 234))
          + ρ * κ * 2 ^ num(digestBits - 244) + ρ * κ * 2 ^ num(digestBits - 223))) * u) := by ring
    _ ≤ K * x + (K * (g * (2 ^ num(level))⁻¹) + K * (2 ^ num(level))⁻¹)
          + (T ^ 3 * (K * 513 * (2 ^ num(fpBits - 1))⁻¹) + T * (256 * u)
          + (256 * (2 * 2 ^ 41 + 2 + 2 ^ 41 + 2 ^ num(digestBits - 216)) + ((K * 2 ^ num(digestBits - 234) + K * 2 ^ num(digestBits - 234))
          + K * 2 ^ num(digestBits - 244) + K * 2 ^ num(digestBits - 223))) * u) := by gcongr
    _ ≤ _ := by
        gcongr ?_ + (_ * ?_ + _ * ?_ + ?_)
        · exact le_of_eq (by ring)
        · exact le_of_eq_of_le (by ring) a3

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N}

theorem Thin.eval_playWith {n c₀} (hp : U.Pub n) (hc : ∀ ws, (U.attempt ws).QBound c₀) {run D}
    (hr : U.Runs run D) (k₁ A mat H) :
    (U.playWith run k₁ A mat).eval H = (playQ U.Y U.attempt (fun A mat =>
      thenPlay (publishAll U.β U.Y A mat) D) k₁ A mat).eval H := by
  set G : (C.suite N).SymQ → (C.suite N).P.F := fun q => H (q.2 + q.1 ⬝ᵥ k₁)
  have ev : ∀ c : (C.suite N).Sym Bool, (c.subst fun q => ask (R := fun _ => P.F)
      (q.2 + q.1 ⬝ᵥ k₁)).eval H = c.eval G := fun c => eval_subst_of G H _ (fun _ => rfl) _
  refine Eq.trans ?_ (ev _).symm
  rw [Upper.ideal_eval, tries_bind, Upper.out_bind_congr G _ (k' := fun b : Bool => if b then
    thenPlay (U.pub A mat) D else pure false)]
  rotate_left
  · intro b; split; exacts [plain_thenPlay (plain_publishAll ..) _, .pure _ _]
  · intro b; split; exacts [plain_thenPlay (hp.shown A mat).plain _, .pure _ _]
  · intro b F; split
    · simp only [thenPlay, outF_bind, hp.same]
    · rfl
  have e : (tries U.Y U.attempt (pure true) P.keyTries >>= fun b => if b then
      thenPlay (U.pub A mat) D else pure false) = thenPlay (U.start A mat) D := by
    simp only [thenPlay, Thin.start, bind_assoc']
    congr 1; funext b; cases b <;> rfl
  erw [e]
  rw [thenPlay, Upper.out_bind, run_plain_eq (h' := semG fun _ => 0)
    (by rintro (_ | _) _ h; exacts [rfl, by cases h]) (Thin.start_quiet hp hc A mat)]
  simp only [Thin.playWith, eval_bind, eval_coin]
  obtain ⟨ok, h₁, h₂⟩ := hr
  have en : (U.start A mat).Ends fun o => ∀ k, o = some k → ok k := Ends.bind' _ fun b => by
    split; exacts [h₁ A mat, .pure _ nofun]
  refine bind_congr_support _ ?_
  rintro ⟨_ | k, t⟩ ho
  · simp [Upper.out, PMF.pure_map]
  · exact (ev _).trans ((h₂ k (ends_run en ho k rfl) _ G).trans (out_onBoth ..).symm)

variable (U) in
/-- What the step from KeyGen asks of a suite and of the fixed parts. -/
structure Thin.KeyHyp (K : ℕ) : Prop where
  ex : ∃ (Xs : (C.suite N).pk.Sim) (Zl : PMF Xs.Z) (res : P.MatA → PMF (C.suite N).H.RA)
    (δp : ℕ → ℝ≥0∞) (cp' cv' cv n c₀ : ℕ) (r cR : ℚ) (a : ℝ≥0∞) (Dcl Dpk sd a₀ : _),
    QKeyHyp Xs Zl res cp' cv' deltaPk (execLoss cR) (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ∧
    PubHyp U.Y Xs Zl res δp ∧ (C.seeding N).Faithful Dcl Dpk Suites.epsCoins ∧
    (C.suite N).OmuNums r (cR * (1 + 1 / 2 ^ 20)) K cv ∧ 0 ≤ cR ∧ 256 * (cp' + 1) ≤ 2 ^ 41 ∧
    δp (2 ^ 41) ≤ 2 ^ num(digestBits - 234) * (2 ^ num(digestBits))⁻¹ ∧ (C.suite N).KeyRate (2 ^ 41) a ∧
    1 ≤ ENNReal.ofReal r * a ∧ CodeLaw U.β U.attempt sd a₀ c₀ ∧ c₀ ≤ 2 ^ 33 ∧ U.Pub n ∧ n ≤ 2 ^ 41
  eta : (C.suite N).η = Consts.cbdElt P
  key : (C.suite N).Dk = wideLaw P
  fits : Fits U.β U.Y
  hard : hardErr P ≤ 1 / 2 ^ 244

theorem Thin.KeyHyp.starts {K} (h : U.KeyHyp K) : U.Starts (2 ^ 42) := fun A mat => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, hn, -, -, -, -, -, hc, c, hp, n⟩ := h.ex
  have hk : P.keyTries = 256 := hn.1
  exact ⟨(Thin.start_size hp hc.bound A mat).mono (by rw [hk]; omega), Thin.start_quiet hp hc.bound A mat⟩

/-- **The step from KeyGen.** -/
theorem Thin.steps {K} (h : U.KeyHyp K) {M : Reg (C.suite N).Q}
    {B : Log _ U.β.SideR → (C.suite N).After M} {run} (hr : U.Realizes B run) {A n T : ℕ} {b g : ℝ≥0∞}
    (hB : ∀ L, (B L).Bounded A n) (hi : ∀ L, (B L).IdealLe b) (hA : A ≤ T) (hn' : n ^ 2 ≤ T ^ 3)
    (hb : b ≤ g * (2 ^ num(level))⁻¹ + T ^ 3 * (512 * (2 ^ num(fpBits - 1))⁻¹)) :
    (B []).Steps K T (hardSum P (U.playWith run)) g := by
  obtain ⟨Xs, Zl, res, δp, cp', cv', cv, m, c₀, r, cR, a, Dcl, Dpk, sd, a₀, key, hP, hZ, hn, hcR, hcp,
    hδp, ha, har, hc, hc₀, hp, -⟩ := h.ex
  obtain ⟨D, hM, hr⟩ := hr
  have hk : (C.suite N).P.keyTries = 256 := hn.1
  have h₀ : (C.suite N).P.keyTries * c₀ ≤ 2 ^ 41 := by rw [hk]; omega
  have won := won_le_real (c := U.attempt) (fun DL => After.zkStep (T₀ := 2 ^ 41) (hB []) key.zk Zl res DL)
    key.mono key.hides key.expands hP (execLoss_le cR) (rateTyped key.pkCosts (by rw [hk]; exact hcp) ha)
    keyOnly_fails (fun A mat => public_thenPlay A mat D)
    (fun p hp' A mat G => lowerReal_of G hP.shape (hM G []) hp' A mat)
    (rateReal hc h.fits hZ (lowerPlain h.fits) h₀ ha) (PMF.pure (C.suite N).noLogs)
  have real := real_leQ (c := U.attempt) h.eta h.key (ideal_leQ hB hi hP
    (fun L hL => lowerIdeal_of hP.shape h.fits hM hL) (rateIdeal hc.bound h₀))
  erw [← hardSum_congr (Thin.eval_playWith hp hc.bound hr)] at real
  refine ((le_mul_of_one_le_left' har).trans_eq (mul_assoc ..)).trans
    ((mul_le_mul' le_rfl (won.trans (add_le_add le_rfl (mul_le_mul' le_rfl
      (add_le_add real le_rfl))))).trans (mid_guess hn hcR Nizk.KeyCfg.card_digest hA hn' hb hδp
      (h.hard.trans (le_of_eq ?_)) ?_))
  · rw [one_div]; exact inv_two_pow 244 num(digestBits - 244) rfl
  · rw [hk, Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl, ← mul_assoc, ← mul_assoc]
    gcongr; norm_num

end Final
end Sylvanite
