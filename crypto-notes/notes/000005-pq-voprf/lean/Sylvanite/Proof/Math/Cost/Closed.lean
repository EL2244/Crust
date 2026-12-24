import Sylvanite.Proof.Math.Cost.Main
import Sylvanite.Proof.Math.Cost.Lower
import Sylvanite.Proof.Math.Cost.Rate
import Sylvanite.Proof.Math.Cost.SampGauss
import Sylvanite.Proof.Math.Protocol.HeadlineNum
/-! One-more unforgeability from the programs on strings, in closed form. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge

theorem mid_num {K cv cpre qH qE qV T : ℕ} (K3 : 3 ≤ K) (hcv : cv + cpre ≤ 512)
    (hc : cpre ≤ 64) (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    (2 * ((qH + 768) * (2 * (qH + 768))) + (257 * (256 + qH) + 2 ^ num(digestBits - 232))) + 3 * T ^ 2
      + ((qH + qE * cpre + 1 + qE * cv) * 2 ^ num(digestBits - level) + 3 * T ^ 2)
      + 256 * (4 * (2 ^ 41 + (qH + qE * cpre + 1)) + 3 + 2 ^ 41 + 2 ^ num(digestBits - 216))
      + K * (2 ^ num(digestBits - level - 27) + 2 ^ num(digestBits - level)) + 4 * T ^ 2
      + K * ((qH + qE * cpre + 1) * (5 * 2 ^ num(digestBits - level - 3)) + T + 3 * (3 * T ^ 2 + 2 ^ num(digestBits - 234)) + 3 * (4 * T ^ 2)
        + 2 ^ num(digestBits - 244) + 2 ^ num(digestBits - 223))
      ≤ K * T * 2 ^ num(digestBits - level) + K * T ^ 2 * 2 ^ 5 + 2 ^ num(digestBits - 200) := by
  have tt : T ≤ T ^ 2 := Nat.le_self_pow two_ne_zero T
  have a2 : qH ≤ T := by omega
  have a3 : qH * qH ≤ T ^ 2 := by nlinarith
  have a4 : K * T ≤ K * T ^ 2 := Nat.mul_le_mul_left _ tt
  have a6 : 3 * T ^ 2 ≤ K * T ^ 2 := Nat.mul_le_mul_right _ K3
  have c1 : qE * cpre ≤ 64 * qE := by nlinarith
  have c2 : qE * cpre + qE * cv ≤ 512 * qE := by nlinarith
  have c3 : K * (qE * cpre) ≤ K * (64 * qE) := Nat.mul_le_mul_left _ c1
  have b1 : K * (qH + 2 ^ 9 * qE + qV + 3) ≤ K * T := Nat.mul_le_mul_left _ hT
  have b2 : 3 * qH ≤ K * qH := Nat.mul_le_mul_right _ K3
  have b3 : 3 * qE ≤ K * qE := Nat.mul_le_mul_right _ K3
  nlinarith [Nat.zero_le (K * qV)]

theorem mid_counts {cv cpre qH qE qV T a b : ℕ} (hcv : cv + cpre ≤ 512)
    (hn : 2 * a + b ≤ 511) (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) :
    qE * (a + b) + qV + (qE * a + 1) ≤ T ∧
    qH + qE * cpre + 1 + qE + qV + (qE * a + 1) ≤ 2 * T ∧ qV + (qE * a + 1) ≤ T ∧
    qH + qE * cpre + 1 + qE * cv ≤ T := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

variable {S : Suite} {Z : Seeding S} {W : S.Codec} {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}
  {star : S.OmuAdv → S.OmuAdv} {ext : S.Ext} {cpre : ℕ} {εs : ℕ → ℕ → ℝ≥0∞}
  {X : S.pk.Sim} {Zl : PMF X.Z} {res : S.P.MatA → PMF S.H.RA} {δp : ℕ → ℝ≥0∞}

theorem execLoss_le (c : ℚ) (x : ℝ≥0∞) : execLoss c x ≤
    (1 + 1 / 2 ^ 104) * ENNReal.ofReal c * (1 + 1 / 2 ^ 20) * x
      + ((1 + 1 / 2 ^ 104) * ENNReal.ofReal c * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + 1 / 2 ^ 216) := by
  rw [execLoss, maskLoss]
  calc _ ≤ (1 + 1 / 2 ^ 104) * (ENNReal.ofReal c * ((1 + 1 / 2 ^ 20) * x + 1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹))
        + 1 / 2 ^ 216 := by gcongr; exact max_le le_self_add le_add_self
    _ = _ := by ring

/-- The statistical terms below the loss. -/
noncomputable def midErr (S : Suite) (q T : ℕ) : ℝ≥0∞ :=
  T ^ 2 * (261 * Consts.wideMax S.P)
    + (q * (5 * 2 ^ num(digestBits - level - 3)) + T + 2 * (3 * T ^ 2 + 2 ^ num(digestBits - 234)) + 2 * (4 * T ^ 2)) * kap

theorem kid_le (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits)) {qH qE qV T : ℕ}
    (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) : 2 * Z.kidErr (qH + 3) ≤ 4 * T ^ 2 * kap := by
  rw [kidErr, hS, div_eq_mul_inv]
  calc _ ≤ 2 * ((T : ℝ≥0∞) * ((2 * T : ℕ) * kap)) := by gcongr <;> omega
    _ = _ := by push_cast; ring

/-- The bound from a bound on the reduction's game. -/
theorem omu_of_mid {cp cv cp' cv' : ℕ} {r cR : ℚ} {K : ℕ}
    (h : ∀ F DL, OmuHyp ⟨F, ext, X, Zl, res, DL⟩ cp cv cp' cv' epsExt epsZkPk (execLoss cR)
      (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (Consts.wideMax S.P) (64 * Consts.wideMax S.P))
    (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp) (hF : Fits β Y) (hW : W.Ok)
    {Dcl Dpk} (hZ : Z.Faithful Dcl Dpk Suites.epsCoins)
    (hpub : ∀ A M mat, Public (after W β Y A M mat))
    (hn : S.OmuNums r (cR * (1 + 1 / 2 ^ 20)) K (cv + cpre)) (hcR : 0 ≤ cR) (hc : cpre ≤ 64)
    (hcp : 256 * (cp' + 1) ≤ 2 ^ 41) (hδp : δp (2 ^ 41) ≤ 2 ^ num(digestBits - 234) * kap)
    (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
    (hD : (Fintype.card S.H.Seed : ℝ≥0∞) = 2 ^ num(digestBits))
    {a : ℝ≥0∞} (ha : S.KeyRate (2 ^ 41) a) (har : 1 ≤ ENNReal.ofReal r * a)
    {c sd a₀ c₀} (hcode : CodeLaw β c sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33)
    {A : Adv S} {qH qE qV T : ℕ} (hA : (eraseW A).Bounded qH qE qV)
    (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) (hε : εs qH qE ≤ 3 * T ^ 2 * kap) {X₁ : ℝ≥0∞}
    (mid : realMid W β Y c A ≤ (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) * (X₁ + midErr S (qH + qE * cpre + 1) T)
      + 1 / 2 ^ 244) :
    wireOmuAdv W β (eraseW A) ≤ K * X₁ + K * T / 2 ^ num(level) + K * T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 := by
  obtain ⟨t₀⟩ := hW.someTag
  obtain ⟨hk, ⟨p1, p2⟩, hl, he, c0, ⟨r0, r1⟩, cK, ⟨K3, K13⟩, hcv, hn⟩ := hn
  have h0 := h (fun _ _ => .pure (t₀, [])) (PMF.pure S.noLogs)
  have h₀ : S.P.keyTries * c₀ ≤ 2 ^ 41 := by rw [hk]; omega
  have real := wire_le_real h hs hp hW hZ hA (execLoss_le cR)
    (rateTyped h0.pkCosts (by rw [hk]; exact hcp) ha) keyOnly_fails (hpub A)
    (lowerReal hF hW hp.shape t₀ hA) (rateReal hcode hF hZ (lowerPlain hF) h₀ ha)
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
  have a1 : a ≤ 1 := (ha _ (leftover_nil _)).trans (Privacy.Pr_le_one _ _)
  have hw := wideMax_small p1
  set w := Consts.wideMax S.P
  set κ₀ := (1 + 1 / 2 ^ 104) * ENNReal.ofReal cR
  set κ := κ₀ * (1 + 1 / 2 ^ 20)
  set k := (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) with hkdef
  set q := qH + qE * cpre + 1 with hq
  have k1 : 1 ≤ k := one_le_pow₀ le_self_add
  have hκ : ρ * κ ≤ K := le_trans (le_mul_of_one_le_right' k1) hK
  have hκ₀ : ρ * κ₀ ≤ K := le_trans (by gcongr; exact le_mul_of_one_le_right' le_self_add) hκ
  clear p1 p2 hl cK c0 r0 r1
  obtain ⟨t1, t2, t3, t4⟩ := mid_counts hcv hn hT
  rw [← hq] at t2 t4
  have w66 : (K : ℝ≥0∞) * (261 * w) ≤ 4 * kap := by
    calc _ ≤ 4 * (2 ^ 20 * w) := by
          rw [← mul_assoc, ← mul_assoc]; gcongr ?_ * _
          exact_mod_cast (by omega : K * 261 ≤ 4 * 2 ^ 20)
      _ ≤ _ := by gcongr
  have e256 : ((2 : ℝ≥0∞) ^ 256)⁻¹ = 2 ^ num(digestBits - 256) * kap := inv_two_pow 256 num(digestBits - 256) rfl
  have hr : (S.P.keyTries : ℝ≥0∞) * (S.P.keyTries + 1) * Suites.epsCoins ≤ 2 ^ num(digestBits - 223) * kap := by
    rw [hk, Suites.epsCoins, e256, ← mul_assoc, ← mul_assoc]; gcongr; norm_num
  rw [one_div (2 ^ 244), inv_two_pow 244 num(digestBits - 244) rfl, midErr] at mid
  have hl4 := kid_le hS hT
  set u := Z.keyErr Suites.epsCoins qH + εs qH qE + epsExt (q + qE * cv)
  set x := wireOmuAdv W β (eraseW A)
  have key : x ≤ u + ρ * ((epsZkPk (2 ^ 41 + q) + (2 ^ 41 : ℕ) / Fintype.card S.H.Seed
      + (κ₀ * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + 1 / 2 ^ 216) + κ * (εs qH qE + δp (2 ^ 41)))
      + κ * (realMid W β Y c A + S.P.keyTries * (S.P.keyTries + 1) * Suites.epsCoins
        + 2 * Z.kidErr (qH + 3))) := by
    rcases le_total x u with b | b
    · exact b.trans le_self_add
    · rw [← tsub_le_iff_left]
      refine (le_mul_of_one_le_left' har).trans ?_
      rw [mul_assoc]
      gcongr
      rw [ENNReal.mul_sub fun _ _ => ne_top_of_le_ne_top one_ne_top a1, tsub_le_iff_left, ← add_assoc]
      exact real
  have num := mid_num K3 hcv hc hT
  have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
  refine key.trans ?_
  grw [mid, hε, hδp, hl4, hr]
  calc _ = ρ * κ * k * X₁ + (u + ρ * (epsZkPk (2 ^ 41 + q) + (2 ^ 41 : ℕ) / Fintype.card S.H.Seed
          + 1 / 2 ^ 216) + ρ * κ₀ * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + T ^ 2 * (ρ * κ * k * (261 * w))
          + ρ * κ * k * ((q * (5 * 2 ^ num(digestBits - level - 3)) + T + 2 * (3 * T ^ 2 + 2 ^ num(digestBits - 234)) + 2 * (4 * T ^ 2)) * kap)
          + ρ * κ * ((3 * T ^ 2 + 2 ^ num(digestBits - 234) + 4 * T ^ 2 + 2 ^ num(digestBits - 244) + 2 ^ num(digestBits - 223)) * kap)) := by ring
    _ ≤ K * X₁ + ((Z.keyErr Suites.epsCoins qH + 3 * T ^ 2 * kap
            + ((q + qE * cv : ℕ) * (2 ^ num(level))⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits)))
          + 256 * (epsZkPk (2 ^ 41 + q) + (2 ^ 41 : ℕ) / Fintype.card S.H.Seed + 1 / 2 ^ 216)
          + K * (1 / 2 ^ num(level + 27) + (2 ^ num(level))⁻¹) + T ^ 2 * (4 * kap)
          + K * ((q * (5 * 2 ^ num(digestBits - level - 3)) + T + 2 * (3 * T ^ 2 + 2 ^ num(digestBits - 234)) + 2 * (4 * T ^ 2)) * kap)
          + K * ((3 * T ^ 2 + 2 ^ num(digestBits - 234) + 4 * T ^ 2 + 2 ^ num(digestBits - 244) + 2 ^ num(digestBits - 223)) * kap)) := by
        gcongr ?_ * _ + (?_ + ?_ * _ + ?_ * _ + _ * ?_ + ?_ * _ + ?_ * _)
        · simp only [epsExt]; gcongr
        · exact le_trans (by gcongr) w66
    _ ≤ _ := ?_
  simp only [epsZkPk, keyErr, kidErr, hS, hD, hk, div_eq_mul_inv, one_mul, hq,
    Suites.epsCoins, e256, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits - 5) 5 rfl, inv_two_pow 200 num(digestBits - 200) rfl,
    inv_two_pow 216 num(digestBits - 216) rfl, inv_two_pow num(level + 27) num(digestBits - level - 27) rfl]
  push_cast at this ⊢
  calc _ = K * X₁ + _ := ?_
    _ ≤ K * X₁ + _ := add_le_add le_rfl this
    _ = _ := ?_
  all_goals simp only [kap]; ring

/-- **One-more unforgeability from the programs on strings.** An attempt of KeyGen succeeds with
probability at least `1 / r`. -/
theorem omu_mid {cp cv cp' cv' : ℕ} {r cR : ℚ} {K : ℕ}
    (h : ∀ F DL, OmuHyp ⟨F, ext, X, Zl, res, DL⟩ cp cv cp' cv' epsExt epsZkPk (execLoss cR)
      (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (Consts.wideMax S.P) (64 * Consts.wideMax S.P))
    (hη : S.η = Consts.cbdElt S.P) (hDk : S.Dk = wideLaw S.P)
    (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp) (hF : Fits β Y) (hW : W.Ok)
    {Dcl Dpk} (hZ : Z.Faithful Dcl Dpk Suites.epsCoins)
    (hpub : ∀ A M mat, Public (after W β Y A M mat))
    (hn : S.OmuNums r (cR * (1 + 1 / 2 ^ 20)) K (cv + cpre)) (hcR : 0 ≤ cR) (hc : cpre ≤ 64)
    (hcp : 256 * (cp' + 1) ≤ 2 ^ 41) (hδp : δp (2 ^ 41) ≤ 2 ^ num(digestBits - 234) * kap)
    (hh : hardErr S.P ≤ 1 / 2 ^ 244)
    (hO : (Fintype.card S.H.Out : ℝ≥0∞) = 2 ^ num(digestBits)) (hS : (Fintype.card Z.Sd : ℝ≥0∞) = 2 ^ num(digestBits))
    (hD : (Fintype.card S.H.Seed : ℝ≥0∞) = 2 ^ num(digestBits))
    {a : ℝ≥0∞} (ha : S.KeyRate (2 ^ 41) a) (har : 1 ≤ ENNReal.ofReal r * a)
    {c sd a₀ c₀} (hcode : CodeLaw β c sd a₀ c₀) (hc₀ : c₀ ≤ 2 ^ 33)
    {A : Adv S} {qH qE qV T : ℕ} (hA : (eraseW A).Bounded qH qE qV)
    (hT : qH + 2 ^ 9 * qE + qV + 3 ≤ T) (hε : εs qH qE ≤ 3 * T ^ 2 * kap) :
    wireOmuAdv W β (eraseW A) ≤
      K * (∑ i, mlweAdv S.P (Consts.cbdElt S.P) (Fin S.P.n) (redB (midPlay W β Y c A) i)
        + ∑ j, mlweAdv S.P (Consts.cbdElt S.P) (Fin S.P.n ⊕ Fin S.P.m) (redUV (midPlay W β Y c A) j)
        + prfAdv S.P (redPrf (midPlay W β Y c A)))
      + K * T / 2 ^ num(level) + K * T ^ 2 / 2 ^ num(digestBits - 5) + 1 / 2 ^ 200 := by
  refine omu_of_mid h hs hp hF hW hZ hpub hn hcR hc hcp hδp hS hD ha har hcode hc₀ hA hT hε ?_
  obtain ⟨t₀⟩ := hW.someTag
  obtain ⟨hk, ⟨p1, p2⟩, hl, he, c0, ⟨r0, r1⟩, cK, ⟨K3, K13⟩, hcv, hn⟩ := hn
  have mid := realMid_le hη hDk h hs hp hA (lowerIdeal hF hW hp.shape t₀ hA)
    (rateIdeal hcode.bound (by rw [hk]; omega : S.P.keyTries * c₀ ≤ 2 ^ 41))
  set w := Consts.wideMax S.P with hw
  set k := (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1)
  set q := qH + qE * cpre + 1 with hq
  have k1 : 1 ≤ k := one_le_pow₀ le_self_add
  have hp' : (2 * (S.P.p : ℝ≥0∞))⁻¹ ≤ w :=
    le_trans (ENNReal.inv_le_inv.2 (by rw [two_mul]; exact le_self_add)) le_self_add
  have hl' : (S.P.l : ℝ≥0∞)⁻¹ ≤ 5 * 2 ^ num(digestBits - level - 3) * kap := by
    have l0 : (S.P.l : ℝ≥0∞) ≠ 0 := by
      have : S.P.l ≠ 0 := by rintro e; rw [e] at hl; omega
      exact_mod_cast this
    calc (S.P.l : ℝ≥0∞)⁻¹ = (S.P.l : ℝ≥0∞)⁻¹ * (2 ^ num(digestBits) * kap) := by
          rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ ≤ (S.P.l : ℝ≥0∞)⁻¹ * (S.P.l * (5 * 2 ^ num(digestBits - level - 3)) * kap) := by gcongr; exact_mod_cast hl
      _ = _ := by rw [mul_assoc (S.P.l : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel l0 (by simp), one_mul]
  obtain ⟨t1, t2, t3, t4⟩ := mid_counts hcv hn hT
  rw [← symQueries] at t1
  rw [← hq] at t2 t4
  have st : (S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p) + S.idealBound w (64 * w) q qE qV
      ≤ T ^ 2 * (261 * w) + (q * (5 * 2 ^ num(digestBits - level - 3)) + T) * kap := by
    simp only [idealBound, hO, div_eq_mul_inv]
    calc _ ≤ (T : ℝ≥0∞) ^ 2 * w + (q * (5 * 2 ^ num(digestBits - level - 3) * kap) + T * kap
          + ((2 * T : ℕ) : ℝ≥0∞) ^ 2 * (w + 64 * w)) := by gcongr
      _ = _ := by push_cast; ring
  set X₁ := ∑ i, mlweAdv S.P (Consts.cbdElt S.P) (Fin S.P.n) (redB (midPlay W β Y c A) i)
    + ∑ j, mlweAdv S.P (Consts.cbdElt S.P) (Fin S.P.n ⊕ Fin S.P.m) (redUV (midPlay W β Y c A) j)
    + prfAdv S.P (redPrf (midPlay W β Y c A))
  have hd : hard S.P (midPlay W β Y c A) ≤ k * X₁ := by
    simp only [hard, X₁, mul_add k]
    gcongr ?_ + ?_ + ?_ * _
    exacts [le_mul_of_one_le_left' k1, le_mul_of_one_le_left' k1,
      le_self_pow₀ le_self_add (Nat.succ_ne_zero _)]
  grw [mid, hd, st, hε, hδp, kid_le hS hT, hh, mul_add k X₁]
  gcongr
  rw [midErr, ← hw]
  calc _ ≤ _ + (3 * T ^ 2 + 2 ^ num(digestBits - 234) + 4 * T ^ 2) * kap := le_self_add
    _ = _ := by ring

end Sylvanite.Cost
