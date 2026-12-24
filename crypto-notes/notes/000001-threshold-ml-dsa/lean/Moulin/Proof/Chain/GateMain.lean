import Moulin.Proof.Chain.GateCoin
import Moulin.Proof.Chain.GateKey
import Moulin.Proof.Window.GateMain
open Common Moulin.Proof.Nonce
noncomputable section
namespace Moulin.Proof.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (chance)
open Moulin.Proof.Window Moulin.Proof.Renyi.Ad

theorem gate_of_family {ι J V V' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {Y : Layout ι J}
    (A : Acts Y V) {Y' : V → Layout ι J} (B : (a : V) → Acts (Y' a) V') (f : V → V') {ρ bb Smax cap gb cb ρ0 : ℝ}
    (hB : ∀ a, Gate ρ bb Smax cap gb cb ρ0 (B a)) (hv : ∀ j a, A.v j a = (B a).v j (f a))
    (hg : ∀ j a, A.g j a = (B a).g j (f a)) (hp : ∀ j a, A.p j a = (B a).p j (f a)) : Gate ρ bb Smax cap gb cb ρ0 A := by
  have hS (j a x) : A.S ρ j a x = (B a).S ρ j (f a) x := by unfold Acts.S; rw [hv]
  refine ⟨fun j a => ?_, fun j a => ?_, fun j a => ?_, fun j a => ?_, fun j a x => ?_, fun j a x => ?_, fun j a x => ?_,
    fun j a x => ?_, fun j a x => ?_⟩
  · rw [hv]; exact (hB a).v_le _ _
  · rw [hg]; exact (hB a).g_pos _ _
  · rw [hg]; exact (hB a).g_le _ _
  · rw [hg]; exact (hB a).c_le _ _
  · rw [hp]; exact (hB a).nonneg _ _ _
  · rw [hp]; exact (hB a).le_one _ _ _
  · rw [hS, hp, hg]; exact (hB a).window _ _ _
  · rw [hS, hp, hg]; exact (hB a).above_le _ _ _
  · rw [hS, hp, hg]; exact (hB a).above_ge _ _ _

theorem cb_le {τ : Ty} {P : Par τ} {k : Cst} {Th ThM : ℕ} {b lTh uM uS : ℝ} (hr : NumA.Row P k Th ThM b)
    (hTh : lTh ≤ Real.exp (1 / 2834602974720 * (Th : ℝ))) (hM : Real.exp (1 / 2834602974720 * (ThM : ℝ) / 8) ≤ uM)
    (hS : Real.exp (9 * b) ≤ uS) (hl0 : 0 < lTh) (hle : (Th : ℝ) ≤ ThM)
    (hnum : NumA.CIDQ * (1 / lTh - 1 / uM ^ 8) / ((1 / 2834602974720) / (1 + 1 / 2834602974720)) * uS ≤ 989 / 1000) :
    gsup P k * Real.exp k.Smax ≤ 989 / 1000 := by
  have hl := NumA.hlam hr.toBund
  have hd := NumA.eLam hr.toBund
  have hd0 : 0 < k.lam / (1 + k.lam) := by rw [hl]; norm_num
  have hCQ : 0 ≤ NumA.CIDQ := by unfold NumA.CIDQ; norm_num
  have eT : Real.exp (-(k.lam * (P.Th : ℝ))) ≤ 1 / lTh := by
    rw [Real.exp_neg, ← one_div, hr.Thf]
    exact one_div_le_one_div_of_le hl0 (by rw [hl]; exact hTh)
  have eM : 1 / uM ^ 8 ≤ Real.exp (-(k.lam * (P.ThM : ℝ))) := by
    rw [Real.exp_neg, ← one_div, hr.ThMf]
    have e8 : Real.exp (k.lam * (ThM : ℝ)) = Real.exp (1 / 2834602974720 * (ThM : ℝ) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul, hl]; congr 1; push_cast; ring
    rw [e8]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hM 8)
  unfold gsup
  rw [hr.Cp]
  have hdiff : 0 ≤ Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * P.ThM)) := by
    rw [sub_nonneg, hr.Thf, hr.ThMf]; exact Real.exp_le_exp.2 (by rw [hl]; nlinarith)
  have hS' : Real.exp k.Smax ≤ uS := by rw [hr.Smax]; exact hS
  have hsub : 0 ≤ 1 / lTh - 1 / uM ^ 8 := by linarith
  have hq : 0 ≤ NumA.CIDQ * (1 / lTh - 1 / uM ^ 8) / (k.lam / (1 + k.lam)) := div_nonneg (mul_nonneg hCQ hsub) hd0.le
  calc Cid k * (Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * P.ThM))) / (1 - Real.exp (-k.lam)) * Real.exp k.Smax
      ≤ NumA.CIDQ * (1 / lTh - 1 / uM ^ 8) / (k.lam / (1 + k.lam)) * uS :=
        mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub)
          (mul_le_mul (NumA.cidU hr.toBund) (by linarith) hdiff hCQ) hd0 hd) hS' (Real.exp_pos _).le hq
    _ ≤ 989 / 1000 := by rw [hl]; exact hnum

variable (r : Row) (c : Chal) (s : Pair)

theorem rate_eq (b : ℝ) (l : Fp) : (par r c s).gl (cst b) l = Chain.rate r l := rfl

theorem gate_coin (l : Fp) (Y : ℤ) :
    (par r c s).gate l Y = (chance (unif Coin) fun u => Accepts r l (l - (Y + u.gn))).toReal := by
  rw [Par.gate, y0law_coin _ rfl rfl, PMF.toOuterMeasure_map_apply, chance]
  refine congrArg (fun E => ((unif Coin).toOuterMeasure E).toReal) (Set.ext fun u => ?_)
  change Admitted r l ((l - ((Y + (u.gn : ℤ) : ℤ) : Fp)).val / 2 ^ 37) ↔ Admitted r l ((l - (Y + u.gn)).val / 2 ^ 37)
  rw [Int.cast_add, Int.cast_natCast]

theorem gate_row {b : ℝ} (G : ∀ c, GateNum (par r c s) (cst b)) (hB : ∀ c, KeyB (par r c s) (cst b))
    (hcb : ∀ c, gsup (par r c s) (cst b) * Real.exp (cst b).Smax ≤ 989 / 1000) :
    Gate rho (b / (1 - 1 / 16476570255361)) (9 * b) (84 / 5 * b) (369 / 500) (989 / 1000) (9 / 2 ^ 45)
      (Chain.acts r s (9 * b)) := by
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by change ((16476570255361 : ℕ) : ℝ) = _; norm_num
  refine gate_of_family _ (fun a => (par r a.2 s).acts (cst b) (.inl 0) (cs a.2 s)) (fun a => (a.1, ()))
    (fun a => ?_) (fun j a => ?_) (fun j a => ?_) fun j a => ?_
  · have h := lemG (G a.2) (hB a.2) (.inl 0) (shifted a.2 s) ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
    rw [rho_eq, hP] at h
    exact { h with
      c_le := fun _ y => (mul_le_mul_of_nonneg_right (gl_le_gsup (G a.2) y.1) (Real.exp_pos _).le).trans (hcb a.2) }
  · simp only [Chain.acts, Par.acts]
    rw [shift_eq]
  · simp only [Chain.acts, Par.acts]
    exact (rate_eq r a.2 s b a.1).symm
  · funext x
    simp only [Chain.acts, Par.acts]
    rw [shift_eq, rho_eq, Y_eq, gate_coin, rate_eq]
    rfl

theorem gates : Chain.Gates := by
  have tail {b : ℝ} (hb : 0 < b) (hbb : 30 * (b / (1 - 1 / (16476570255361 : ℝ))) ^ 2 * (161 / 160) ≤ 1188 / 10000)
      {r : Row} {s : Pair} (h : Gate rho (b / (1 - 1 / 16476570255361)) (9 * b) (84 / 5 * b) (369 / 500) (989 / 1000)
        (9 / 2 ^ 45) (Chain.acts r s (9 * b))) : ∃ bb Smax cap ρ0 : ℝ,
      0 < bb ∧ 30 * bb ^ 2 * (161 / 160) ≤ 297 / 2500 ∧ 8999995 / 1000000 * bb ≤ Smax ∧ 167996 / 10000 * bb ≤ cap ∧
      0 ≤ ρ0 ∧ ρ0 ≤ 1 / 2 ^ 41 ∧ Gate rho bb Smax cap (369 / 500) (989 / 1000) ρ0 (Chain.acts r s Smax) := by
    have e : b / (1 - 1 / (16476570255361 : ℝ)) = b * (16476570255361 / 16476570255360) := by field_simp; norm_num
    exact ⟨_, _, _, _, by positivity, hbb.trans (by norm_num), by rw [e]; nlinarith, by rw [e]; nlinarith, by norm_num,
      by norm_num, h⟩
  intro cls s hs
  cases cls
  · refine tail (by unfold NumA.bS64; norm_num) NumA.bbOKS64 (gate_row _ s
      (fun c => NumA.gateNumS64 (row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hs c bound32) fun c => ?_)
    exact cb_le (Th := 1341888974713) (ThM := 10705314658420) (row _ c s _) (by exact_mod_cast NumA.bThS64.1)
      (by exact_mod_cast NumA.bMS64.2) (by unfold NumA.bS64; exact NumA.bSS64.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)
  · refine tail (by unfold NumA.bS128; norm_num) NumA.bbOKS128 (gate_row _ s
      (fun c => NumA.gateNumS128 (row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hs c bound128) fun c => ?_)
    exact cb_le (Th := 1608560234020) (ThM := 10207528307714) (row _ c s _) (by exact_mod_cast NumA.bThS128.1)
      (by exact_mod_cast NumA.bMS128.2) (by unfold NumA.bS128; exact NumA.bSS128.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)

end Moulin.Proof.Test
