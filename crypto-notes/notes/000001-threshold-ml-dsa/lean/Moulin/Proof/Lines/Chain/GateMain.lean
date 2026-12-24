import Moulin.Proof.Lines.Chain.GateCoin
import Moulin.Proof.Lines.Chain.GateKey
open Common Moulin.Proof.Renyi
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
set_option maxRecDepth 20000
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (chance)
open Moulin.Proof.Window Moulin.Proof.Renyi.Ad
open scoped ENNReal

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

theorem rate_eq (b cb r0 : ℝ) (l : Fp) : (par r c s).gl (cst b cb r0) l = Chain.rate r l := rfl

theorem gate_coin (l : Fp) (Y : ℤ) :
    (par r c s).gate l Y = (chance (unif Coin) fun u => Accepts r l (l - (Y + u.gn))).toReal := by
  rw [Par.gate, y0law_coin _ rfl rfl, PMF.toOuterMeasure_map_apply, chance]
  refine congrArg (fun E => ((unif Coin).toOuterMeasure E).toReal) (Set.ext fun u => ?_)
  change Admitted r l ((l - ((Y + (u.gn : ℤ) : ℤ) : Fp)).val / 2 ^ 37) ↔ Admitted r l ((l - (Y + u.gn)).val / 2 ^ 37)
  rw [Int.cast_add, Int.cast_natCast]

def spread (x : Moulin.Rejection.RealPair) : ty.ι → ℝ := Sum.elim x.1 x.2

theorem sq_spread (x : Moulin.Rejection.RealPair) : Renyi.sq (spread x) = Moulin.Rejection.dot x x := by
  simp only [Renyi.sq, spread, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Moulin.Rejection.dot, _root_.sq]

theorem dot_spread (x y : Moulin.Rejection.RealPair) : spread x ⬝ᵥ spread y = Moulin.Rejection.dot x y := by
  simp only [dotProduct, spread, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Moulin.Rejection.dot]

theorem nu_pos {a : Fp × Chal} (h : Chain.Picked a.2) : (Chain.test r s).ν a =
    ((fun k => ((2 * r.sc1 * scale a.2 s.1 k : ℤ) : ℝ) / (1 - 1 / (Moulin.P : ℝ))), fun k => ((2 * r.sc2 * scale a.2 s.2 k : ℤ) : ℝ) / (1 - 1 / (Moulin.P : ℝ))) :=
  if_pos h
theorem nu_neg {a : Fp × Chal} (h : ¬ Chain.Picked a.2) : (Chain.test r s).ν a = 0 := if_neg h
theorem v_eq (b cb r0 : ℝ) (k0 : ty.κ) (a : Fp × Chal) :
    ((par r a.2 s).acts (cst b cb r0) k0 (cs a.2 s)).v () (a.1, ()) = (cst b cb r0).sc • spread ((Chain.test r s).ν a) := by
  funext kk
  simp only [Par.acts, place_eq, Par.vX, Pi.smul_apply, smul_eq_mul]
  by_cases h : Chain.Picked a.2
  · have h' : (par r a.2 s).adm () := h
    rw [if_pos h', nu_pos r s h, cs_eq]
    generalize (1 - 1 / (Moulin.P : ℝ)) = d
    rcases kk with k | k <;> simp only [spread, Sum.elim_inl, Sum.elim_inr, par, kappa, cs] <;> push_cast <;> ring
  · have h' : ¬ (par r a.2 s).adm () := h
    rw [if_neg h', nu_neg r s h]
    rcases kk with k | k <;> simp [spread]

theorem sc_rho (b cb r0 : ℝ) : (cst b cb r0).sc ^ 2 / (cst b cb r0).ρ ^ 2 = 1 / Kit.src.variance := by
  have v0 := Kit.var_pos; have s0 := Kit.split_pos
  simp only [Cst.sc, Cst.ρ, cst, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Kit.src.variance * (1 + 1 / Kit.src.split)),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Kit.src.split / (1 + Kit.src.split))]
  field_simp
  ring

theorem sc_sq (b cb r0 : ℝ) : (cst b cb r0).sc ^ 2 = (cst b cb r0).ρ ^ 2 / Kit.src.variance := by
  have h := sc_rho b cb r0
  have hr0 : (cst b cb r0).ρ ^ 2 ≠ 0 := by
    rw [rho_eq, Real.sq_sqrt (by have := Kit.split_pos; positivity)]; have := Kit.split_pos; positivity
  rw [div_eq_iff hr0] at h
  rw [h]; ring

theorem S_eq (b cb r0 : ℝ) (k0 : ty.κ) (a : Fp × Chal) (X : Pair) :
    ((par r a.2 s).acts (cst b cb r0) k0 (cs a.2 s)).S (cst b cb r0).ρ () (a.1, ()) ((cst b cb r0).sc • spread (Moulin.Rejection.real X)) =
      MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X := by
  rw [Ad.Acts.S, v_eq, Sst, smul_dotProduct, dotProduct_smul, dot_spread]
  have e : Renyi.sq ((cst b cb r0).sc • spread ((Chain.test r s).ν a)) =
      (cst b cb r0).sc ^ 2 * Moulin.Rejection.dot ((Chain.test r s).ν a) ((Chain.test r s).ν a) := by
    simp only [Renyi.sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← Renyi.sq, sq_spread]
  rw [e, MoulinTracked.Rejection.theta, smul_eq_mul, smul_eq_mul]
  have hsc := sc_sq b cb r0
  have hr0 : (cst b cb r0).ρ ^ 2 ≠ 0 := by
    rw [rho_eq, Real.sq_sqrt (by have := Kit.split_pos; positivity)]; have := Kit.split_pos; positivity
  have v0 : (Kit.src.variance : ℝ) ≠ 0 := Kit.var_pos.ne'
  generalize (cst b cb r0).ρ ^ 2 = ρ2 at *
  generalize (cst b cb r0).sc = σ at *
  rw [show σ * (σ * Moulin.Rejection.dot (Moulin.Rejection.real X) ((Chain.test r s).ν a)) =
    σ ^ 2 * Moulin.Rejection.dot (Moulin.Rejection.real X) ((Chain.test r s).ν a) by ring, hsc]
  field_simp
  ring

theorem p_eq (b cb r0 : ℝ) (k0 : ty.κ) (a : Fp × Chal) (X : Pair) :
    ((par r a.2 s).acts (cst b cb r0) k0 (cs a.2 s)).p () (a.1, ()) ((cst b cb r0).sc • spread (Moulin.Rejection.real X)) =
      (Chain.test r s).p a 0 X := by
  have sc0 : (cst b cb r0).sc ≠ 0 := by
    simp only [Cst.sc, cst]; have := Kit.var_pos; have := Kit.split_pos; positivity
  have whole (i : ty.ι) : ((cst b cb r0).sc • spread (Moulin.Rejection.real X)) i / (cst b cb r0).sc = (flat X i : ℤ) := by
    rcases i with i | i <;> simp [spread, Moulin.Rejection.real, flat, sc0]
  have hfl : (fun i => ⌊((cst b cb r0).sc • spread (Moulin.Rejection.real X)) i / (cst b cb r0).sc⌋) = flat X :=
    funext fun i => by rw [whole, Int.floor_intCast]
  simp only [Par.acts]
  by_cases h : Chain.Picked a.2
  · have h' : (par r a.2 s).adm () := h
    have h'' : (∃ o, a.2 = sampleInBall o) ∧ Filter a.2 := h
    rw [if_neg (not_not.2 h'), if_pos fun i => by rw [whole, Int.floor_intCast]]
    rw [sl_eq, hfl, Y_eq, gate_coin]
    simp only [Chain.test, if_pos h'']
  · have h' : ¬ (par r a.2 s).adm () := h
    have h'' : ¬ ((∃ o, a.2 = sampleInBall o) ∧ Filter a.2) := h
    rw [if_pos h']
    simp only [Chain.test, if_neg h'']
    exact rate_eq r a.2 s b cb r0 a.1

theorem pm_pos : (0 : ℝ) < 1 - 1 / (Moulin.P : ℝ) := by
  rw [show (Moulin.P : ℝ) = 16476570255361 from by norm_cast]; norm_num
theorem bb_le {b : ℝ} (hb : 0 ≤ b) : b / (1 - 1 / (Moulin.P : ℝ)) ≤ 1.0000005 * b := by
  rw [div_le_iff₀ pm_pos, show (Moulin.P : ℝ) = 16476570255361 from by norm_cast]
  nlinarith
theorem fair_of_gate {b cb cb' r0 ρ0 : ℝ} (hb : 0 < b) (hcb : cb ≤ 989 / 1000) (hρ0 : ρ0 ≤ 1 / 2 ^ 41) (k0 : ty.κ)
    (G : ∀ c, Ad.Gate (cst b cb' r0).ρ (b / (1 - 1 / (Moulin.P : ℝ))) (9 * b) (84 / 5 * b) (369 / 500) cb ρ0
      ((par r c s).acts (cst b cb' r0) k0 (cs c s))) :
    MoulinTracked.Rejection.Fair Kit.src (Chain.test r s) b := by
  have ρ2 : (cst b cb' r0).ρ ^ 2 = Kit.src.split / (1 + Kit.src.split) := by
    rw [rho_eq, Real.sq_sqrt (by have := Kit.split_pos; positivity)]
  have e41 := hρ0
  have gp (a : Fp × Chal) : 0 < (Chain.test r s).p₀ a 0 := by
    have := (G a.2).g_pos () (a.1, ()); rwa [show ((par r a.2 s).acts (cst b cb' r0) k0 (cs a.2 s)).g () (a.1, ()) =
      (Chain.test r s).p₀ a 0 from rate_eq r a.2 s b cb' r0 a.1] at this
  have gE (a : Fp × Chal) : ((par r a.2 s).acts (cst b cb' r0) k0 (cs a.2 s)).g () (a.1, ()) = (Chain.test r s).p₀ a 0 :=
    rate_eq r a.2 s b cb' r0 a.1
  have win (a : Fp × Chal) (X : Pair) (h1 : -(84 / 5 * b) ≤ MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X)
      (h2 : MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X ≤ 84 / 5 * b) :
      |((par r a.2 s).acts (cst b cb' r0) k0 (cs a.2 s)).S (cst b cb' r0).ρ () (a.1, ())
        ((cst b cb' r0).sc • spread (Moulin.Rejection.real X))| ≤ 84 / 5 * b := by
    rw [S_eq]; exact abs_le.2 ⟨h1, h2⟩
  refine ⟨fun a => ?_, fun a j => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a j X => ?_, fun a X => ?_,
    fun a j X h => ?_, fun a j X h1 h2 => ?_, fun a j X h1 h2 => ?_, fun a X h1 h2 => ?_⟩
  · have h := (G a.2).v_le () (a.1, ())
    rw [v_eq] at h
    have e : Renyi.sq ((cst b cb' r0).sc • spread ((Chain.test r s).ν a)) =
        (cst b cb' r0).sc ^ 2 * Moulin.Rejection.dot ((Chain.test r s).ν a) ((Chain.test r s).ν a) := by
      simp only [Renyi.sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← Renyi.sq, sq_spread]
    rw [e, sc_sq] at h
    have hr0 : 0 < (cst b cb' r0).ρ ^ 2 := by rw [ρ2]; have := Kit.split_pos; positivity
    have v0 := Kit.var_pos
    clear ρ2
    generalize (cst b cb' r0).ρ ^ 2 = ρ2 at *
    generalize Moulin.Rejection.dot ((Chain.test r s).ν a) ((Chain.test r s).ν a) = dd at *
    rw [div_mul_eq_mul_div, div_le_iff₀ v0] at h
    have h3 : ρ2 * dd ≤ ρ2 * ((b / (1 - 1 / (Moulin.P : ℝ))) ^ 2 * Kit.src.variance) := by
      generalize (b / (1 - 1 / (Moulin.P : ℝ))) = bb at h ⊢
      linarith [h]
    have h' : dd ≤ (b / (1 - 1 / (Moulin.P : ℝ))) ^ 2 * Kit.src.variance := le_of_mul_le_mul_left h3 hr0
    exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := pm_pos; positivity) (bb_le hb.le) 2) v0.le)
  · exact (gp a).le
  · simpa using gp a
  · have := (G a.2).g_le () (a.1, ()); rw [gE] at this; simp only [Fin.sum_univ_one]; norm_num at this ⊢; exact this
  · have := (G a.2).c_le () (a.1, ()); rw [gE] at this; simp only [Fin.sum_univ_one]; norm_num at this hcb ⊢; linarith
  · have := (G a.2).nonneg () (a.1, ()) ((cst b cb' r0).sc • spread (Moulin.Rejection.real X)); rwa [p_eq] at this
  · have := (G a.2).le_one () (a.1, ()) ((cst b cb' r0).sc • spread (Moulin.Rejection.real X)); rw [p_eq] at this; simpa using this
  · exact absurd h (gp a).ne'
  · have hw := (G a.2).window () (a.1, ()) ((cst b cb' r0).sc • spread (Moulin.Rejection.real X))
      (win a X (by norm_num at h1 ⊢; linarith) (by linarith)) (by rw [S_eq]; exact h2)
    rw [p_eq, gE, S_eq] at hw
    refine hw.trans ?_
    have := Real.exp_pos (MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X)
    have := gp a
    have : 0 ≤ (Chain.test r s).p₀ a 0 * Real.exp (MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X) := by positivity
    rw [Fin.eq_zero j]
    nlinarith
  · have hw := (G a.2).above_le () (a.1, ()) ((cst b cb' r0).sc • spread (Moulin.Rejection.real X))
      (win a X (by linarith) (by norm_num at h2 ⊢; linarith)) (by rw [S_eq]; exact h1)
    rw [p_eq, gE, S_eq] at hw
    refine hw.trans ?_
    have := Real.exp_pos (MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X)
    have := gp a
    have : 0 ≤ (Chain.test r s).p₀ a 0 * Real.exp (MoulinTracked.Rejection.theta Kit.src ((Chain.test r s).ν a) X) := by positivity
    rw [Fin.eq_zero j]
    nlinarith
  · have hw := (G a.2).above_ge () (a.1, ()) ((cst b cb' r0).sc • spread (Moulin.Rejection.real X))
      (win a X (by linarith) (by norm_num at h2 ⊢; linarith)) (by rw [S_eq]; exact h1)
    rw [p_eq, gE, S_eq] at hw
    simp only [Fin.sum_univ_one]
    refine le_trans ?_ hw
    have := Real.exp_pos (9 * b)
    have := gp a
    have : 0 ≤ (Chain.test r s).p₀ a 0 * Real.exp (9 * b) := by positivity
    nlinarith

theorem flat_of {D : ℝ≥0∞} (hs : InRange s) (h12 : r.sc1 ≤ r.sc2) (hD : ENNReal.ofReal (2 * r.sc2 * 196 / (1 - 1 / (Moulin.P : ℝ))) ≤ D) :
    MoulinTracked.Rejection.Flat (Chain.test r s) D := by
  have p0 : (0 : ℝ) < 1 - 1 / (Moulin.P : ℝ) := pm_pos
  have one {n : ℕ} (g : ℕ) (hg : g ≤ r.sc2) (o : Out) (v : Vec n ℤ) (hv : size v ≤ 4)
      (i : Fin (n * 256)) : ENNReal.ofReal |((2 * g * scale (sampleInBall o) v i : ℤ) : ℝ) / (1 - 1 / (Moulin.P : ℝ))| ≤ D := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hD
    generalize (1 - 1 / (Moulin.P : ℝ)) = d at p0 ⊢
    rw [abs_div, abs_of_pos p0, div_le_div_iff_of_pos_right p0]
    have h1 := scale_coord o v (range_coord hv) i
    generalize scale (sampleInBall o) v i = z at h1
    have hg' : (g : ℝ) ≤ r.sc2 := by exact_mod_cast hg
    have hz : |(z : ℝ)| ≤ 196 := by exact_mod_cast h1
    rw [show ((2 * g * z : ℤ) : ℝ) = 2 * g * z by push_cast; ring, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      Nat.abs_cast]
    have := abs_nonneg (z : ℝ)
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    nlinarith
  intro a
  by_cases h : Chain.Picked a.2
  · obtain ⟨o, ho⟩ := h.1
    rw [nu_pos r s h]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := one r.sc1 h12 o s.1 hs.1 i; rwa [← ho] at this
    · have := one r.sc2 le_rfl o s.2 hs.2 i; rwa [← ho] at this
  · rw [nu_neg r s h]
    exact ⟨fun i => by simp, fun i => by simp⟩

end Moulin.Proof.Lines.Test
