import Model.Lighter.Sm2D
import Model.Lighter.Noise
import Model.Lighter.Fun
import Model.Smooth.DeliverSmooth
/-! Smoothing, read on the laws: w is flat under the rounding noise. -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 3000
namespace Lighter.Sm2
open Lean.Grind Sig Sig.Exp Sm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho pm mass Noise.avgVec prodTo
open Skel (Dist Dom)
open Sig.Real (ofRat)
open Sig.Assemble (Rq coef ofInts)

open Classical in
noncomputable def badL (k l σ₁ σ₂ : Nat) (A : E2E.Mat) : Bool :=
  decide (¬ Smooth (l * 256 + k * 256) (k * 256) (tvG l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG k l A) (((2 ^ 1000 : Nat) : ℝ)⁻¹))

theorem phiG_cut (k l : Nat) (v : Nat → Nat) :
    phiG k l (fun r c => if r < k ∧ c < l then ofInts fun j => v (256 * (l * r + c) + j) else 0) = phiG k l (matG l v) := by
  funext y m
  unfold phiG
  split
  · next h =>
    have e : mv l (fun r c => if r < k ∧ c < l then ofInts fun j => v (256 * (l * r + c) + j) else 0) (polyQ y) (m / 256)
        = mv l (matG l v) (polyQ y) (m / 256) := by
      unfold mv matG
      exact sumTo_congr (fun c hc => by dsimp only; rw [if_pos ⟨by omega, hc⟩])
    rw [e]
  · rfl

theorem rare (Λ : Level) (σ₁ σ₂ : Nat) (h : badG Λ.k Λ.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹)
    * ((2 ^ (2100 - 1000 - 1) : Nat) : ℝ) ≤ 1) : Λ.matLaw.Pr (badL Λ.k Λ.l σ₁ σ₂) ≤ 1 / 2 ^ 1000 := by
  apply Real.ofRat_le.1
  have e : ofRat (Λ.matLaw.Pr (badL Λ.k Λ.l σ₁ σ₂))
      = badG Λ.k Λ.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹) := by
    unfold Level.matLaw Dist.Pr E2E.draws E2E.unifNat badG
    rw [Dist.E_map, E_prodF_unif (by decide), Nat.mul_assoc]
    refine Noise.avgVec_congr _ (fun v _ => ?_)
    unfold badL
    rw [phiG_cut]
    exact dl_ind_iv _ _ _
  rw [e, dl_ofRat_inv_pow]
  have s0 := badG_nonneg Λ.k Λ.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) (((2 ^ 1000 : Nat) : ℝ)⁻¹)
  have c : ((2 ^ 1000 : Nat) : ℝ) ≤ ((2 ^ (2100 - 1000 - 1) : Nat) : ℝ) := Noise.cast_le (Nat.pow_le_pow_right (by decide) (by decide))
  have p : (0 : ℝ) < ((2 ^ 1000 : Nat) : ℝ) := Noise.cast_pos (Nat.two_pow_pos _)
  apply Noise.le_of_mul_le p
  rw [Field.mul_inv_cancel (Noise.cast_ne (Nat.two_pow_pos _)), CommSemiring.mul_comm]
  exact Std.le_trans (Noise.mul_le_left s0 c) h

def toFq (k : Nat) (w : Vq) : Nat → Fq := fun m => if m < k * 256 then (w (m / 256)).coeff (m % 256) else 0
theorem phiG_abar (Λ : Level) (A : E2E.Mat) (y : Nat → Int) : phiG Λ.k Λ.l A y = toFq Λ.k (Λ.abar A y) := by
  funext m
  unfold phiG toFq Level.abar
  split
  · next h => rw [if_pos (show m / 256 < Λ.k by omega)]; rfl
  · rfl

theorem flat_ge (Λ : Level) (w : Vq) (hw : ∀ i, Λ.k ≤ i → w i = 0) : ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256) ≤ pm Λ.flat w := by
  unfold Level.flat
  have hd : Λ.d2 = Λ.k * 256 := Nat.mul_comm _ _
  rw [hd, ← dl_pm_draws_unif 𝐪ₙ (Λ.k * 256) (v := cut (Λ.k * 256) fun m => ((w (m / 256)).coeff (m % 256)).val) (supp_cut _ _)
    (fun i hi => by rw [cut_lt _ hi]; exact ZP.val_lt _)]
  refine (pm_map _ _ w).term_le (funext fun i => ?_)
  show (if i < Λ.k then _ else _) = w i
  split
  · next h =>
    refine NP.ext_coeff (fun j hj => ?_)
    unfold ofInts
    rw [NP.coeff_ofCoeffs _ hj]
    dsimp only
    rw [cut_lt _ (by omega), show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
    exact ZP.intCast_val _
  · next h => exact (hw i (by omega)).symm

def yOf (d : Nat) (N e : Nat → Int) : Nat → Int := fun n => if n < d then roundTo (N n + e n) else 0
def rOf (d : Nat) (N e : Nat → Int) : Nat → Int := fun n => if n < d then N n + e n - 𝐩 * roundTo (N n + e n) else 0
def view (Λ : Level) (A : E2E.Mat) (d : Nat) (N e : Nat → Int) : (Nat → Int) × Vq := (rOf d N e, Λ.abar A (yOf d N e))
def flatView (Λ : Level) (d : Nat) : Dist ((Nat → Int) × Vq) :=
  (E2E.draws (E2E.unifNat 𝐩ₙ) 0 d).bind fun r => Λ.flat.map fun w => (fun n => if n < d then cmod (r n) 𝐩 else 0, w)

theorem flatView_ge (Λ : Level) (d : Nat) (r : Nat → Int) (w : Vq) (hr : ∀ n, n < d → -8145765324 ≤ r n ∧ r n ≤ 8145765324)
    (hr0 : Supp d r) (hw : ∀ i, Λ.k ≤ i → w i = 0) :
    ((𝐩ₙ : ℝ)⁻¹) ^ d * ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256) ≤ pm (flatView Λ d) (r, w) := by
  unfold flatView
  have a := (pm_bind (E2E.draws (E2E.unifNat 𝐩ₙ) 0 d) (fun r => Λ.flat.map fun w =>
    ((fun n => if n < d then cmod (r n) 𝐩 else 0 : Nat → Int), w)) (r, w)).term_le (a := cut d fun n => (r n % 𝐩).toNat) trivial
  refine Std.le_trans ?_ a
  rw [dl_pm_draws_unif _ _ (supp_cut _ _) (fun i hi => by rw [cut_lt _ hi]; omega)]
  apply Noise.mul_le_left (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
  refine Std.le_trans (flat_ge Λ w hw) ((pm_map _ _ (r, w)).term_le (Prod.ext (funext fun n => ?_) rfl))
  show (if n < d then cmod ((cut d (fun n => (r n % 𝐩).toNat) n : Nat) : Int) 𝐩 else 0) = r n
  split
  · next h => rw [cut_lt _ h]; have := hr n h; unfold cmod; split <;> omega
  · next h => exact (hr0 n (by omega)).symm

theorem coeff_le {t : ℝ} (ht : 0 < t) (e Y a : Int) (h : 𝐩 * Y = a + e) :
    DG t 0 e ≤ rho (t / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) ((Y : ℝ) - (a : ℝ) / (𝐩ₙ : ℝ))
      * ((𝐩ₙ : ℝ)⁻¹ * (G (t / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))))⁻¹) := by
  have P0 : (0 : ℝ) < (𝐩ₙ : ℝ) := Noise.cast_pos (by decide)
  have c : (𝐩ₙ : ℝ) * (Y : ℝ) = (a : ℝ) + (e : ℝ) := by
    rw [← Ring.intCast_add, ← h, Ring.intCast_mul, ← Ring.intCast_natCast]; rfl
  generalize (𝐩ₙ : ℝ) = p at *
  have pn : p ≠ 0 := by grind
  have u0 := kn_div_pos ht (Noise.mul_pos' P0 P0)
  have e1 : p * p * (t / (p * p)) = t := by grind
  have s1 := rho_scale pn u0 ((Y : ℝ) - (a : ℝ) / p)
  have s2 := G_scale P0 u0
  rw [e1] at s1 s2
  rw [show p * ((Y : ℝ) - (a : ℝ) / p) = (e : ℝ) - 0 by grind] at s1
  have d := kn_DG_zero_le ht e
  rw [s1, s2] at d
  have g := G_pos u0
  apply Noise.le_of_mul_le (Noise.mul_pos' P0 g)
  generalize G (t / (p * p)) = γ at *
  generalize rho (t / (p * p)) ((Y : ℝ) - (a : ℝ) / p) = ρ at *
  have gn : γ ≠ 0 := by grind
  have e2 : p * γ * (ρ * (p⁻¹ * γ⁻¹)) = ρ := by grind
  rw [e2]; grind

theorem view_le (Λ : Level) (A : E2E.Mat) {d : Nat} (De : Dist (Nat → Int)) {F ε : ℝ} (F0 : 0 ≤ F) (t : Nat → ℝ) (t0 : ∀ n, 0 < t n)
    (hle : ∀ e, pm De e ≤ F * prodTo d fun n => DG (t n) 0 (e n)) (hsup : ∀ e, De.Supp e → Supp d e) (N : Nat → Int)
    (hS : Smooth d (Λ.k * 256) (fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) (phiG Λ.k Λ.l A) ε) (z : (Nat → Int) × Vq) :
    pm (De.map (view Λ A d N)) z ≤ F * (1 + ε) * (((𝐩ₙ : ℝ)⁻¹) ^ d * ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256)) := by
  have P0 : (0 : ℝ) < (𝐩ₙ : ℝ) := Noise.cast_pos (by decide)
  have Q0 : (0 : ℝ) < (𝐪ₙ : ℝ) := Noise.cast_pos (by decide)
  have ht : ∀ n, n < d → 0 < t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ)) := fun n _ => kn_div_pos (t0 n) (Noise.mul_pos' P0 P0)
  have g := GV_pos ht
  let c : Nat → ℝ := fun n => ((N n - z.1 n : Int) : ℝ) / (𝐩ₙ : ℝ)
  have K0 : 0 ≤ F * (((𝐩ₙ : ℝ)⁻¹) ^ d * (GV d fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ)))⁻¹) :=
    Noise.mul_nonneg' F0 (Noise.mul_nonneg' (pow_nonneg' (Noise.inv_nonneg' (Std.le_of_lt P0)) _)
      (Noise.inv_nonneg' (Std.le_of_lt g)))
  have ex : ∀ e, view Λ A d N e = z → ∀ n, n < d → 𝐩 * yOf d N e n = N n - z.1 n + e n := by
    intro e he n hn
    have b : z.1 n = N n + e n - 𝐩 * roundTo (N n + e n) := by rw [← he]; exact if_pos hn
    unfold yOf
    rw [if_pos hn, b]; omega
  have M := ((mass_hasSum ht c (fun y => phiG Λ.k Λ.l A y = toFq Λ.k z.2)).ub.inj (T := fun e => Supp d e ∧ view Λ A d N e = z)
    (yOf d N) (fun e he => ⟨fun n hn => if_neg (by omega), by rw [phiG_abar, ← he.2]; rfl⟩)
    (fun e e' he he' h => he.1.ext he'.1 (fun n hn => by
      have a := ex e he.2 n hn
      have b := ex e' he'.2 n hn
      rw [h] at a; omega))).mul_left K0
  have S1 : SumLe (fun e => Supp d e ∧ view Λ A d N e = z) (pm De) _ :=
    M.mono (fun _ h => h) (fun e he => by
      refine Std.le_trans (hle e) ?_
      rw [Semiring.mul_assoc]
      apply Noise.mul_le_left F0
      refine Std.le_trans (prodTo_le (fun n _ => Std.le_of_lt (DG_pos (t0 n) 0 _))
        (fun n hn => coeff_le (t0 n) (e n) (yOf d N e n) _ (ex e he.2 n hn))) (Std.le_of_eq ?_)
      rw [prodTo_mul, prodTo_mul, prodTo_const, dl_prodTo_inv, CommSemiring.mul_comm]
      rfl)
  have S2 := (pm_map De (view Λ A d N) z).least _ (S1.of_supp (fun e he => by
    by_cases hs : De.Supp e
    · exact Or.inl ⟨hsup e hs, he⟩
    · right; rw [pm_eq_zero hs]; exact Std.le_refl _))
  refine Std.le_trans S2 ?_
  have sm := (hS (toFq Λ.k z.2) (fun m hm => if_neg (by omega)) c).2
  have qi := Noise.pow_mul_inv_pow (a := (𝐪ₙ : ℝ)) (by grind) (Λ.k * 256)
  have gi := Field.mul_inv_cancel (a := GV d fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) (by grind)
  have q0 : 0 ≤ ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256) := pow_nonneg' (Noise.inv_nonneg' (Std.le_of_lt Q0)) _
  have k := Noise.mul_le_left (Noise.mul_nonneg' K0 q0) sm
  generalize mass d (fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) c (fun y => phiG Λ.k Λ.l A y = toFq Λ.k z.2) = μ at *
  generalize (GV d fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ)))⁻¹ = γi at *
  generalize (GV d fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) = γ at *
  generalize ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256) = qI at *
  generalize (𝐪ₙ : ℝ) ^ (Λ.k * 256) = qq at *
  generalize ((𝐩ₙ : ℝ)⁻¹) ^ d = pI at *
  have e1 : F * (pI * γi) * qI * (qq * μ) = F * (pI * γi) * μ * (qq * qI) := by grind
  have e2 : F * (pI * γi) * qI * (γ * (1 + ε)) = F * (1 + ε) * (pI * qI) * (γ * γi) := by grind
  rwa [e1, e2, qi, gi, Semiring.mul_one, Semiring.mul_one] at k

theorem view_dom (Λ : Level) (A : E2E.Mat) {d : Nat} (De : Dist (Nat → Int)) {F ε : ℝ} {F' : Rat} (F0 : 0 ≤ F) (F1 : 0 ≤ F')
    (hF : F * (1 + ε) ≤ ofRat F') (t : Nat → ℝ) (t0 : ∀ n, 0 < t n)
    (hle : ∀ e, pm De e ≤ F * prodTo d fun n => DG (t n) 0 (e n)) (hsup : ∀ e, De.Supp e → Supp d e) (N : Nat → Int)
    (hS : Smooth d (Λ.k * 256) (fun n => t n / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) (phiG Λ.k Λ.l A) ε) :
    Dom F' (De.map fun e => Λ.abar A (yOf d N e)) Λ.flat := by
  have F0' : (0 : ℝ) ≤ ofRat F' := Real.ofRat_le.2 F1
  have h : Dom F' (De.map (view Λ A d N)) (flatView Λ d) := dom_of_pm (fun z => by
    by_cases hz : ∃ e, view Λ A d N e = z
    · obtain ⟨e, rfl⟩ := hz
      have a := view_le Λ A De F0 t t0 hle hsup N hS (view Λ A d N e)
      have b := flatView_ge Λ d (view Λ A d N e).1 (view Λ A d N e).2
        (fun n hn => by
          show -8145765324 ≤ rOf d N e n ∧ rOf d N e n ≤ 8145765324
          unfold rOf roundTo; rw [if_pos hn]; omega)
        (fun n hn => if_neg (by omega)) (fun i hi => if_neg (by omega))
      have u0 : (0 : ℝ) ≤ ((𝐩ₙ : ℝ)⁻¹) ^ d * ((𝐪ₙ : ℝ)⁻¹) ^ (Λ.k * 256) :=
        Noise.mul_nonneg' (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
          (pow_nonneg' (Noise.inv_nonneg' (Noise.cast_nonneg _)) _)
      exact Std.le_trans a (Std.le_trans (Noise.mul_le_right u0 hF) (Noise.mul_le_left F0' b))
    · rw [(pm_map De (view Λ A d N) z).unique (hasSum_empty (fun e he => hz ⟨e, he⟩))]
      exact Noise.mul_nonneg' F0' (pm_nonneg _ _))
  intro g hg
  have a := h (fun z => g z.2) (fun z => hg _)
  have m : (E2E.draws (E2E.unifNat 𝐩ₙ) 0 d).mass = 1 := dl_mass_draws (dl_mass_unif (by decide)) 0 d
  unfold flatView at a
  simp only [Dist.E_map, Dist.E_bind] at a ⊢
  rw [Dist.E_const, m, Rat.one_mul] at a
  exact a

theorem width_le {R : Row} {F : Rat} (hw : R.Wide F) {σ₁ σ₂ : Nat} (g1 : 0 < R.p1.G) (g2 : 0 < R.p2.G)
    (w1 : ((σ₁ * σ₁ : Nat) : Rat) * R.p1.G ≤ R.p1.al * R.L) (w2 : ((σ₂ * σ₂ : Nat) : Rat) * R.p2.G ≤ R.p2.al * R.L)
    {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 63) (n : Nat) :
    tvG R.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) n ≤ ofRat (R.tEq f n) / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ)) := by
  have P0 : (0 : ℝ) < (𝐩ₙ : ℝ) := Noise.cast_pos (by decide)
  have key : ∀ (σ : Nat) (p : Part), 0 < p.G → (σ : Rat) * p.G ≤ p.al * R.L → p.al * R.L * 𝐩ₙ ^ 2 ≤ R.tEq f n * p.G →
      (σ : ℝ) ≤ ofRat (R.tEq f n) / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ)) := by
    intro σ p g a b
    have g' : (0 : Rat) < p.G := Rat.natCast_pos.2 g
    have c := Rat.mul_le_mul_of_nonneg_right a (show (0 : Rat) ≤ ((𝐩ₙ : Nat) : Rat) ^ 2 by decide +kernel)
    have h : (σ : Rat) * (((𝐩ₙ : Nat) : Rat) * ((𝐩ₙ : Nat) : Rat)) ≤ R.tEq f n := by
      apply Noise.le_of_mul_le g'
      have := Rat.le_trans c b
      generalize ((𝐩ₙ : Nat) : Rat) = P at *
      grind
    have a := Real.ofRat_le.2 h
    rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast] at a
    have b := kn_div_le (a := (σ : ℝ)) (b := 1) (c := ofRat (R.tEq f n)) (by grind) (Noise.mul_pos' P0 P0)
      (by rw [Semiring.mul_one]; exact a)
    rwa [show (σ : ℝ) / 1 = (σ : ℝ) by grind] at b
  have r := (hw.width f n h1 h2).1
  unfold tvG
  unfold Row.part Level.d1 at r
  split
  · next h => rw [if_pos (by omega)] at r; exact key _ _ g1 w1 r
  · next h => rw [if_neg (by omega)] at r; exact key _ _ g2 w2 r

theorem flat_of {R : Row} (hw : R.Wide (1 + 3 / 2 ^ 83)) {σ₁ σ₂ : Nat} (s1 : 0 < σ₁) (s2 : 0 < σ₂) (g1 : 0 < R.p1.G) (g2 : 0 < R.p2.G)
    (w1 : ((σ₁ * σ₁ : Nat) : Rat) * R.p1.G ≤ R.p1.al * R.L) (w2 : ((σ₂ * σ₂ : Nat) : Rat) * R.p2.G ≤ R.p2.al * R.L)
    (A : E2E.Mat) (hA : badL R.k R.l σ₁ σ₂ A = false) (f : Nat) (h1 : 1 ≤ f) (h2 : f ≤ 63) (x xa : Nat → Int) :
    Dom (1 + 1 / 2 ^ 81) ((R.rounded f x xa).map (R.abar A)) R.flat := by
  have hd : R.l * 256 + R.k * 256 = R.d := by unfold Level.d Level.d1 Level.d2; omega
  have P0 : (0 : ℝ) < (𝐩ₙ : ℝ) := Noise.cast_pos (by decide)
  have hS : Smooth (R.l * 256 + R.k * 256) (R.k * 256) (tvG R.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ)) (phiG R.k R.l A)
      (((2 ^ 1000 : Nat) : ℝ)⁻¹) := by
    unfold badL at hA
    exact Classical.byContradiction (@_root_.of_decide_eq_false _ (_) hA)
  have tp : ∀ i, 0 < tvG R.l ((σ₁ * σ₁ : Nat) : ℝ) ((σ₂ * σ₂ : Nat) : ℝ) i :=
    tvG_pos (Noise.cast_pos (Nat.mul_pos s1 s1)) (Noise.cast_pos (Nat.mul_pos s2 s2))
  have wl := width_le hw g1 g2 w1 w2 h1 h2
  have hW := hS.widen (t' := fun n => ofRat (R.tEq f n) / ((𝐩ₙ : ℝ) * (𝐩ₙ : ℝ))) (fun i _ => tp i) (fun i _ => wl i)
  rw [hd] at hW
  have t0 : ∀ n, 0 < ofRat (R.tEq f n) := fun n => by
    have a := Noise.mul_pos' (Std.lt_of_lt_of_le (tp n) (wl n)) (Noise.mul_pos' P0 P0)
    rwa [Field.div_mul_cancel (by have := Noise.mul_pos' P0 P0; grind)] at a
  have hF : ofRat (1 + 3 / 2 ^ 83) * (1 + ((2 ^ 1000 : Nat) : ℝ)⁻¹) ≤ ofRat (1 + 1 / 2 ^ 81) := by
    rw [← dl_ofRat_inv_pow, ← Real.ofRat_one, ← Real.ofRat_add, ← Real.ofRat_mul]
    exact Real.ofRat_le.2 (by decide +kernel)
  have D := fun N => view_dom R.toLevel A (R.eLaw f) (Real.ofRat_le.2 (by decide +kernel)) (by decide +kernel) hF
    (fun n => ofRat (R.tEq f n)) t0 (hw.le f h1 h2) (fun e he => (hw.supp f h1 h2 e he).1) N hW
  intro g hg
  unfold Row.rounded
  simp only [Dist.E_map, Dist.E_bind]
  rw [Dist.E_comm]
  refine Dist.E_le_const _ (Rat.mul_nonneg (by decide +kernel) (Dist.E_nonneg _ hg)) (fun κ _ => ?_)
  have a := D (fun n => 𝐪 * R.lam n * (x n - xa n) + κ n) g hg
  rw [Dist.E_map] at a
  refine Rat.le_trans (Skel.le_of_eq' (Dist.E_congr _ fun e => ?_)) a
  congr 2
  funext n
  unfold yOf
  rw [Int.add_right_comm]
end Lighter.Sm2
