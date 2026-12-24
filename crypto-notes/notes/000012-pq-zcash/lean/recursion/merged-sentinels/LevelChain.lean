import Mathlib
import WalkLemma
import StepInequality
import PurifiedChain
set_option linter.unusedSectionVars false

/-! The skeleton of Theorem 1(b): Lemma 1, the step of Section F.3, Lemma 10 and the sum over levels.
The interface (β), noise (ν), collapsing gap (χ), LWE hops and collisions (CR) are inequalities between the masses of named events. -/
namespace LevelChain
open Finset Walk LevelStep ProjectorChain Classical
variable (q : ℕ) [NeZero q] (u u' t L : ℕ)
abbrev Y := Matrix (Fin u) (Fin u') (ZMod q)
abbrev Ht := Matrix (Fin t) (Fin u') (ZMod q)
abbrev Gm := Fin u' → Fin L → Coin
noncomputable def un (P : Type) [Fintype P] : P → ℝ := fun _ => (Fintype.card P : ℝ)⁻¹
lemma un_av {P : Type} [Fintype P] (f : P → ℝ) : ∑ p, un P p * f p = av f := by
  simp [un, av, ← mul_sum, div_eq_inv_mul]
lemma un1 (P : Type) [Fintype P] [Nonempty P] : ∑ p, un P p = 1 := by
  have := un_av (P := P) fun _ => 1
  rw [av_const] at this; simpa using this
lemma dg_sq {ι : Type} [Fintype ι] (A B : ι → Prop) (w : V ι) :
    ‖dg A (dg B w)‖^2 = Pr (fun i => ‖w i‖^2) fun i => B i ∧ A i := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : A i <;> by_cases b : B i <;> simp [a, b]

/-- a world with all J uniform: independent of gam; μ already restricted to the side conditions. -/
structure Free (Ω : Type) [Fintype Ω] where
  μ : Ω → ℝ
  μ0 : ∀ ω, 0 ≤ μ ω
  y0 : Ω → Ht q u' t   -- offset, arbitrary
  De : Ω → Matrix (Fin t) (Fin L) (ZMod q)
noncomputable def Free.a {Ω : Type} [Fintype Ω] (w : Free q u' t L Ω) (Λ ρ : ℝ) : ℝ :=
  Pr (fun p : Ω × Gm u' L => w.μ p.1 * un _ p.2)
    fun p => ¬ Box q Λ (w.De p.1) ∧ Box q ρ (w.y0 p.1 + w.De p.1 * (cm q p.2).transpose)
noncomputable def Free.a' {Ω : Type} [Fintype Ω] (w : Free q u' t L Ω) (Λ ρ : ℝ) : ℝ :=
  Pr (fun p : Ω × Gm u' L => w.μ p.1 * un _ p.2)
    fun p => ¬ Box q Λ (w.De p.1) ∧ ¬ Box q ρ (w.y0 p.1 + w.De p.1 * (cm q p.2).transpose)

/-- The joint world i⁺. φ is the state over keys and registers, projected on A*; ρ_i occurs nowhere in it.
Kin and Kout are the test of the skip case and its complement, Pi0 is Π, and F, N are F_x, N_x. -/
structure Lvl (ι Ω : Type) [Fintype ι] [Fintype Ω] (R B Λ β ν χ H CR : ℝ) where
  φ : V ι
  valid0 : ι → Prop
  valid1 : ι → Prop
  y : ι → Y q u u'
  eps0 : ι → Y q u u'
  η : ι → Ht q u' t
  (skip coll Pi0 F N S good Q Gin Gout Kin Kout : ι → Prop)
  cover : ∀ i, φ i ≠ 0 → valid1 i → Box q R (η i) → ¬ (valid0 i ∧ Box q B (eps0 i - y i)) →
    Kin i ∨ coll i ∨ (Pi0 i ∧ F i)
  back : ∀ i, Pi0 i → N i → ¬ skip i ∧ valid1 i ∧ ¬ Box q R (η i)
  backK : ∀ i, Kout i → skip i ∧ valid1 i ∧ ¬ Box q R (η i)
  cr : Pr (fun i => ‖φ i‖^2) coll ≤ CR
  (ws wx : Free q u' t L Ω)
  skip_unplant : Pr (fun i => ‖φ i‖^2) Kin ≤ ws.a q u' t L Λ (R + B) + H
  skip_replant : ws.a' q u' t L Λ (R + B) ≤ Pr (fun i => ‖φ i‖^2) Kout + H
  U : V ι ≃ₗᵢ[ℂ] V ι
  C : V ι →ₗ[ℂ] V ι
  X : ‖dg (fun i => ¬ S i) (U (dg Pi0 φ))‖^2 ≤ β
  hQ : ∀ w i, good i → ¬ Q i → C (dg S w) i = 0
  Nz : ‖dg (fun i => ¬ good i) (C (dg S (U (dg Pi0 φ))))‖^2 ≤ ν
  hQU : ∀ w, U.symm (dg Q w) = dg Q (U.symm w)
  miss : ∀ i, F i → Q i → Gin i
  hit : ∀ i, Gout i → Q i → N i
  collapse_F : ‖dg F (U.symm (dg S (U (dg Pi0 φ))))‖^2 ≤ ‖dg F (U.symm (C (dg S (U (dg Pi0 φ)))))‖^2 + χ
  collapse_N : ‖dg N (U.symm (C (dg S (U (dg Pi0 φ)))))‖^2 ≤ ‖dg N (U.symm (dg S (U (dg Pi0 φ))))‖^2 + χ
  unplant : ‖dg Gin (U.symm (C (dg S (U (dg Pi0 φ)))))‖^2 ≤ wx.a q u' t L Λ (R + B) + H
  replant : wx.a' q u' t L Λ (R + B) ≤ ‖dg Gout (U.symm (C (dg S (U (dg Pi0 φ)))))‖^2 + H

variable [NeZero u']
/-- the score Ψ of a run, at radius r -/
noncomputable def Ψ (κ : ℕ) (r : ℝ) (valid : Prop) (e : Y q u u') : ℝ := if valid then 1 - gq q κ r e else 1
variable {q u u' t L}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] {R B Λ β ν χ H CR : ℝ}
noncomputable def Lvl.P0 (w : Lvl q u u' t L ι Ω R B Λ β ν χ H CR) (κ : ℕ) (r : ℝ) : ℝ :=
  ∑ i, ‖w.φ i‖^2 * Ψ q u u' κ r (w.valid0 i) (w.eps0 i)
noncomputable def Lvl.P1 (w : Lvl q u u' t L ι Ω R B Λ β ν χ H CR) (κ : ℕ) (r : ℝ) : ℝ :=
  ∑ i, ‖w.φ i‖^2 * av fun ρ : Fin u → Fin t → Coin => Ψ q u u' κ r (w.valid1 i) (w.y i + cm q ρ * w.η i)

lemma Pr0 {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (h : ∀ ω, 0 ≤ μ ω) (A) : 0 ≤ Pr μ A :=
  sum_nonneg fun ω _ => by split_ifs; exacts [h ω, le_rfl]

/-- the conditions under which Lemma 1 is applied -/
structure Cond (q u u' t κ : ℕ) (δ r0 R B Λ : ℝ) : Prop where
  κ1 : 1 ≤ κ
  δ1 : δ ≤ 1/100
  hu : 4 * ep κ u ≤ δ
  hu' : (1/2)^u' ≤ δ
  B0 : 0 < B
  R0 : 0 ≤ R
  hfar : far κ r0 R ≤ δ / 2
  hq : (4 * t + 1) * R ≤ q
  hΛ : 2 * (R + B) ≤ Λ

/-- one level: Section F.3 and Lemma 10 -/
theorem level (w : Lvl q u u' t L ι Ω R B Λ β ν χ H CR) {κ : ℕ} {δ r0 : ℝ} (c : Cond q u u' t κ δ r0 R B Λ)
    (r : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hν : 0 ≤ ν) (hχ : 0 ≤ χ) (hH : 0 ≤ H) :
    w.P0 κ (r + √u * B) ≤ (1 + 3.1 * δ) * w.P1 κ r + (CR + 5 * (β + χ + ν) + 5.07 * H) := by
  have e3 : (1:ℝ)/100 ≤ Real.exp (-3) := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (by linarith)
  have δ0 : 0 ≤ δ := le_trans (by positivity) c.hu'
  have δ1 := c.δ1
  have W := fun y ξ hξ η => walk_lemma q (u := u) (t := t) (C := Fin u') κ c.κ1 r r0 R B hr h0 c.R0 c.B0.le c.hq y ξ hξ η
  let St : Step ι (Fin u → Fin t → Coin) (Y q u u') (Ht q u' t) :=
    { μ := fun i => ‖w.φ i‖^2, ν := un _, μ0 := fun _ => by positivity, ν0 := fun _ => by unfold un; positivity
      ν1 := un1 _, act := fun ρ η => cm q ρ * η, g0 := gq q κ (r + √u * B), g1 := gq q κ r, g0n := fun _ => (gq_mem q ..).1
      Sm := Box q R, Close := Box q B, δ := δ, δ0 := δ0, δ1 := by linarith, g1le := fun _ => (gq_mem q ..).2
      mult_walk_bound := fun y ξ η a b => by rw [un_av]; exact (W y ξ b η).2.1 δ c.hu (δ1.trans e3) c.hfar a
      large_noise_bound := fun y η a => by
        have := (W y 0 (fun _ _ => by simpa [nrm] using c.B0.le) η).2.2.1
        have p : 0 < ep κ u := Real.exp_pos _
        rw [un_av]; linarith [this.1 a, this.2, c.hu, c.hfar]
      valid0 := w.valid0, valid1 := w.valid1, y := w.y, η := w.η, eps0 := w.eps0 }
  have d : 0 < 1 - δ := by linarith
  have d0 : 0 ≤ δ / (1 - δ) := by positivity
  have d1 : δ / (1 - δ) ≤ 1/99 := by rw [div_le_iff₀ d]; linarith
  have rat (f : Free q u' t L Ω) : f.a q u' t L Λ (R + B) ≤ δ / (1 - δ) * f.a' q u' t L Λ (R + B) := by
    refine large_shift_ratio f.μ f.μ0 (un _) (un1 _) (fun ω => ¬ Box q Λ (f.De ω))
      (fun ω γ => Box q (R + B) (f.y0 ω + f.De ω * (cm q γ).transpose)) δ (by linarith) fun ω h => ?_
    have := (projection_miss q (R + B) Λ c.hΛ (f.y0 ω) _ h).trans c.hu'
    rw [← un_av] at this
    simpa [Pr] using this
  have ch := chain _ w.U w.C w.F w.N w.S w.good w.Q w.Gin w.Gout β ν χ H _ _ _ d0 d1 hν hχ hH w.X w.hQ
    w.Nz w.hQU w.miss w.hit w.collapse_F w.collapse_N w.unplant (rat w.wx) w.replant
  rw [dg_sq, dg_sq] at ch
  have cF : Pr St.μ St.Fstar ≤ Pr St.μ w.Kin + Pr St.μ w.coll + Pr St.μ fun i => w.Pi0 i ∧ w.F i := by
    unfold Pr; rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have m := St.μ0 i
    by_cases z : w.φ i = 0
    · simp [St, z]
    by_cases f : St.Fstar i
    · have := w.cover i z f.1 f.2.1 f.2.2
      split_ifs <;> first | linarith | tauto
    · split_ifs <;> linarith
  have cN : Pr St.μ w.Kout + Pr St.μ (fun i => w.Pi0 i ∧ w.N i) ≤ Pr St.μ St.Nbad := by
    unfold Pr; rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have m := St.μ0 i
    have a := w.back i
    have b := w.backK i
    have e : St.Nbad i ↔ (w.valid1 i ∧ ¬ Box q R (w.η i)) := Iff.rfl
    split_ifs <;> first | linarith | tauto
  have hF : Pr St.μ St.Fstar ≤ 2 * (δ / (1 - δ)) * Pr St.μ St.Nbad + (CR + 5 * (β + χ + ν) + 5.07 * H) := by
    have a1 := mul_le_mul_of_nonneg_left w.skip_replant d0
    have a2 := w.skip_unplant
    have a3 := rat w.ws
    have a4 := w.cr
    have a5 := mul_le_mul_of_nonneg_left cN d0
    have a6 := mul_nonneg d0 (Pr0 _ St.μ0 w.Kout)
    have a7 := mul_le_mul_of_nonneg_right d1 hH
    have β0 : 0 ≤ β := (sq_nonneg _).trans w.X
    simp only [St] at cF a5 a6 ⊢
    nlinarith
  have e1 : St.P1 = w.P1 κ r := sum_congr rfl fun i _ => congrArg _ (un_av _)
  have := step_factor St _ δ1 hF
  rwa [e1] at this

/-- **The recursion over levels.** World i has weight μ i on A*, the predicate valid i and the position eps i. -/
theorem multistep_bound (D κ : ℕ) (δ : ℝ) (r : ℕ → ℝ) (hr : ∀ i, r i = (D - i + 1) * (√u * B))
    (c : Cond q u u' t κ δ (r 0) R B Λ) {W : Type} [Fintype W] (a1 a2 fin : ℝ)
    (μ : ℕ → W → ℝ) (valid : ℕ → W → Prop) (eps : ℕ → W → Y q u u')
    (w : ∀ i < D, Lvl q u u' t L ι Ω R B Λ β ν χ H CR)
    (hβ : 0 ≤ β) (hν : 0 ≤ ν) (hχ : 0 ≤ χ) (hH : 0 ≤ H) (hC : 0 ≤ CR) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (μ0 : ∀ i ω, 0 ≤ μ i ω)
    -- Lemma 7(c): from world i to the joint world
    (plant : ∀ i h, ∑ ω, μ i ω * Ψ q u u' κ (r i) (valid i ω) (eps i ω) ≤ (w i h).P0 κ (r i) + a1)
    -- Lemma 8: from the joint world to world i+1
    (merge : ∀ i h, (w i h).P1 κ (r (i+1)) ≤ ∑ ω, μ (i+1) ω * Ψ q u u' κ (r (i+1)) (valid (i+1) ω) (eps (i+1) ω) + a2)
    -- world D
    (top : Pr (μ D) (fun ω => ¬ (valid D ω ∧ Box q B (eps D ω))) ≤ fin) :
    Pr (μ 0) (fun ω => ¬ valid 0 ω) ≤
      Real.exp (3.1 * δ * D) * (D * (a1 + 1.031 * a2 + CR + 5 * (β + χ + ν) + 5.07 * H) + fin) := by
  have δ0 : 0 ≤ δ := le_trans (by positivity) c.hu'
  have u0 : 0 < u := by
    rcases u with _ | u
    · have := c.hu; have := c.δ1
      have := Real.one_le_exp (show (0:ℝ) ≤ 3 * κ / 2 - 13 * (0:ℕ) / 80 by simp; positivity)
      unfold ep at *; linarith
    · omega
  have s : 0 < √(u:ℝ) * B := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast u0)) c.B0
  refine le_trans ?_ (levels (fun i => ∑ ω, μ i ω * Ψ q u u' κ (r i) (valid i ω) (eps i ω)) D _ _ fin
    (by positivity) (by positivity) ((Pr0 _ (μ0 D) _).trans top) (fun i h => ?_) (le_trans ?_ top))
  · refine sum_le_sum fun ω _ => ?_
    by_cases v : valid 0 ω
    · simp only [v, Ψ, not_true, ite_false, ite_true]
      exact mul_nonneg (μ0 _ ω) (by linarith [(gq_mem q κ (r 0) (eps 0 ω)).2])
    · simp [v, Ψ]
  · have i1 : (i:ℝ) + 1 ≤ D := by exact_mod_cast h
    have i0 : (0:ℝ) ≤ i := by positivity
    have l := level (w i h) c (r (i+1)) (by rw [hr]; push_cast; nlinarith) (by rw [hr, hr]; push_cast; nlinarith) hν hχ hH
    rw [show r (i+1) + √u * B = r i by rw [hr, hr]; push_cast; ring] at l
    have := mul_le_mul_of_nonneg_left (merge i h) (show 0 ≤ 1 + 3.1 * δ by positivity)
    have := mul_le_mul_of_nonneg_right c.δ1 h2
    linarith [plant i h]
  · refine sum_le_sum fun ω _ => ?_
    split_ifs with k
    swap
    · have k := not_not.1 k
      have := (walk_lemma q (t := t) κ c.κ1 (r D) (r D) R B (by rw [hr]; linarith) le_rfl c.R0 c.B0.le c.hq 0 _ k.2 0).1.2
        (by rw [hr]; linarith)
      simp [Ψ, k.1, this]
    · refine mul_le_of_le_one_right (μ0 _ _) ?_
      unfold Ψ; split_ifs
      · linarith [(gq_mem q κ (r D) (eps D ω)).1]
      · rfl

/-- The parameters of Section F.1 meet the conditions. -/
theorem cond_of_params (κ : ℕ) (δ r0 B : ℝ) (κ1 : 1 ≤ κ) (δ0 : 0 < δ) (δ1 : δ ≤ 1/100) (r00 : 0 < r0) (B0 : 0 < B)
    (hu : 6.4 * (Real.log (4 / δ) + 1.5 * κ) ≤ u) (hu' : Real.logb 2 (1 / δ) ≤ u')
    (R : ℝ) (hR : R = 2 * r0 * √(2 * (2 / δ)^(1 / κ : ℝ) - 1))
    (p : ℕ) (Δ Bx : ℝ) (hp : t < p) (hΔ : p * Δ ≤ q) (x0 : 0 ≤ Bx) (dec : 2 * (2 * (R + B) + Bx) < Δ) :
    Cond q u u' t κ δ r0 R B (2 * (R + B)) := by
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have hq : (4 * t + 1) * R ≤ q := by
    have : (t:ℝ) + 1 ≤ p := by exact_mod_cast hp
    have t0 : (0:ℝ) ≤ t := by positivity
    nlinarith [mul_le_mul this (show 4 * R ≤ Δ by linarith) (by positivity) (by positivity)]
  have k0 : (0:ℝ) < κ := by exact_mod_cast κ1
  have one : 1 ≤ (2 / δ)^(1 / κ : ℝ) := Real.one_le_rpow (by rw [le_div_iff₀ δ0]; linarith) (by positivity)
  refine ⟨κ1, δ1, ?_, ?_, B0, R0, le_of_eq ?_, hq, le_rfl⟩
  · have u0 : (0:ℝ) ≤ u := by positivity
    have : ep κ u ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at this; linarith
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast, div_le_iff₀ δ0] at hu'
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  · have : (R / 2)^2 = r0^2 * (2 * (2 / δ)^(1 / κ : ℝ) - 1) := by
      rw [hR, show 2 * r0 * √(2 * (2 / δ)^(1 / κ : ℝ) - 1) / 2 = r0 * √(2 * (2 / δ)^(1 / κ : ℝ) - 1) by ring, mul_pow,
        Real.sq_sqrt (by linarith)]
    rw [far, this, show 2 * r0^2 / (r0^2 + r0^2 * (2 * (2 / δ)^(1 / κ : ℝ) - 1)) = ((2 / δ)^(1 / κ : ℝ))⁻¹ by field_simp; ring,
      inv_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega), inv_div]

/-- With the costs of Lemmas 7 and 8, the bound is 2.2 (D ε₁ + ν). -/
theorem tally (D u u' t : ℕ) (δ Adv st CR β χ ν : ℝ) (δ0 : 0 ≤ δ) (hD : δ * D ≤ 1/4) (hu' : 3 ≤ u')
    (h1 : 0 ≤ Adv) (h2 : 0 ≤ st) (h3 : 0 ≤ CR) (h4 : 0 ≤ β) (h5 : 0 ≤ χ) (h6 : 0 ≤ ν) :
    Real.exp (3.1 * δ * D) * (D * (((t + (u + t) * u') * Adv + st) + 1.031 * ((t + t * u') * Adv + 2 * st) + CR +
      5 * (β + χ + ν) + 5.07 * ((u + t) * u' * Adv + st)) + ν) ≤
    2.2 * (D * (CR + 5 * (β + χ + ν) + 8 * (u + t) * u' * Adv + 9 * st) + ν) := by
  have e : Real.exp (3.1 * δ * D) ≤ 2.2 := by
    refine (Real.exp_le_exp.2 (show _ ≤ (0.775:ℝ) by linarith)).trans ?_
    have := Real.exp_bound' (x := 0.775) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have a : (3:ℝ) ≤ u' := by exact_mod_cast hu'
  have t0 : (0:ℝ) ≤ t := by positivity
  have u0 : (0:ℝ) ≤ u := by positivity
  refine mul_le_mul e (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) (by positivity) (by norm_num)
  have : 2.031 * (t:ℝ) + 1.031 * (t * u') + 6.07 * ((u + t) * u') ≤ 8 * ((u + t) * u') := by
    nlinarith [mul_nonneg u0 (show (0:ℝ) ≤ u' by positivity), mul_le_mul_of_nonneg_left a t0]
  nlinarith [mul_le_mul_of_nonneg_right this h1]

/-- D = 64 and κ = 1 allow u = 54 and u' = 8 -/
theorem example_params : 6.4 * (Real.log (4 / (1/256)) + 1.5 * (1:ℕ)) ≤ (54:ℕ) ∧ Real.logb 2 (1 / (1/256)) ≤ (8:ℕ) := by
  constructor
  · have : Real.log (4 / (1/256)) = 10 * Real.log 2 := by
      rw [show (4 / (1/256) : ℝ) = 2^10 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_lt_d9; push_cast; linarith
  · rw [show (1 / (1/256) : ℝ) = 2^8 by norm_num, Real.logb_pow]; simp

/-- the conditions hold at the shape of the third row of Section L.1, with p = 2^80 and B = B_x = 2^56 -/
theorem example_cond : ∃ R, Cond (2^154) 54 8 237 1 (1/256) (65 * (√(54:ℕ) * 2^56)) R (2^56) (2 * (R + 2^56)) := by
  have s1 : √((54:ℕ):ℝ) ≤ 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 : 0 < √((54:ℕ):ℝ) := Real.sqrt_pos.2 (by norm_num)
  have s2 : √(2 * (2 / (1/256) : ℝ)^(1 / (1:ℕ) : ℝ) - 1) ≤ 32 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨_, cond_of_params 1 _ _ _ le_rfl (by norm_num) (by norm_num) (by positivity) (by positivity)
    example_params.1 example_params.2 _ rfl (2^80) (2^74) (2^56) (by norm_num) (by norm_num) (by norm_num) ?_⟩
  calc _ ≤ 2 * (2 * ((2 * (65 * (8 * 2^56)) * 32 : ℝ) + 2^56) + 2^56) := by gcongr
    _ < _ := by norm_num

/-- A joint world with no error at all, one outcome of mass 1 and given views. It exists when the lower view is valid and
close, and also when the step is long, whatever the lower view is: the hypotheses do not assume that the view is valid. -/
noncomputable def Lvl.point (v0 : Prop) (y e : Y q u u') (η : Ht q u' t)
    (h : Box q R η → v0 ∧ Box q B (e - y)) : Lvl q u u' t L Unit Unit R B Λ 0 0 0 0 0 where
  φ := WithLp.toLp 2 fun _ => 1
  valid0 _ := v0
  valid1 _ := True
  y _ := y
  eps0 _ := e
  η _ := η
  skip _ := False
  coll _ := False
  Pi0 _ := True
  F _ := False
  N _ := ¬ Box q R η
  S _ := True
  good _ := True
  Q _ := True
  Gin _ := False
  Gout _ := ¬ Box q R η
  Kin _ := False
  Kout _ := False
  cover _ _ _ a b := absurd (h a) b
  back _ _ a := ⟨id, trivial, a⟩
  backK _ a := a.elim
  cr := by simp [Pr]
  ws := ⟨0, fun _ => le_rfl, 0, 0⟩
  wx := ⟨0, fun _ => le_rfl, 0, 0⟩
  skip_unplant := by simp [Pr, Free.a]
  skip_replant := by simp [Pr, Free.a']
  U := .refl _ _
  C := .id
  X := by simp [dg, EuclideanSpace.norm_sq_eq]
  hQ _ _ _ a := absurd trivial a
  Nz := by simp [dg, EuclideanSpace.norm_sq_eq]
  hQU _ := rfl
  miss _ a := a.elim
  hit _ a _ := a
  collapse_F := by simp
  collapse_N := by simp
  unplant := by simp [dg, EuclideanSpace.norm_sq_eq, Pr, Free.a]
  replant := by simp [Pr, Free.a']

/-- In the world where the lower view is invalid and the step is long, the score after the step is close to 1. -/
theorem long_step_seen {κ : ℕ} {δ r0 : ℝ} (c : Cond q u u' t κ δ r0 R B Λ) (r : ℝ) (hr : 0 < r) (h0 : r ≤ r0)
    (y e : Y q u u') (η : Ht q u' t) (h : ¬ Box q R η) :
    1 ≤ (1 + 3.1 * δ) * (Lvl.point (L := L) (B := B) (Λ := Λ) False y e η fun a => absurd a h).P1 κ r := by
  simpa [Lvl.P0, Lvl.point, Ψ] using
    level (Lvl.point (L := L) (B := B) (Λ := Λ) False y e η fun a => absurd a h) c r hr h0 le_rfl le_rfl le_rfl
/-- The honest chain, of mass 1, meets the hypotheses of multistep_bound with every error zero. -/
example (D κ : ℕ) (δ : ℝ) (r : ℕ → ℝ) (hr : ∀ i, r i = (D - i + 1) * (√u * B)) (c : Cond q u u' t κ δ (r 0) R B Λ) :
    Pr (fun _ : Unit => (1:ℝ)) (fun _ => ¬ True) ≤
      Real.exp (3.1 * δ * D) * (D * (0 + 1.031 * 0 + 0 + 5 * (0 + 0 + 0) + 5.07 * 0) + 0) :=
  have z : Box q B (0 : Y q u u') := fun _ _ => by simpa [nrm] using c.B0.le
  multistep_bound (L := 1) D κ δ r hr c 0 0 0 (fun _ _ => 1) (fun _ _ => True) (fun _ _ => 0)
    (fun _ _ => Lvl.point True 0 0 0 fun _ => ⟨trivial, by simpa using z⟩) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun _ _ => zero_le_one) (fun _ _ => by simp [Lvl.P0, Lvl.point]) (fun _ _ => by simp [Lvl.P1, Lvl.point, av_const])
    (by simp [Pr, z])
end LevelChain
#print axioms LevelChain.level
#print axioms LevelChain.multistep_bound
#print axioms LevelChain.cond_of_params
#print axioms LevelChain.tally
#print axioms LevelChain.example_cond
#print axioms LevelChain.long_step_seen
