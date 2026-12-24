import QuantumJoin.DepositSpendRun
/-! The second bound of Theorem A1 at one choice of the free parameters, for the base set's grinding bits and up to 2^38 transactions. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace LedgerJoin.PinRoute
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par BindingLedger.RealWidths FlatLedger.PaymentProof SpendWitness
/-- Thresholds 2^-87, and 2^-85 in the last round. -/
def τb (i : ℕ) : ℝ := if i < 5 then 1 / 2 ^ 87 else 1 / 2 ^ 85
def γb (i : ℕ) : ℝ := if i = 0 then 2.01 else 1.01
/-- Fill with ζ = 1/2, 28 epochs, a window of 3.261 · 10^9 and 21 turns. -/
def Φb : FPar := ⟨8.1, 1 / 2, 65536, 128, 28, 3261000000, 21⟩
theorem thresholds_b : Thresholds bits6 τb γb (1.01 / 2 ^ 105) 2.01 Φb := by
  have p := Real.pi_lt_d6
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ⟨by norm_num [Φb], by norm_num [Φb], by norm_num [Φb],
    by norm_num [Φb], by norm_num [Φb], by norm_num [Φb], by norm_num [Φb]; linarith, by norm_num [Φb], by norm_num [Φb]⟩,
    by simp [sum_range_succ, γb, Φb]; norm_num, le_rfl, le_rfl⟩ <;> interval_cases i <;> norm_num [eps6, bits6, τb, γb]
/-- Cut between e and 0.28 with δ = 2^-32, and 12 tries of Amp of length m. -/
structure Picked (e : ℝ) (m : ℕ) (P : EP) : Prop where
  (hyp : P.Hyp) (ν : P.ν = 8.1) (e1 : P.e1 = e) (e2 : P.e2 = 0.28) (δ : P.δ = 1 / 2 ^ 32) (m : P.m = m) (C : P.C = 12)
theorem picked {e : ℝ} (e0 : 0 < e) (e1 : e < 0.28) {m : ℕ} (m0 : 0 < m) :
    ∃ P, Picked e m P ∧ P.N ≤ 1 + √8.1 * Real.log (4 * P.N / P.δ) / (√0.28 - √e) :=
  let ⟨P, a, b, c, d, f, g, h, _, k⟩ := ep_lin (ν := 8.1) (δ := 1 / 2 ^ 32) e0 e1 (by norm_num) (by norm_num) (by norm_num) m0 12
  ⟨P, ⟨a, b, c, d, f, g, h⟩, k⟩
namespace Picked
variable {e : ℝ} {m : ℕ} {P : EP} (h : Picked e m P) {y : ℝ} (hi : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4)
include h hi
theorem amp {n : ℕ} (hy : (n : ℝ) ≤ y) : Amp Φb P n y :=
  ⟨h.hyp, h.ν, by norm_num [h.e2, Φb], by norm_num [h.C], by norm_num [h.δ], hy, h.m ▸ hi⟩
theorem weights (lo : 0.2499 ≤ (4 * m ^ 2 - 1) / (3 * y)) (y0 : 0 ≤ y) (y1 : y ≤ 2 ^ 38) {Γ n β Cd Ch Cf Xc Xb} (f0 : 0 ≤ Cf) (x0 : 0 ≤ Xc)
    (b0 : 0 ≤ Xb) : (Attack.num Γ β γb (1.01 / 2 ^ 105) 2.01 Φb n Cd Ch Cf Xc Xb P).ph y / (1 - P.δ) ^ 2 ≤
      816 * Cf + 5.83 * Xc + 18 * (y * Xb) + 1 / 2 ^ 18 := by
  simp only [Num.ph, Num.a, Attack.num, Φb, h.ν, h.e2, h.δ, h.m, h.C]
  generalize (4 * m ^ 2 - 1) / (3 * y) = b at lo hi
  have w : (1 - b * (1 - 1.1 * b)) ^ 12 ≤ 0.81883 ^ 12 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 12
  have z : 0.1717 ≤ (1 - 0.28 - (0.031 + 1 / 2)) * (1 - (1 - b * (1 - 1.1 * b)) ^ 12) * (1 - 1 / 2 ^ 32) ^ 2 :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left w 1) (by norm_num)) (by norm_num))
  have u : b * y ≤ y / 4 := by nlinarith
  have u0 : 0 ≤ b * y := mul_nonneg (by linarith) y0
  have v := mul_le_mul_of_nonneg_right u b0
  have v0 := mul_nonneg y0 b0
  rw [div_div]
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) z).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  push_cast
  nlinarith
end Picked
/-- At most 2^49 superposed queries, 2^64 classical queries and shown points together, and 2^63 steps and queries in all. -/
structure Budget (β : Bg) : Prop where
  quantum : β.d * β.g ≤ 2 ^ 49
  classical : β.qc + β.rb ≤ 2 ^ 64
  steps : β.Qn ≤ 2 ^ 63
  all : β.Q ≤ 2 ^ 63
theorem Budget.terms {β : Bg} (b : Budget β) {Γ n : ℕ} (h : 2 ^ 256 ≤ n) : β.Lam ^ 2 ≤ (2 ^ 50 + 2 ^ 32) ^ 2 ∧
    0 ≤ β.res Γ n ∧ β.res Γ n ≤ Γ / 2 ^ 63 ∧ ∀ ϵ, Γ ≤ 2 ^ 13 → ϵ ≤ 1 / 2 ^ 116 → kap β Γ n ϵ ≤ 1 / 2 ^ 15 := by
  have l0 : 0 ≤ β.Lam := by have := β.hg; unfold Bg.Lam; positivity
  have l : β.Lam ≤ 2 ^ 50 + 2 ^ 32 := by
    have := Real.sqrt_le_iff.2 ⟨by norm_num, b.classical.trans_eq (by norm_num : (2 : ℝ) ^ 64 = (2 ^ 32) ^ 2)⟩
    have := b.quantum
    unfold Bg.Lam; linarith
  have n0 : (2 : ℝ) ^ 256 ≤ n := by exact_mod_cast h
  have s : (β.Qn : ℝ) ≤ 2 ^ 63 := by exact_mod_cast b.steps
  have q : (β.Q : ℝ) ≤ 2 ^ 63 := by exact_mod_cast b.all
  have p := β.p0
  have r0 : 0 ≤ β.res Γ n := by unfold Bg.res; positivity
  have r : β.res Γ n ≤ Γ / 2 ^ 63 := le_trans (by unfold Bg.res; gcongr; exact min_le_left _ _ :
    _ ≤ 16 * Γ * (2 ^ 63 : ℝ) ^ 2 * (1 * 2 ^ 63) / 2 ^ 256) (le_of_eq (by ring))
  refine ⟨pow_le_pow_left₀ l0 l 2, r0, r, fun ϵ g e1 => ?_⟩
  have g' : (Γ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast g
  have a : √ϵ ≤ 1 / 2 ^ 58 := Real.sqrt_le_iff.2 ⟨by norm_num, e1.trans_eq (by norm_num)⟩
  have c : √(β.res Γ n) ≤ 1 / 2 ^ 25 := Real.sqrt_le_iff.2 ⟨by norm_num, r.trans (by linarith)⟩
  exact le_trans (by unfold kap; gcongr : _ ≤ ((2 ^ 50 + 2 ^ 32) * (1 / 2 ^ 58) + 1 / 2 ^ 25) ^ 2 +
    (2 * 2 ^ 63 + 32 / 9 * (2 ^ 63 : ℝ) ^ 3) / 2 ^ 256) (by norm_num)
variable {W X Y Pl Ty Tb Bl Fo Lk Oth Ex : Type} {m n k N Γ : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype Ty] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [Fintype Ex] [Nonempty Ex]
  [DecidableEq (Point N Y Fo Lk Oth)] {pl : X → Pl} {D : Free m} {S : System D Ty Tb Bl Fo Lk n k} {C : ZidChain pl Y Bl N} {z0 : Oth}
  {Γ' : ℕ} {β β' : Bg} {A : Attack W Oth Ex S C z0 Γ Γ' β β'} {ψ : AddChar GF ℂ}
theorem Attack.figure [NeZero N] (c : S.Circuits) (B : Compiled.Bud N A.f) (hψ : ψ ≠ 1) {ϵ : ℝ} (blk : A.block.Ok ϵ)
    (hb : S.T.bits = bits6) (hN : N ≤ 2 ^ 38) (b : Budget β) (b' : Budget β') (hΓ : Γ < 2 ^ 40) (hΓ' : Γ' ≤ 2 ^ 13)
    (hY : 2 ^ 256 ≤ Fintype.card Y) (hϵ : ϵ ≤ 1 / 2 ^ 116) {P P' : EP} (h : Picked 0.23 227023 P) (h' : Picked 0.24 1 P')
    {Cd Ch Cf Xc Cf' Xc' : ℝ} (s : Bool)
    (entry : AdvIn (fun _ : Unit => 1) (fun _ => (A.use ψ τb).inst) (fun i => γb (min i 5)) 6 N Cd Ch)
    (games : AdvRun (fun _ : Unit => 1) (fun _ => (A.use ψ τb).inst) Φb 10 (fun _ => (A.use ψ τb).inst.amp Φb P N) Cf Xc)
    (games' : AdvRun (fun _ : Unit => 1) (fun _ => (A.charge ψ τb γb Φb c s).inst) Φb 10
      (fun _ => (A.charge ψ τb γb Φb c s).inst.amp Φb P' (2 : ℕ)) Cf' Xc') :
    A.𝒯.Pr (fun w g => (A.Native w g ∧ A.Pf.acc w g) ∧ (A.named (S.mx (g (.inr z0))) w).Three) ≤
      0.142 + (A.run.colω (fun _ => 1) + A.run.col254 fun _ => 1) + 2 ^ 38 * (31 * Cd + 66 * Ch) + 816 * (Cf + Cf') + 5.83 * (Xc + Xc') := by
  have n1 : (N : ℝ) ≤ 2 ^ 38 := by exact_mod_cast hN
  have := Attack.second c B hψ (hb ▸ thresholds_b) blk (h.amp (y := 2 ^ 38) (by norm_num) n1) entry games s
    (h'.amp (y := 4) (by norm_num) (by norm_num)) (by norm_num [h.e1, h'.e1]) games'
  have x0 : 0 ≤ Xc := le_trans (sum_nonneg fun _ _ => mul_nonneg zero_le_one (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)) games.find
  have x0' : 0 ≤ Xc' := le_trans (sum_nonneg fun _ _ => mul_nonneg zero_le_one (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)) games'.find
  have p := h.weights (y := 2 ^ 38) (by norm_num) (by norm_num) (by norm_num) le_rfl (Γ := Γ) (n := N) (β := β) (Cd := Cd) (Ch := Ch)
    ((abs_nonneg _).trans games.fill) x0 le_rfl
  have p' := h'.weights (y := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Γ := Γ) (n := 2) (β := β) (Cd := 0) (Ch := 0)
    ((abs_nonneg _).trans games'.fill) x0' (Xb := 1 / 2 ^ 63) (by norm_num)
  obtain ⟨l, -, r, -⟩ := b.terms (Γ := 1 + Γ) hY
  have g : ((1 + Γ : ℕ) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (by omega : 1 + Γ ≤ 2 ^ 40)
  have κ := (b'.terms hY).2.2.2 ϵ hΓ' hϵ
  have d := mul_le_mul_of_nonneg_right n1 ((abs_nonneg _).trans entry.d)
  have e := mul_le_mul_of_nonneg_right n1 ((abs_nonneg _).trans entry.h)
  have d0 := (abs_nonneg _).trans entry.d
  have e0 := (abs_nonneg _).trans entry.h
  have m : (Attack.num Γ β γb (1.01 / 2 ^ 105) 2.01 Φb N Cd Ch Cf Xc 0 P).Psi (Fintype.card Y) ≤ 0.1417 + 2 ^ 38 * (31 * Cd + 66 * Ch) := by
    simp only [Num.Psi, Num.main, Attack.num, h.e1, sum_range_succ, sum_range_zero, γb]
    rw [div_le_iff₀ (by norm_num)]
    norm_num at l g r ⊢
    linarith
  linarith
end LedgerJoin.PinRoute
namespace LedgerJoin.SpendWitness
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par BindingLedger.RealWidths FlatLedger.PaymentProof LedgerJoin.PinRoute
variable [Grind] {Lk Y W : Type} [Fintype Lk] [Nonempty Lk] [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [LinearOrder (Fin 4 × Y × Option Bool)] [DecidableEq (Point 4 Y (Option Bool) Lk Unit)] (bit : W → Y → Bool) (y0 : Y)
  (𝒯 : Two W (Fin 4 × Y × Option Bool) Y (Point 4 Y (Option Bool) Lk Unit) (Cell Lk))
/-- The toy run meets the hypotheses of the figure after any program of at most 2^49 steps, with all gaps 0. -/
theorem figure (hb : Grind.bits = bits6) (hY : 2 ^ 256 ≤ Fintype.card Y) (hq : 𝒯.q ≤ 2 ^ 49) (h1 : ∀ t w, (𝒯.asks t w).card ≤ 1) :
    (attack bit y0 𝒯).𝒯.Pr (fun x g => Acc bit y0 𝒯 x g ∧ ((attack bit y0 𝒯).named ((S Lk).mx (g (.inr ()))) x).Three) ≤ 0.142 := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GF
  obtain ⟨R, h, -⟩ := picked (e := 0.23) (m := 227023) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R', h', -⟩ := picked (e := 0.24) (by norm_num) (by norm_num) one_pos
  have B : Compiled.Bud 4 (attack bit y0 𝒯).f := (pn Lk bit y0).bud _ _ _ h1
  have one := (pn Lk bit y0).one_val (S := (attack bit y0 𝒯).sys) fun _ _ => rfl
  have t : Thresholds (S Lk).T.bits τb γb (1.01 / 2 ^ 105) 2.01 Φb := (hb ▸ thresholds_b : Thresholds Grind.bits _ _ _ _ _)
  have o := Attack.use_ok B hψ t
  have q : (𝒯.q : ℝ) ≤ 2 ^ 49 := by exact_mod_cast hq
  have b : Budget (Script.β 5 𝒯.q) :=
    ⟨by simpa [Script.β], by simp only [Script.β]; norm_num, by simp only [Script.β]; omega, by simp only [Script.β]; omega⟩
  have := Attack.figure (circuits Lk) B hψ (blk bit y0 𝒯) hb (by norm_num) b b (by norm_num) (by norm_num) hY (by norm_num) h h' false
    ((pn Lk bit y0).entry_zero 𝒯 (hd := hd) (S := (attack bit y0 𝒯).sys) (fun _ => rfl) (fun _ _ => rfl) ((attack bit y0 𝒯).use ψ _).std _ rfl o.std.diag _)
    (advRun_zero _ (fun _ => o.inst) (by norm_num) (by norm_num) h.hyp h.ν (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _)
      fun _ _ tb _ h _ _ => nob bit y0 𝒯 tb (pj_support h).choose_spec.2)
    (advRun_zero _ (fun _ => Attack.charge_ok (circuits Lk) B hψ t false) (by norm_num) (by norm_num) h'.hyp h'.ν
      (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _) fun _ _ tb _ h _ _ =>
        have h := (pj_support h).choose_spec.2
        nob' bit y0 𝒯 tb ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)
  rw [Run.colω, Run.col254, Run.pr, Run.pr, Fintype.sum_unique, Fintype.sum_unique,
    pj_false fun b => by rw [vw]; exact (calm _ _).1, pj_false fun b => by rw [vw]; exact (calm _ _).2] at this
  exact this.trans (by norm_num)
end LedgerJoin.SpendWitness
