import SetW.WalletProof
/-! Theorem E(a), searched variant, and its weights at one choice of the free parameters. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option exponentiation.threshold 300
set_option synthInstance.maxSize 1024
noncomputable section
namespace SetW
open QuantumRewinding QueryEngine FlatLedger.PaymentProof FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout LedgerJoin LedgerJoin.KeyRoute
/-- W's 60 bytes in a note commitment. -/
@[reducible] def bytes60 : CmWidth := ⟨480, by omega, by omega⟩
/-- The ledger of Section 6 with set W's wallet proof, for any width of cm. -/
structure System [CmWidth] (Z : Side) (S0 : KeyCall (par Z)) (Ty Bl Fo Lk : Type) (m : ℕ) where
  tg : ∀ y ν, S0.tg y ν = Z.H (stIn y ν)
  ht : Bl → ℕ
  fo : Bl → Fo
  form : Fo → (par Z).Form
  f0 : (par Z).Form
  ports : Str m → (par Z).Ports × Bv 512 × S0.Ce
  ty : (par Z).Form → Ty
  T : Types Ty (Label S0) (Str m) (Bv 512) Lk ((par Z).Wit × Bv 256)
def den (b : ℕ → ℕ) (i : ℕ) : ℝ := 1 / 2 ^ b i
namespace System
variable [CmWidth] {Z : Side} {S0 : KeyCall (par Z)} {Ty Bl Fo Lk : Type} {m : ℕ} [Fintype Ty] [Fintype Lk] (S : System Z S0 Ty Bl Fo Lk m)
  (Ex : Type) [Fintype Ex] [Nonempty Ex]
abbrev Cell := Vl GB 16 (S.T.Rest Ex)
/-- Digests of 59 bytes; the key as 16 symbols. -/
def ledger : Ledger Z S0 Ty Bl Fo Lk GB (S.T.Rest Ex) 16 m 6 63488 62 :=
  { S with d := 472, pack := fun ty y j => ∑ u, y (finProdFinEquiv (j, u)) • (S.T.R ty).e u, A := S.T.wallet Ex }
/-- Correct circuits: rows that meet the constraints of a well-formed statement hold a witness and its key. -/
def Circuits : Prop := ∀ u y, Formed u.x → (S.T.R (S.ty u.x.f)).par7.Rel (pub u) y → Pays u (S.T.read _ y)
theorem Circuits.correct {S : System Z S0 Ty Bl Fo Lk m} (c : S.Circuits) : (S.ledger Ex).Correct :=
  fun u _ f ⟨y, r, e⟩ => e ▸ c u y f r
end System
/-- Upper bounds on γ_i at x = 2^116, l = 1/2. -/
def gams : ℕ → ℝ
  | 0 => 1.25 | 1 => 1.04 | 2 => 1.23 | 3 => 1.16 | 4 => 2.14 | 5 => 3.16 | _ => 5.72
theorem gam_le : ∀ i ≤ 6, 1 ≤ gam (2 ^ 116) (1 / 2) (eps i) ∧ gam (2 ^ 116) (1 / 2) (eps i) ≤ gams i := fun i hi =>
  ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), by
    rw [gam, ← le_sub_iff_add_le']
    refine Real.sqrt_le_iff.2 ?_
    interval_cases i <;> norm_num [eps, gams]⟩
theorem err_le : ∀ i ≤ 6, den bits i * (√(eps i) + √((1 + 1 / 2) / 2 ^ 116)) ^ 2 ≤ 0.934 / 2 ^ 130 := fun i hi => by
  have a : √((1 + 1 / 2) / 2 ^ 116) ≤ 78.39 / 2 ^ 64 := Real.sqrt_le_iff.2 (by norm_num)
  have k : ∀ s : ℝ, 0 ≤ s → eps i ≤ s ^ 2 → den bits i * (s + 78.39 / 2 ^ 64) ^ 2 ≤ 0.934 / 2 ^ 130 →
      den bits i * (√(eps i) + √((1 + 1 / 2) / 2 ^ 116)) ^ 2 ≤ 0.934 / 2 ^ 130 := fun s s0 b c =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_iff.2 ⟨s0, b⟩) a) 2)
      (by rw [den]; positivity)) c
  rcases hi.lt_or_eq with h | rfl
  · exact k (168.95 / 2 ^ 64) (by norm_num) (by interval_cases i <;> norm_num [eps]) (by norm_num [den, bits, h])
  · exact k (0.73 / 2 ^ 55) (by norm_num) (by norm_num [eps]) (by norm_num [den, bits])
/-- The choice of Section S13: x = 2^116, l = 1/2, e = 0.7, 15 epochs of Fill, 4 tries of Amp, δ = 2^-80. -/
structure Chosen (m : ℕ) (P : UP) (Q : EU) : Prop where
  (ν : P.ν = 2 ^ 116 + 12) (e0 : P.e0 = 1 / 2 ^ 10) (J : P.J = 15) (e : Q.e = 0.7) (lam : Q.lam = 1 / 2) (δ : Q.δ = 1 / 2 ^ 80)
  (m : Q.m = m) (C : Q.C = 4) (ℓ : P.ℓ = 63488) (fill : P.Hyp) (cut : Q.Hyp P) (margin : 0.0523 ≤ Q.c0 P (62 : ℕ))
theorem chosen {m : ℕ} (m0 : 0 < m) : ∃ P Q, Chosen m P Q := by
  obtain ⟨n, a⟩ := exists_nat_ge (Real.pi * √(2 ^ 116 + 12) * (2.25 * 15 * 63488 / 0.2))
  have t : (3 / 4 : ℝ) ^ 100 ≤ 1 / 10 ^ 12 := by norm_num
  have h : UP.Hyp ⟨2 ^ 116 + 12, 1 / 2 ^ 10, 0.2 / (2.25 * 15 * 63488), 63488, (1.63 ^ 15)⁻¹, 15, n + 2, 2 ^ 64, 100⟩ :=
    ⟨⟨by norm_num, Nat.le_add_left _ _, by
      dsimp only; rw [div_le_iff₀ (by positivity)]; push_cast; norm_num at a ⊢; linarith, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨Q, hQ, q1, q2, q3, q4, q5, q6, q7, -⟩ := eu_choice h (e := 0.7) (e2 := 0.706) (lam := 1 / 2) (δ := 1 / 2 ^ 80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m0 4
  refine ⟨_, Q, rfl, rfl, rfl, q1, q3, q4, q5, q6, rfl, h, hQ, ?_⟩
  simp only [EU.c0, UP.acc, q2, q7]
  generalize (3 / 4 : ℝ) ^ 100 = s at t
  norm_num at t ⊢; linarith
namespace Chosen
variable {m : ℕ} {P : UP} {Q : EU} (h : Chosen m P Q) {y : ℝ} (hi : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4)
include h hi
theorem energy {e : ℝ} (e1 : 0.934 / 2 ^ 130 ≤ e) (e2 : e ≤ 1 / 2 ^ 130) : Energy eps (den bits) 6 63488 62 y (2 ^ 116) e 6 P Q := by
  refine ⟨by norm_num, fun i hi => by interval_cases i <;> norm_num [eps], fun i hi => h.lam ▸ (err_le i hi).trans e1, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, by norm_num [h.e0], h.fill, by norm_num [h.ℓ], h.cut, by rw [h.δ]; norm_num,
    lt_of_lt_of_le (by norm_num) h.margin, by rw [h.C]; norm_num, h.m ▸ hi⟩
  · have := (gam_le i hi).1
    have d : 1 / 2 ^ 20 ≤ den bits i := by unfold den bits; split_ifs <;> norm_num
    rw [h.lam, div_le_iff₀ (by positivity)]
    nlinarith
  · exact h.lam ▸ (gam_le i hi).2.trans (by interval_cases i <;> norm_num [gams])
  · have : √(2 ^ 116 * eps i * (1 + 1 / 2)) ≤ 8 := Real.sqrt_le_iff.2 (by interval_cases i <;> norm_num [eps])
    rw [h.lam, h.ν]; linarith
variable (lo : 0.2499 ≤ (4 * m ^ 2 - 1) / (3 * y)) (N : ℕ) {B Cd Ch Cf Xc : ℝ} (b0 : 0 ≤ B) (d0 : 0 ≤ Cd) (h0 : 0 ≤ Ch) (f0 : 0 ≤ Cf) (x0 : 0 ≤ Xc)
include lo b0 d0 h0 f0 x0
/-- The weights on the hash terms: the main term, and p_h of Theorem K1. -/
theorem weights : (Ledger.num 6 62 N 10 eps (2 ^ 116) P Q Cd Ch Cf Xc).main B ≤ 1.432 * B + N * (23 * Cd + 95 * Ch) ∧
    (Ledger.num 6 62 N 10 eps (2 ^ 116) P Q Cd Ch Cf Xc).pk y ≤ 22500 * Cf + 335 * Xc + 1 / 2 ^ 73 := by
  have s : ∑ i ∈ range 7, gam (2 ^ 116) (1 / 2) (eps (min i 6)) * (Cd + i * Ch) ≤ ∑ i ∈ range 7, gams (min i 6) * (Cd + i * Ch) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (gam_le _ (min_le_right _ _)).2 (by positivity)
  have s' : ∑ i ∈ range 7, gams (min i 6) * (Cd + i * Ch) ≤ 15.7 * Cd + 65.7 * Ch := by
    simp only [sum_range_succ, sum_range_zero]; norm_num [gams]; linarith
  have c0 := h.margin
  simp only [NumU.main, NumU.pk, NumU.a, Ledger.num, h.e, h.lam, h.δ, h.m, h.C, h.J]
  generalize (4 * m ^ 2 - 1) / (3 * y) = b at lo hi
  generalize EU.c0 Q _ _ = c at c0
  have w : (1 - b * (1 - 1.1 * b)) ^ 4 ≤ 0.81883 ^ 4 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 4
  have z : 0.02875 ≤ (1 - 1 / 2 ^ 80) * c * (1 - (1 - b * (1 - 1.1 * b)) ^ 4) := le_trans (by norm_num) (mul_le_mul
    (mul_le_mul_of_nonneg_left c0 (by norm_num)) (sub_le_sub_left w 1) (by norm_num) (by nlinarith))
  refine ⟨?_, (div_le_div_of_nonneg_left (by positivity) (by norm_num) z).trans (by push_cast; norm_num; linarith)⟩
  have := mul_le_mul_of_nonneg_left (s.trans s') (Nat.cast_nonneg (α := ℝ) N)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) d0
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h0
  norm_num at *
  linarith
end Chosen
variable [CmWidth] {Z : Side} {S0 : KeyCall (par Z)} {W X Y Pl Ty Bl Fo Lk Oth Ex : Type} {m N N' Γ : ℕ} [Fintype W] [Fintype X] [DecidableEq X]
  [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Ty] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [Fintype Ex]
  [Nonempty Ex] [DecidableEq (Point N 6 Y Fo Lk Oth)] {pl : X → Pl} [NeZero N] [NeZero N'] [Nonempty (Pair N)]
variable (W Oth Ex N') in
/-- A run against the system: the program 𝒯 with its flags f, the parser of its output, and a block proof Pf with the reader bd. -/
structure Attack (S : System Z S0 Ty Bl Fo Lk m) (C : ZidChain pl Y Bl N) (Γ : ℕ) (β β' : Bg) where
  𝒯 : Two W X Y (Point N 6 Y Fo Lk Oth) (S.Cell Ex)
  f : 𝒯.Fl β.d
  out : W → Output Z N 6 Bl Lk Y
  bd : Point N 6 Y Fo Lk Oth → B2 W X Y (Point N 6 Y Fo Lk Oth) (S.Cell Ex) → Body (Str m) (Fin 63488) 11
  Pf : Seal 𝒯 pl Γ β'
namespace Attack
variable {S : System Z S0 Ty Bl Fo Lk m} {C : ZidChain pl Y Bl N} {β β' : Bg} (A : Attack W Oth Ex S C Γ β β') (N')
/-- The chance that the validator accepts and Sup, Dbl or Dev holds. -/
def wins : ℝ := A.𝒯.Pr fun w g => ((S.ledger Ex).Native C N' (A.Pf.log w) (A.out w) g ∧ A.Pf.acc w g) ∧ (S.ledger Ex).Wins (A.out w)
/-- (RB) with error ϵ for the claim that all bodies pass Check and Tie, the budget of queries to the block proof, and a true log. -/
def Block (ϵ : ℝ) : Prop := ((S.ledger Ex).block C A.out A.bd N' A.Pf).Ok ϵ
/-- Col₂₅₄. -/
def short : ℝ := ‖pj (fun b => Col (fm Z) (par Z).bits ((S.ledger Ex).kv A.out A.bd b).V.short) A.𝒯.comp.φ‖ ^ 2
/-- Bounds on the finders of Lev. -/
def Finders (j m' : ℕ) (v : LevPar) : Prop :=
  (Ledger.run (fun _ : Unit => S.ledger Ex) C (fun _ => A.out) (fun _ => A.bd) N' fun _ => A.Pf).Finders (fun _ => 1) j m' v
/-- Bounds on the entry games, Fill and Find. -/
def Games (c : S.Circuits) {j m' : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) (x e : ℝ) (P : UP) (Q : EU)
    (Cd Ch Cf Xc : ℝ) : Prop :=
  KeyRoute.Games (fun _ : Unit => 1) (Ledger.num 6 62 N 10 eps x P Q Cd Ch Cf Xc)
    (Ledger.energy (fun _ => S.ledger Ex) C (fun _ => A.out) (fun _ => A.bd) (fun _ => A.f) eps (den S.T.grind) x e P Q)
    fun _ => ((S.ledger Ex).led C A.out A.bd (c.correct Ex)).seek hj hm
variable {A N'} {c : S.Circuits} {ϵ : ℝ} {j m' : ℕ} {hj : tq (Bv 256) j ^ 2 ≤ 1} {hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2} {v : LevPar}
  {P : UP} {Q : EU} {Cd Ch Cf Xc : ℝ} (B : Compiled.Bud N A.f) (blk : A.Block N' ϵ) (F : A.Finders N' j m' v)
include B blk F
theorem bound {x e cb : ℝ} (E : Energy eps (den S.T.grind) 6 63488 62 N x e cb P Q) (G : A.Games c hj hm x e P Q Cd Ch Cf Xc) :
    A.wins N' ≤ A.short + kap β' Γ (Fintype.card Y) ϵ + ((Ledger.num 6 62 N 10 eps x P Q Cd Ch Cf Xc).main
      (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y))) + (Ledger.num 6 62 N 10 eps x P Q Cd Ch Cf Xc).pk N + v.value N N') := by
  have := Ledger.flat_bound (fun _ => zero_le_one) (by simp) (fun _ => c.correct Ex) (fun _ => S.T.errors Ex) (fun _ => B) (fun _ => blk) hj hm F
    (fun _ i _ => S.T.density Ex i) E G
  simp only [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  exact this
omit B blk F in
theorem Games.nonneg {x e : ℝ} (G : A.Games c hj hm x e P Q Cd Ch Cf Xc) : 0 ≤ Cd ∧ 0 ≤ Ch ∧ 0 ≤ Cf ∧ 0 ≤ Xc :=
  ⟨(abs_nonneg _).trans G.entry.d, (abs_nonneg _).trans G.entry.h, (abs_nonneg _).trans G.fill, le_trans (sum_nonneg fun _ _ =>
    mul_nonneg zero_le_one (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)) G.find⟩
end Attack
/-- At most 2^63 superposed queries, 2^78 classical queries and shown points together, and 2^70 steps and queries in all. -/
structure Budget (β : Bg) : Prop where
  quantum : β.d * β.g ≤ 2 ^ 63
  classical : β.qc + β.rb ≤ 2 ^ 78
  steps : β.Qn ≤ 2 ^ 70
  all : β.Q ≤ 2 ^ 70
theorem Budget.terms {β : Bg} (b : Budget β) {Γ n : ℕ} (g : Γ ≤ 2 ^ 13) (h : 2 ^ 256 ≤ n) : 0 ≤ β.Lam ∧ β.Lam ≤ 2 ^ 64 + 2 ^ 39 ∧
    0 ≤ β.res Γ n ∧ β.res Γ n ≤ Γ / 2 ^ 42 ∧ ∀ ϵ, 0 ≤ ϵ → ϵ ≤ 1 / 2 ^ 134 → kap β Γ n ϵ ≤ 0.0157 := by
  have l0 : 0 ≤ β.Lam := by have := β.hg; unfold Bg.Lam; positivity
  have l : β.Lam ≤ 2 ^ 64 + 2 ^ 39 := by
    have := Real.sqrt_le_iff.2 ⟨by norm_num, b.classical.trans_eq (by norm_num : (2 : ℝ) ^ 78 = (2 ^ 39) ^ 2)⟩
    have := b.quantum
    unfold Bg.Lam; linarith
  have n0 : (2 : ℝ) ^ 256 ≤ n := by exact_mod_cast h
  have s : (β.Qn : ℝ) ≤ 2 ^ 70 := by exact_mod_cast b.steps
  have q : (β.Q : ℝ) ≤ 2 ^ 70 := by exact_mod_cast b.all
  have g' : (Γ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast g
  have p := β.p0
  have r0 : 0 ≤ β.res Γ n := by unfold Bg.res; positivity
  have r : β.res Γ n ≤ Γ / 2 ^ 42 := le_trans (by unfold Bg.res; gcongr; exact min_le_left _ _ :
    _ ≤ 16 * Γ * (2 ^ 70 : ℝ) ^ 2 * (1 * 2 ^ 70) / 2 ^ 256) (le_of_eq (by ring))
  refine ⟨l0, l, r0, r, fun ϵ e0 e1 => ?_⟩
  have a : √ϵ ≤ 1 / 2 ^ 67 := Real.sqrt_le_iff.2 ⟨by norm_num, e1.trans_eq (by norm_num)⟩
  have c : √(β.res Γ n) ≤ 1 / 2 ^ 14 := Real.sqrt_le_iff.2 ⟨by norm_num, r.trans (by linarith)⟩
  exact le_trans (by unfold kap; gcongr : _ ≤ ((2 ^ 64 + 2 ^ 39) * (1 / 2 ^ 67) + 1 / 2 ^ 14) ^ 2 +
    (2 * 2 ^ 70 + 32 / 9 * (2 ^ 70 : ℝ) ^ 3) / 2 ^ 256) (by norm_num)
end SetW
