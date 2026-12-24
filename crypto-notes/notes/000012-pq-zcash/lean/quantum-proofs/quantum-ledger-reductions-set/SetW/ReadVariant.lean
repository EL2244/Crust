import SetW.SafetyBound
import SetW.Symbol
import QuantumEngine.VanishingGapsFlat
/-! The read variant: set W's wallet proof meets (SY°) in round 6, and Theorem K2 applies. -/
open Finset hiding dens
open Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300
set_option synthInstance.maxSize 1024
noncomputable section
namespace SetW
open QuantumRewinding QueryEngine TapeTheorems FlatLedger.PaymentProof FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout LedgerJoin LedgerJoin.KeyRoute
namespace Family
variable {Ty Inst Ms Wit : Type} [Fintype Ty] (T : Family Ty Inst) (ty : Ty) (msg : Ms → (T.P ty).Msg) (col : Ms → (T.P ty).Col)
  (read : (T.P ty).Wit → Wit) (L : RatFunc GB →ₗ[GB] GB)
/-- The fractions, the multipliers, and from them the word, the symbol and the offset. -/
def sol (f : ℕ → Ms) (e1 : ((Fin 16 → GB) × T.Draws) × Ms) := (T.S ty).φ (col ∘ f) (T.draw ty e1.1, msg e1.2)
def frac (f : ℕ → Ms) (e1 : ((Fin 16 → GB) × T.Draws) × Ms) (i) := Sev.fr ((T.sol ty msg col f e1).N i) / Sev.fr (T.sol ty msg col f e1).D
def mul (c3 c4 c5 c6 : T.Draws) (i) := Sev.fr ((T.P ty).mult ![(c3 ty).2.2.r0, (c4 ty).2.2.r1, (c5 ty).2.2.r2] (c6 ty).2.2.θ (c6 ty).2.2.ξ i)
theorem symbol (hJ : (T.S ty).J = univ.map (T.key ty)) {x f e6 e5 e4 e3 e2 e1} (g : Good ((T.iop ty msg col read).B x f) [e6, e5, e4, e3, e2, e1])
    (p : (T.S ty).ε 6 < (Law.uniform _).P fun c => (T.iop ty msg col read).pos c ⊆ range (T.P ty).ℓ ∧
      (T.iop ty msg col read).V x [e6, e5, e4, e3, e2, e1] c f) :
    (T.iop ty msg col read).Dec x [e6, e5, e4, e3, e2, e1] (fun p => if p ∈ range (T.P ty).ℓ then some (f p) else none) =
      read (T.sol ty msg col f e1).wit ∧ (T.S ty).Rep (fun p => (col (f p)).1) ((T.S ty).all (col ∘ f) (T.draw ty e1.1, msg e1.2)) (T.sol ty msg col f e1) ∧
    L (Sev.fr (msg e6.2).z / T.mul ty e3.1.2 e4.1.2 e5.1.2 e6.1.2 none) = e6.1.1 ⬝ᵥ (fun j => L (T.frac ty msg col f e1 (some (T.key ty j)))) +
      L ((∑ i, T.mul ty e3.1.2 e4.1.2 e5.1.2 e6.1.2 i * T.frac ty msg col f e1 i) / T.mul ty e3.1.2 e4.1.2 e5.1.2 e6.1.2 none) := by
  obtain ⟨-, a, r, d⟩ := (T.S ty).good x (col ∘ f) _ _ _ _ _ _
    (FlatLedger.good_map (Prod.map (T.draw ty) msg) (T.draw ty) (fun _ => rfl) ((T.S ty).Bset x (col ∘ f)) [e6, e5, e4, e3, e2, e1] g) _ Subset.rfl
    (p.trans_eq (T.draw_law ty fun ρ => (T.P ty).pos ρ.2.2 ⊆ range (T.P ty).ℓ ∧
      (T.S ty).V x ([e6, e5, e4, e3, e2, e1].map (Prod.map (T.draw ty) msg)) ρ (col ∘ f)))
  refine ⟨congrArg read (Eq.trans (congrArg _ (funext fun p => ?_)) a), r, ((T.S ty).symbol _ L r.D0 _ _ _ d).trans (congrArg (· + _) ?_)⟩
  · beta_reduce; split_ifs <;> rfl
  · rw [hJ, sum_map]
    exact sum_congr rfl fun j _ => congrArg (· * _) ((T.key ty).injective.extend_apply _ _ _)
end Family
variable [CmWidth] {Z : Side} {S0 : KeyCall (par Z)} {W X Y Pl Ty Bl Fo Lk Oth Ex : Type} {m N N' Γ : ℕ} [Fintype W] [Fintype X] [DecidableEq X]
  [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Ty] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [Fintype Ex]
  [Nonempty Ex] [DecidableEq (Point N 6 Y Fo Lk Oth)] {pl : X → Pl} [NeZero N] [NeZero N'] [Nonempty (Pair N)]
/-- The layout of Section S14: bit 16 j + u of the key is one entry of the row in component u, phase 0, of polynomial j of the key. -/
structure Layout (S : System Z S0 Ty Bl Fo Lk m) where
  cell : Ty → Fin 16 → Fin 16 → Pt GK
  entry : Fin 1664
  place : ∀ ty j u, (S.T.R ty).par7.loc (.inl (.inl (cell ty j u))) = some (S.T.key ty j, u, 0)
  key : ∀ ty y j u, (S.T.read ty y).2 (finProdFinEquiv (j, u)) = y (cell ty j u) entry
namespace Layout
variable {S : System Z S0 Ty Bl Fo Lk m} (l : Layout S)
/-- The map L of Lemma S14.2. -/
def L (ty : Ty) : RatFunc GB →ₗ[GB] GB := (S.T.R ty).par7.ppRead (S.T.R ty).e (Equiv.refl _) (fun p => ((S.T.R ty).pb p).map (algebraMap F2 GB))
  (fun u p => (S.T.R ty).rd_ex.choose_spec.2.1 (u, p)) 0 l.entry
variable {C : ZidChain pl Y Bl N} {β β' : Bg} (A : Attack W Oth Ex S C Γ β β')
abbrev sys := (S.ledger Ex).sys C A.out A.bd
def late : Late (sys A).data where
  io _ := 5
  y u b := l.L ((sys A).ty u.2.2) (Sev.fr (S.T.msg ((sys A).ty u.2.2) ((sys A).data.msg u.1 b 6)).z / S.T.fam.mul ((sys A).ty u.2.2)
    ((sys A).data.coin u.1 b 2).2.1 ((sys A).data.coin u.1 b 3).2.1 ((sys A).data.coin u.1 b 4).2.1 ((sys A).data.coin u.1 b 5).2.1 none)
  Oms z f ms ρ j := l.L ((sys A).ty z) (S.T.fam.frac _ (S.T.msg _) (S.T.col _) ((S.T.wallet Ex).cols f) (((ρ 0).1, (ρ 0).2.1), ms 1)
    (some (S.T.key ((sys A).ty z) j)))
  y0 z f ms ρ x := l.L ((sys A).ty z) ((∑ i, S.T.fam.mul ((sys A).ty z) (ρ 2).2.1 (ρ 3).2.1 (ρ 4).2.1 x.1 i * S.T.fam.frac _ (S.T.msg _) (S.T.col _)
    ((S.T.wallet Ex).cols f) (((ρ 0).1, (ρ 0).2.1), ms 1) i) / S.T.fam.mul ((sys A).ty z) (ρ 2).2.1 (ρ 3).2.1 (ρ 4).2.1 x.1 none)
  valid u := univ.filter fun Ω => ¬ ((S.ledger Ex).lbl u.2.2 u.2.1).Sound (fm _) ∨
    ∃ y, (S.ledger Ex).pack ((sys A).ty u.2.2) y = Ω ∧ ValidKey ((S.ledger Ex).lbl u.2.2 u.2.1) y
/-- Lemma S14.2. -/
theorem sy : (l.late A).SY where
  lt _ := (by norm_num : 5 < 6 + 1)
  raw _ _ _ _ h := mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
  loc z f m m' ρ ρ' a b := by
    simp only [late, a 1 (by norm_num : 1 ≤ 5), b 0 (by norm_num : 0 < 5), b 2 (by norm_num : 2 < 5), b 3 (by norm_num : 3 < 5),
      b 4 (by norm_num : 4 < 5), and_self]
  sy u f b h g := by
    obtain ⟨a, p⟩ := (S.T.wallet Ex).premises g.1 fun i hi c => g.2 i (Nat.lt_succ_of_le hi) (mem_filter.2 ⟨mem_univ _, c⟩)
    obtain ⟨c, r, d⟩ := S.T.fam.symbol ((sys A).ty u.2.2) (S.T.msg _) (S.T.col _) (S.T.read _) (l.L _) rfl
      (x := (sys A).inst u.2.2 ((sys A).data.msg u.1 b 0)) (f := (S.T.wallet Ex).cols f) (by exact a) (by exact p)
    refine ⟨funext fun j => ?_, d⟩
    refine (congrArg (fun w => (S.ledger Ex).pack ((sys A).ty u.2.2) (Prod.snd w) j) c).trans (Eq.symm ?_)
    exact ((S.T.R _).par7.sym_rows _ _ _ _ _ _ r _ (l.cell _ j) (l.place _ j)).trans (sum_congr rfl fun v _ => congrArg (· • _) (l.key _ _ j v).symm)
theorem reads : Ledger.Reads (fun _ : Unit => S.ledger Ex) C (fun _ => A.out) (fun _ => A.bd) 5 () (l.late A) :=
  ⟨fun _ => rfl, l.sy A, fun _ _ => mem_filter.trans (and_iff_right (mem_univ _))⟩
end Layout
namespace Attack
variable {S : System Z S0 Ty Bl Fo Lk m} {C : ZidChain pl Y Bl N} {β β' : Bg} (A : Attack W Oth Ex S C Γ β β') (l : Layout S) (ψ : AddChar GB ℂ)
abbrev energyR (x e : ℝ) (P : UP) (Q : EU) :=
  Ledger.energyR (fun _ : Unit => S.ledger Ex) C (fun _ => A.out) (fun _ => A.bd) (fun _ => A.f) eps (den S.T.grind) x e P Q ψ 5 ()
abbrev engR (x e : ℝ) (P : UP) (Q : EU) := Late.eng (I := A.energyR ψ x e P Q) (l.late A) 7
/-- Bounds on the entry games, Fill and Find of the read variant. -/
structure GamesR (x e : ℝ) (P : UP) (Q : EU) (Cd Ch Cf Xc : ℝ) : Prop where
  entry : AdvIn (fun _ : Unit => 1) (fun _ => (A.energyR ψ x e P Q).inst) (fun i => gam x Q.lam (eps (min i 6))) 7 N Cd Ch
  fill : |(grid P.J 11 ((A.engR l ψ x e P Q).gameV P ((A.engR l ψ x e P Q).priorV P Q N))).diff 1| ≤ Cf
  find : ((A.engR l ψ x e P Q).findV P ((A.engR l ψ x e P Q).priorV P Q N)).pr (fun o =>
    (Layout.sys A).data.CoT o.1 o.2.1 o.2.2 ∨ (Layout.sys A).data.CoB o.1 o.2.1 o.2.2) 1 ≤ Xc
variable {A l ψ}
theorem bound_read (c : S.Circuits) {ϵ : ℝ} {j m' : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) {v : LevPar}
    {P : UP} {Q : EU} {Cd Ch Cf Xc y x e cb : ℝ} (B : Compiled.Bud N A.f) (blk : A.Block N' ϵ) (F : A.Finders N' j m' v) (hψ : ψ ≠ 1)
    (E : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) (R : Extra eps (den S.T.grind) 5 (2 ^ 16) N y x e P Q) (G : A.GamesR l ψ x e P Q Cd Ch Cf Xc) :
    A.wins N' ≤ A.short + kap β' Γ (Fintype.card Y) ϵ + ((Ledger.num 6 62 N 10 eps x P Q Cd Ch Cf Xc).main
      (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y))) + (Ledger.num 6 62 N 10 eps x P Q Cd Ch Cf Xc).ph y / (1 - Q.δ) + v.value N N') := by
  have := Ledger.read_bound (Cf := Cf) (Xc := Xc) (fun _ => zero_le_one) (by simp) (fun _ => c.correct Ex) (fun _ => S.T.errors Ex) (fun _ => B) (fun _ => blk) hj hm F
    (fun _ i _ => S.T.density Ex i) E (cdB ▸ R) (by norm_num) hψ (fun _ => l.reads A) G.entry
    (by rw [Fintype.sum_unique, one_mul]; exact G.fill) (by rw [Fintype.sum_unique, one_mul]; exact G.find)
  simp only [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at this
  exact this
theorem okR {P : UP} {Q : EU} {y x e cb : ℝ} (hψ : ψ ≠ 1) (E : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) (R : Extra eps (den S.T.grind) 5 (2 ^ 16) N y x e P Q) :
    Late.OkU (I := A.energyR ψ x e P Q) (l.late A) 7 N 62 11 (fun i => gam x Q.lam (eps (min i 6))) P :=
  Ledger.read_ok (T := fun _ : Unit => S.ledger Ex) (fun _ => S.T.errors Ex) (fun _ i _ => S.T.density Ex i) E (cdB ▸ R) (by norm_num) hψ
    (fun _ => l.reads A) ()
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form in
theorem GamesR.zero {P : UP} {Q : EU} {y x e cb : ℝ} (hψ : ψ ≠ 1) (E : Energy eps (den S.T.grind) 6 63488 62 y x e cb P Q) (R : Extra eps (den S.T.grind) 5 (2 ^ 16) N y x e P Q)
    (entry : AdvIn (fun _ : Unit => 1) (fun _ => (A.energyR ψ x e P Q).inst) (fun i => gam x Q.lam (eps (min i 6))) 7 N 0 0)
    (one : ∀ z b b', (Layout.sys A).data.val z b = (Layout.sys A).data.val z b')
    (no : ∀ u tb b b', (Layout.sys A).data.occ u b' → ¬ (Layout.sys A).data.CoB u tb b) : A.GamesR l ψ x e P Q 0 0 0 0 :=
  have z := late_zero (okR (l := l) hψ E R) E.cut (NeZero.pos N) (fun _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _)
    fun u tb b h => no u tb b _ (pj_support h).choose_spec.2
  ⟨entry, (abs_eq_zero.2 z.1).le, z.2.le⟩
end Attack
/-- Upper bounds on γ_i at x = 2^117, l = 1/2. -/
def gamsR : ℕ → ℝ
  | 0 => 1.35 | 1 => 1.06 | 2 => 1.33 | 3 => 1.23 | 4 => 2.6 | 5 => 4.05 | _ => 7.67
theorem gam_leR : ∀ i ≤ 6, 1 ≤ gam (2 ^ 117) (1 / 2) (eps i) ∧ gam (2 ^ 117) (1 / 2) (eps i) ≤ gamsR i := fun i hi =>
  ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), by
    rw [gam, ← le_sub_iff_add_le']
    refine Real.sqrt_le_iff.2 ?_
    interval_cases i <;> norm_num [eps, gamsR]⟩
theorem sq_leR {i} {s : ℝ} (s0 : 0 ≤ s) (b : eps i ≤ s ^ 2) : (√(eps i) + √((1 + 1 / 2) / 2 ^ 117)) ^ 2 ≤ (s + 55.43 / 2 ^ 64) ^ 2 :=
  pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_iff.2 ⟨s0, b⟩) (Real.sqrt_le_iff.2 (by norm_num))) 2
/-- The read variant's choice in Section S13: x = 2^117, l = 1/2, e = 0.75, 15 epochs of Fill, 2 tries of Amp, δ = 2^-52. -/
structure ChosenR (m : ℕ) (P : UP) (Q : EU) : Prop where
  (ν : P.ν = 2 ^ 117 + 15) (e0 : P.e0 = 1 / 2 ^ 10) (J : P.J = 15) (e : Q.e = 0.75) (lam : Q.lam = 1 / 2) (δ : Q.δ = 1 / 2 ^ 52)
  (m : Q.m = m) (C : Q.C = 2) (ℓ : P.ℓ = 63488) (fill : P.Hyp) (cut : Q.Hyp P) (margin : 0.0573 ≤ Q.c0 P (62 : ℕ))
theorem chosenR {m : ℕ} (m0 : 0 < m) : ∃ P Q, ChosenR m P Q := by
  obtain ⟨n, a⟩ := exists_nat_ge (Real.pi * √(2 ^ 117 + 15) * (2.25 * 15 * 63488 / 0.1))
  have t : (3 / 4 : ℝ) ^ 100 ≤ 1 / 10 ^ 12 := by norm_num
  have h : UP.Hyp ⟨2 ^ 117 + 15, 1 / 2 ^ 10, 0.1 / (2.25 * 15 * 63488), 63488, (1.63 ^ 15)⁻¹, 15, n + 2, 2 ^ 64, 100⟩ :=
    ⟨⟨by norm_num, Nat.le_add_left _ _, by
      dsimp only; rw [div_le_iff₀ (by positivity)]; push_cast; norm_num at a ⊢; linarith, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨Q, hQ, q1, q2, q3, q4, q5, q6, q7, -⟩ := eu_choice h (e := 0.75) (e2 := 0.801) (lam := 1 / 2) (δ := 1 / 2 ^ 52)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m0 2
  refine ⟨_, Q, rfl, rfl, rfl, q1, q3, q4, q5, q6, rfl, h, hQ, ?_⟩
  simp only [EU.c0, UP.acc, q2, q7]
  generalize (3 / 4 : ℝ) ^ 100 = s at t
  norm_num at t ⊢; linarith
namespace ChosenR
variable {m : ℕ} {P : UP} {Q : EU} (h : ChosenR m P Q) {y : ℝ} (hi : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4)
include h
theorem extra {N : ℕ} (hy : N * 2.5 ≤ y) : Extra eps (den bits) 5 (2 ^ 16) N y (2 ^ 117) (0.8 / 2 ^ 130) P Q := by
  have c : √(2 ^ 117 * eps 5 * (1 + 1 / 2)) ≤ 5 := Real.sqrt_le_iff.2 (by norm_num [eps])
  refine ⟨h.lam ▸ le_trans (mul_le_mul_of_nonneg_left (add_le_add (sq_leR (s := 168.91 / 2 ^ 64) (by norm_num) (by norm_num [eps])) le_rfl)
    (by rw [den]; positivity)) (by norm_num [den, bits]), by rw [h.lam, h.ν]; linarith, by norm_num [h.e0], by rw [h.e, h.lam]; linarith⟩
include hi
theorem energy : Energy eps (den bits) 6 63488 62 y (2 ^ 117) (0.8 / 2 ^ 130) 8 P Q := by
  refine ⟨by norm_num, fun i hi => by interval_cases i <;> norm_num [eps], fun i hi => h.lam ▸ ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, by norm_num [h.e0], h.fill, by norm_num [h.ℓ], h.cut, by rw [h.δ]; norm_num,
    lt_of_lt_of_le (by norm_num) h.margin, by rw [h.C]; norm_num, h.m ▸ hi⟩
  · have d : 0 ≤ den bits i := by rw [den]; positivity
    rcases hi.lt_or_eq with c | rfl
    · exact (mul_le_mul_of_nonneg_left (sq_leR (s := 168.91 / 2 ^ 64) (by norm_num) (by interval_cases i <;> norm_num [eps])) d).trans
        (by norm_num [den, bits, c])
    · exact (mul_le_mul_of_nonneg_left (sq_leR (s := 0.73 / 2 ^ 55) (by norm_num) (by norm_num [eps])) d).trans (by norm_num [den, bits])
  · have := (gam_leR i hi).1
    have d : 1 / 2 ^ 20 ≤ den bits i := by unfold den bits; split_ifs <;> norm_num
    rw [h.lam, div_le_iff₀ (by positivity)]
    nlinarith
  · exact h.lam ▸ (gam_leR i hi).2.trans (by interval_cases i <;> norm_num [gamsR])
  · have : √(2 ^ 117 * eps i * (1 + 1 / 2)) ≤ 10 := Real.sqrt_le_iff.2 (by interval_cases i <;> norm_num [eps])
    rw [h.lam, h.ν]; linarith
/-- With no grinding. -/
theorem plain {N : ℕ} (hy : N * 2.5 ≤ y) : Energy eps (den 0) 6 63488 62 y (2 ^ 117) (0.8 / 2 ^ 110) 8 P Q ∧
    Extra eps (den 0) 5 (2 ^ 16) N y (2 ^ 117) (0.8 / 2 ^ 110) P Q := by
  have k : ∀ {i s}, den bits i * s ≤ 0.8 / 2 ^ 130 → 0 ≤ s → den 0 i * s ≤ 0.8 / 2 ^ 110 := fun {i s} a b => by
    have d : 1 / 2 ^ 20 ≤ den bits i := by unfold den bits; split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_right d b
    simp only [den, Pi.zero_apply, pow_zero] at *
    linarith
  have E := h.energy hi
  have R := h.extra hy
  refine ⟨{ E with err := fun i hi => k (E.err i hi) (sq_nonneg _), low := fun i hi => ?_ }, { R with err := k R.err (by positivity) }⟩
  have := (gam_leR i hi).1
  rw [h.lam, div_le_iff₀ (by rw [den]; positivity), den]
  norm_num; linarith
/-- The weights on the hash terms: the main term, and p_h of Theorem K2. -/
theorem weights (lo : 0.2499 ≤ (4 * m ^ 2 - 1) / (3 * y)) (y0 : 0 ≤ y) (N : ℕ) {B Cd Ch Cf Xc : ℝ} (b0 : 0 ≤ B) (d0 : 0 ≤ Cd) (h0 : 0 ≤ Ch)
    (f0 : 0 ≤ Cf) (x0 : 0 ≤ Xc) : (Ledger.num 6 62 N 10 eps (2 ^ 117) P Q Cd Ch Cf Xc).main B ≤ 1.336 * B + N * (26 * Cd + 113 * Ch) ∧
    (Ledger.num 6 62 N 10 eps (2 ^ 117) P Q Cd Ch Cf Xc).ph y / (1 - Q.δ) ≤ 14300 * Cf + 53 * Xc + y / 2 ^ 47 := by
  have s : ∑ i ∈ range 7, gam (2 ^ 117) (1 / 2) (eps (min i 6)) * (Cd + i * Ch) ≤ ∑ i ∈ range 7, gamsR (min i 6) * (Cd + i * Ch) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (gam_leR _ (min_le_right _ _)).2 (by positivity)
  have s' : ∑ i ∈ range 7, gamsR (min i 6) * (Cd + i * Ch) ≤ 19.3 * Cd + 84.1 * Ch := by
    simp only [sum_range_succ, sum_range_zero]; norm_num [gamsR]; linarith
  have c0 := h.margin
  simp only [NumU.main, NumU.ph, NumU.hash, NumU.a, Ledger.num, h.e, h.lam, h.δ, h.m, h.C, h.J]
  generalize (4 * m ^ 2 - 1) / (3 * y) = b at lo hi
  generalize EU.c0 Q _ _ = c at c0
  have w : (1 - b * (1 - 1.1 * b)) ^ 2 ≤ 0.81883 ^ 2 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  have z : 0.01888 ≤ (1 - 1 / 2 ^ 52) * c * (1 - (1 - b * (1 - 1.1 * b)) ^ 2) := le_trans (by norm_num) (mul_le_mul
    (mul_le_mul_of_nonneg_left c0 (by norm_num)) (sub_le_sub_left w 1) (by norm_num) (by nlinarith))
  constructor
  · have := mul_le_mul_of_nonneg_left (s.trans s') (Nat.cast_nonneg (α := ℝ) N)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) d0
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h0
    norm_num at *
    linarith
  · have : b * y ≤ y / 4 := by nlinarith
    have : 0 ≤ b * y := mul_nonneg (by linarith) y0
    rw [div_div]
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) (z.trans_eq (by ring))).trans ?_
    push_cast; norm_num; linarith
end ChosenR
end SetW
