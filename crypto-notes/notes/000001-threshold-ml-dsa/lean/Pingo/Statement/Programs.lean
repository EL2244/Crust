import Pingo.Statement.Written
import Pingo.Statement.Drawn
import Pingo.Scores.Statement.Fixed

/-! # Pingo: forgery under the integer programs

The signers draw by the printed programs of `Scores/Statement/Fixed`. These have the two facts of `Statement/Drawn`, so the protocol is
a player of the game on attempts, and lemma F passes from there to exact draws. The forger is that of the same design with exact
draws, run on this player. The figures are those of `Statement/Sized` times `2^0.044`, so the loss is 0.632 bit, or 0.732 bit
at the wide caps. `proofs/pingo.md` prints 0.34 to 0.59 bit by row with the price of the samplers (0.02 to 0.04 bit) in it. `RowLoss` leaves this price out, so it
does not carry over.

**Model.** That of `Statement`, with the programs in place of the exact draws. A loop of tries is one draw, counts of tries are not shown,
and the constants are exact roundings. Only the draws of an attempt are programs. The draws of the key, the masks, the locks and
the bits stay exact, and their small prices in `proofs/pingo.md` are absent.

**Limits.** The claims count at approval. In `FixedRamp` and `FixedStock` the dealer takes `κ` from Shape and deals until the real key check
passes, without the narrower tests of the specification, and `FixedRamp` rests on MLWE with a rounded secret. `Programs/Statement` has the
claims at complete contents, for each stricter test, with continuous errors and with the calls of the forgers. The work of the loop is not
priced, as in `Statement/Written`, and no claim here bounds `R`. -/
noncomputable section
namespace Pingo
open Finset Real
open Common Common.Threshold Coin JointTest Looped
variable {Γ : Family}

/-- The family draws by the programs on the scale `D`, its strings give the vectors `vec`, and it is proper once it draws exactly. -/
structure Family.Programmed (Γ : Family) (D : ℤ) (vec : Γ.tw.W → Squares.Vectors) (C : Finset (Party Γ)) (h : Handed Γ)
    (deal : PMF (Dealt Γ × Pair)) : Prop where
  proper : Γ.exactly.Proper C h.exactly deal
  draws : Γ.draws = Scores.programs Γ.row D Γ.tw vec
  scale : 0 < D ∧ ∀ d ∈ deal.support, ∀ B : Team Γ, ∀ i ∈ B.1, ∀ j t,
    (d.1.2 i B.1).rest j t = Scores.scaledRest D (d.1.2 i B.1) j t / D
  vectors : Scores.Turns Γ.tw vec ∧ ∀ w, (vec w).Void → Γ.tw.void w

/-- **The programs have the two facts.** -/
def ProgramsDrawn : Prop := ∀ (Γ : Family) (D : ℤ) vec, Γ.row ∈ rows → Γ.draws = Scores.programs Γ.row D Γ.tw vec → Γ.tw.Fit →
  Scores.Turns Γ.tw vec → (∀ w, (vec w).Void → Γ.tw.void w) → Γ.Drawn

section Forgers
variable (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (A : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The reduction, as a player of the game with exact draws. -/
def exactPlayer : (test Γ.exactly C h.exactly some).Player (Bytes × Sig) :=
  Test.Player.across (T := test Γ C h some) (draw := (test Γ.exactly C h.exactly some).draw)
    (score := (test Γ.exactly C h.exactly some).score) (reduction C h some A)
/-- The key-only forger, and the one whose tilted draw is the written loop. -/
def fixedForger (N : Budget) (L : ℕ) := (test Γ.exactly C h.exactly some).forger ⟨N.a, N.r, L⟩ (exactPlayer C h some A)
def fixedLooped (N : Budget) (L k n : ℕ) := (looped (Γ := Γ.exactly) C h.exactly some k n).forger ⟨N.a, N.r, L⟩
  ((forms (Γ := Γ.exactly) C h.exactly some k n).player (exactPlayer C h some A))
end Forgers

/-- The bound on the game on attempts inside `Budget.bound`. -/
def Budget.inner (N : Budget) (ρ : Row) (R Z t α' : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  let n := Scores.figures ρ Z α' t
  1 / 2 ^ 219 + freshTerm n ⟨N.a, N.r, L⟩ N.calls N.acts + N.a * n.k ^ n.h * t +
    (Z * n.k ^ n.h) ^ N.a * n.M ^ (N.r / α') * (loopFactor n L ^ N.a * R *
      (x + (N.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / α')
/-- `Budget.bound` with the price of the programs. -/
def Budget.fixedBound (N : Budget) (ρ : Row) (R Z t α α' : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  N.small + exp (N.masks ρ α) * (1 / 2 ^ 219 + exp (N.a * ρ.active * 2 ^ (-81.6 : ℝ)) *
    N.inner ρ R Z t α' L x ^ (1 - 1 / 16384 : ℝ)) ^ (1 - 1 / α)

/-- **Forgery under the programs reduces to key-only forgery.** -/
def FixedToKeyOnly : Prop := ∀ (Γ : Family) (D : ℤ) vec (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Programmed D vec C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ.exactly C Z → Scores.Tails Γ.exactly C t →
  ∀ x, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedForger C h some A N L) ≤ x →
  forgery Γ C A ≤ N.fixedBound Γ.row R Z t α α' L x

/-- **In numbers**, for all strings that meet the lemma on rotations. -/
def FixedSized : Prop := ∀ (Γ : Family) (D : ℤ) vec (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget),
  Γ.Programmed D vec C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedForger C h some A N (2 ^ 18)) ≤ y →
  N.Figures Γ.row R (forgery Γ C A / 2 ^ (0.044 : ℝ)) y

/-- **The same for the protocol with its engine and the forger with the loop.** -/
def FixedWhole : Prop := ∀ (Γ : Family) (D : ℤ) vec (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget)
  (k n : ℕ), Γ.Programmed D vec C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Ample Γ.row k n →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (fixedLooped C h some (relay C A) N.relayed (2 ^ 18) k n) ≤ y →
  N.relayed.Figures Γ.row R ((κ.forgery C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) y

/-- The program Shape as a rule for `κ`, on the scale `D`. -/
def shapeRule (ρ : Row) (D : ℤ) : Shape := fun x => Squares.shaped ρ (fun j t => round (D * x j t)) D
/-- The design with the printed programs for rotations and draws. -/
@[reducible] def coded [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (D : ℤ) (X : Type)
    (deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))) : Family :=
  ⟨ρ, counting ρ.T h, Scores.printed, Scores.programs ρ D Scores.printed fun w => Scores.vectors w.2, X, deal, .spec ρ.active ρ.dev2⟩
/-- The same handed values. -/
def Handed.coded {Γ : Family} (h : Handed Γ.exactly) : Handed Γ := ⟨h.Open, h.seen, h.more, h.part, h.rests, h.shares⟩

/-- **On the ten rows on a ramp**, against MLWE with a rounded secret of widths 7.2 and 1.475 and ML-DSA-65's SelfTargetMSIS. -/
def FixedRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (R : ℝ) (N : Budget) (k n : ℕ), let K := rampOf ρ; let D : ℤ := 1024 * Ramp.scale ρ; let shape := shapeRule ρ D
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := coded ρ h D Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((κ.forgery C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) ((1 + 2⁻¹ ^ 200) *
    (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
      World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))

/-- **Under a key of stock pieces**, against the two problems of ML-DSA-65. -/
def FixedStock : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R : ℝ) (N : Budget) (k n : ℕ), let D : ℤ := ((Icc 1 ρ.active).lcm id : ℕ)
  K.shape = shapeRule ρ D → Ample ρ k n → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) →
  Disjoint (K.holders x) C → (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := coded ρ h D Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18) k n
  N.relayed.Figures ρ R ((κ.forgery C A - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ)) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Pingo
