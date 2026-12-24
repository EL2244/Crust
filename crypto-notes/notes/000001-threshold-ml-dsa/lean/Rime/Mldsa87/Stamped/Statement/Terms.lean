import Rime.Mldsa87.Proof.BoxSpec
import Rime.Mldsa87.Proof.KeyGeneration.EndSpec
import Rime.Mldsa87.Proof.KeyGeneration.WitSpec
import Rime.Mldsa87.Proof.Stamped.Layer
/-! # The stamped form: the terms of the bound

The bound nests four stages: key generation (Keygen.Solvers.terms), the sessions (sessions), the box with the step to
the gadget and ideal rejection (Box.bound), and the ideal box (Ideal.bound). Each stage runs the program that the one
before makes of the adversary, and adds the calls of the layers above to its gains. Pairs of gains stay nested, counts of own calls go by messages and are loose, IND-CCA counts n² qRun
times in each run, for n parties, and masks become uniform at an order of their own. Solvers draw from exact laws,
with no term for samplers. -/
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
open Rime.Lemmas.OneRound.Mark (level places named signs cap)
open Rime.Mldsa87.Share (toBox mine profile past stops drawn)
/-- The rates at which a solver marks entries, fixed by s and A and rounded down to multiples of 1/(M + 1). -/
def rates (s A : ℝ) (M : ℕ) : Tokens.Rates :=
  ⟨M, places A, fun j => ⌊Lemmas.OneRound.Mark.named s A j * (M + 1 : ℕ)⌋₊, signs s A, cap s A (1 / (M + 1 : ℕ)) 0⟩
/-- The free choices of the bound: the Rényi order a of ideal rejection, the order b of the step to uniform masks, the
gadget with its opening sampler O, widths that split a column, and the numbers s, A and M that fix the rates of marks.
This M is the size of a grid, and A is a number, not the matrix. -/
structure Choice (ρ : Row) (Cn : Type) where (a : ℝ) (b : ℕ) (O : Opener ρ Cn) (w : Lemmas.OneRound.Tok.Widths ρ) (s A : ℝ) (M : ℕ)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn]
/-- The ranges of the free choices. -/
def Choice.Ok (x : Choice ρ Cn) : Prop := 2 ≤ x.a ∧ 2 ≤ x.b ∧ x.b ≤ 2 ^ 40 ∧ x.O.Ok ∧ 0 < x.s ∧ 0 < x.A ∧ x.A ≤ 1 / 2 ^ 43 ∧
  level x.A + 3 ≤ 24 * x.s ^ 2 ∧ 16 * x.s ^ 2 ≤ x.M + 1
/-- The party h is honest, the corrupt set lies in C', ld is the dealer of C', there are at most 2^256 runs and from 1 to
2^68 commitments under a key, and a returned identity signature verifies. -/
structure Fit (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) : Prop where
  (honest : W.h ∉ W.C) (sub : W.C ⊆ C'.1) (lead : dealer C' = some ld) (small : W.qRun ≤ 2 ^ 256) (tokens : 1 ≤ W.qC ∧ W.qC ≤ 2 ^ 68)
  (sound : ∀ x c m rnd s, W.identity.sign (W.identity.gen x).2 c m rnd = some s → W.identity.verify (W.identity.gen x).1 c m s)
variable (S : Solvers) (C' : PieceSet (setting ρ W)) (x : Choice ρ Cn)
/-- The bound after key generation: Share.terms with the box bounded by Box.bound, and with the proved moment of masks at
the order b. -/
def sessions (B : Share.Player ρ W) (v : Gains) (g : More) (N : ℕ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384
  let fresh := past (v.freshX 2 n W.qC (1 / 2 ^ 512)) (v.freshE 2 n W.qC (1 / 2 ^ 512))
  let y := Box.bound C' x.O x.w (rates x.s x.A x.M) x.a ((toBox C').run B) (v.under profile n) (g.under profile n) (N + 2)
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    past (v.hideX 1 n μ) (v.hideE 1 n μ) (v.factor 1 n (2 ^ 512) + fresh (stops ρ W v n +
      Real.exp (1792 * drawn ρ W * x.b / 2 ^ 116) *
        fresh (past (g.partX 2 n (2 ^ 440)) (g.partE 2 n (2 ^ 440)) y) ^ (1 - 1 / x.b : ℝ)))
variable (W) in
/-- The calls that key generation's layer makes for one oracle call, over a layer that makes k. -/
abbrev keyed (k : ℕ) : ℕ := max k (width (setting ρ W))
variable (ρ) in
/-- A bound on the calls of the oracles below that key generation's layer makes of its own for N messages. -/
def keyCalls (N : ℕ) : ℕ := (signerWork ρ + 1) * (N + 2)
/-- The bound on the game, for a program with the gains v and g and at most N messages. -/
def terms (ld : Fin ρ.n) (A : Attacker (signer ρ W)) (v : Gains) (g : More) (N : ℕ) : ℝ :=
  S.terms (signer ρ W) .released C' ld (signerWork ρ) A v N fun r => sessions C' x ((toDealt (signer ρ W) C' ld r).run A)
    (v.under (keyed W) (keyCalls ρ N)) (g.under (keyed W) (keyCalls ρ N)) (N + 2)
variable (W) in
/-- The constant of growth on marks at the step to the gadget, which 8 s² must cover. -/
def growth (g : More) (N : ℕ) : ℝ :=
  (Box.moreT (ρ := ρ) ((g.under (keyed W) (keyCalls ρ N)).under profile (mine ρ (N + 2))) (N + 4)).mark 1 (N + 8)
end Rime.Mldsa87.Bound
