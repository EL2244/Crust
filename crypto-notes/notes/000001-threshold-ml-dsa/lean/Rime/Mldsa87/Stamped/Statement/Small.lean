import Rime.Mldsa87.Proof.Figures.AnyLength
import Rime.Mldsa87.Stamped.Statement
/-! # The stamped form: the bound as a number

Sized bounds a quantum adversary's chance of the released and of the weak win by 2^-64 at each of the nine rows, on
typed points. The strong win has no number.

*The caps.* The party h, named before the game, runs key generation once, so a failed run of h is not repeated. There
are at most 2^24 runs, 2^92 offers, and 2^68 commitments and 2^64 sessions under a key. The adversary makes q ≤ 2^120
quantum calls in d layers with d q ≤ 2^150, at most 2^90 classical calls and at most 2^93 messages. The number holds
at each cap on the length of messages (Listed), and Idle stands at the table's cap of 65,536 bytes.

*The premises.* The advantages against the identity keys, ML-KEM-1024 and F are at most 2^-102. Those against MLWE at
the widths of a piece (1.01 to 1.10 and 0.66, against 1.41 for a stock key) and against SelfTargetMSIS are at most
2^-80. Three more instances of MLWE come from the columns. The proof writes a column as a sum of two vectors, at
widths w that the claim leaves free within Widths. At the widths of the table the instances are: the first summand,
given the hints on it that responses show (134 to 146 and 16 to 19), at most 2^-250; the second summand (40 to 50 and
5.1 to 5.8), at most 2^-210; and a whole column (226 to 250 and 28 to 32), at most 2^-155. These premises are small
since the terms carry factors of about 2^174, 2^130 and 2^74 at the caps (widths and factors computed). Searches for
a 32-byte secret or for a challenge stay under the premises (Rime.Mldsa87.Witness.PricedStatement). Take advantage as
calls over price (security/margins.md), count a solver's own calls, and price by core-SVP. For a classical sieve all
premises are then met. For a quantum sieve 2^-210 asks up to 7 bits more than its price of 329 to 336 bits gives, and
2^-80 on a piece up to 2 bits more. Four times the variances of the second summand, which Widths allows, leave over 32
bits of room on both summands (on typed oracles; estimated, code/calc/terms/premise_prices.py). The end of the chain costs 4 to 9 bits, from 2^-80 to
about 2^-76 at 2 of 2 and 2^-71 at 4 of 5 (estimated in floating point). No term is ML-DSA-87's own instance of MLWE.
That a piece passes the key check at a rate of at least 1/2 is a premise too.

*The opening sampler.* Close asks that it lie within 2^-382 of its laws. It does not fix the gadget: a table meets it
for each gadget, the zero gadget too, where no feasible sampler is known. No program here gives the sampler, so the number assumes one.

The number is loose. The caps and the premises need not describe one adversary. Idle meets all premises at once, with
toy primitives, a table for the sampler, and an adversary that makes no call. -/
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn]
/-- The choices behind the number: the order a for ideal rejection, 2^18 for masks, s = 2^76, A = 2^-240 and rates in
multiples of 1/(2^1280 + 1). -/
def chosen (a : ℕ) (O : Opener ρ Cn) (w : Tok.Widths ρ) : Choice ρ Cn := ⟨a, 2 ^ 18, O, w, 2 ^ 76, 1 / 2 ^ 240, 2 ^ 1280⟩
/-- One run of key generation of the party h, and the caps on runs, offers, commitments and sessions. -/
def Capped {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun ≤ 2 ^ 24 ∧ W.qOff ≤ 2 ^ 92 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
/-- The caps on q quantum calls in d layers, h classical calls and N messages. -/
def Inside (q d h N : ℕ) : Prop := d ≤ q ∧ q ≤ 2 ^ 120 ∧ d * q ≤ 2 ^ 150 ∧ h ≤ 2 ^ 90 ∧ N ≤ 2 ^ 93
/-- The adversary keeps these counts, and they lie within the caps. -/
def Keeps {G : Setting} {T : Signer G} (A : Foe T) (q d h N : ℕ) : Prop :=
  Inside q d h N ∧ A.Caps Call.isOra 1 q d h ∧ Sends Call.isOra A.shadow N
/-- What the number asks of the opening sampler: Ok, a chance share of at least 2^-13 for commitments of type U (uniform
columns), both distances at most 2^-382, and a mass of at most 2^-500 on the cells that it does not serve. -/
def Close (O : Opener ρ Cn) : Prop :=
  O.Ok ∧ 1 / 2 ^ 13 ≤ O.share ∧ O.far ≤ 1 / 2 ^ 382 ∧ O.farSum ≤ 1 / 2 ^ 382 ∧ O.lost ≤ 1 / 2 ^ 500
/-- The advantages against the identity keys, ML-KEM-1024 and F are at most ε. -/
def HardKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (ε : ℝ) : Prop :=
  (∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ ε) ∧ ∀ r < G.W.qG, let B := (upper C' ld T r).run A
    (∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T .released C' ld).run B)) ≤ ε) ∧
    ∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T .released C' ld).run B) ()) ≤ ε
/-- Each advantage that terms names: ε in key generation, δ for MLWE at the widths of a piece and for SelfTargetMSIS, δa
for the first summand of a column given the hints, δs for the second summand, and δr for a whole column. -/
def Hard (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (x : Choice ρ Cn) (A : Attacker (signer ρ W)) (ε δ δa δs δr : ℝ) : Prop :=
  HardKey _ C' ld A ε ∧ ∀ r < W.qG, let B := (Share.toBox C').run ((toDealt _ C' ld r).run A)
    let D := (Box.toIdeal C' x.O).run B; let E := (Box.toTokens C').run B
    mlweAt ρ.dist.exact ((Ideal.toKey W.qC x.O).run D) ≤ δ ∧ selfTarget ((Ideal.toSis W.qC x.O).run D) ≤ δ ∧
    mlwe x.w.one.Z x.w.two.Z ((Tokens.toMarks W.qC x.O x.w (rates x.s x.A x.M)).run E) ≤ δa ∧
    (∀ b, mlwe x.w.one.P x.w.two.P ((Tokens.toMates W.qC x.O x.w b).run E) ≤ δs) ∧
    mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever W.qC x.O).run E) ≤ δr ∧ mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols W.qC x.O).run E) ≤ δr
/-- **The number.** Both wins are at most 2^-64, within the caps and under the premises of the header. -/
def Sized : Prop := ∀ e, Num.Listed e → ∀ (W : World e.row.n) (C' : PieceSet (setting e.row W)) ld (Cn : Type) [Fintype Cn] [Nonempty Cn]
  (O : Opener e.row Cn) w (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N → Close O →
  1 / 2 ≤ Box.passRate (setting e.row W) →
  Hard C' ld (chosen e.high O w) A.shadow (1 / 2 ^ 102) (1 / 2 ^ 80) (1 / 2 ^ 250) (1 / 2 ^ 210) (1 / 2 ^ 155) →
  (four e.row W).chance A.shadow ≤ 1 / 2 ^ 64 ∧ (zero e.row W).chance A.shadow ≤ 1 / 2 ^ 64
/-- The caps of Capped, met with equality. -/
def Full {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun = 2 ^ 24 ∧ W.qOff = 2 ^ 92 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64
/-- At 2 of 3 with one corrupt party, the premises of Sized hold at once at the full caps, for an adversary with no
advantage in any problem. -/
def Idle : Prop := ∃ e ∈ Num.table, e.row.t = 2 ∧ e.row.n = 3 ∧ ∃ (W : World e.row.n) (C' : PieceSet (setting e.row W))
  (ld : Fin e.row.n) (n : ℕ) (O : Opener e.row (Fin (n + 1))) (w : Tok.Widths e.row) (A : Foe (signer e.row W)),
  #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Close O ∧
  Box.passRate (setting e.row W) = 1 ∧ Hard C' ld (chosen e.high O w) A.shadow 0 0 0 0 0
end Rime.Mldsa87.Bound
