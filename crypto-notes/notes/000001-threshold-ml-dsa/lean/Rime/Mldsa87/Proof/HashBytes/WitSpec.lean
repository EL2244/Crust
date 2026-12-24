import Rime.Mldsa87.Proof.HashBytes.CtlSpec
import Rime.Mldsa87.Proof.HashBytes.Spec
import Rime.Mldsa87.Stamped.Statement.Small
import Rime.Mldsa87.Witness.Live.Spec
/-! # The stamped form on bytes: the number, witnesses and controls

Small is Sized of Rime.Mldsa87.Stamped.Statement.Small on both hashes, at half its caps on quantum and classical calls
and with 2^-63. Its premises and limits hold here, the assumed opening sampler among them. Hard adds one premise: a
second forger for each identity key gains at most 2^-102. The solvers make more calls of their own here. By the rule of
that header a classical sieve meets all premises. For a quantum sieve 2^-210 asks up to 14 bits more than its price
gives, 2^-80 on a piece up to 8, and the wider second summand leaves over 25 bits of room (estimated,
code/calc/terms/premise_prices.py). The witnesses stand in toy worlds at 2 of 3 and 2 of 2, on
tables that may collide. They show that the steps can pass and that premises are met, and no more. -/
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Live (Play sizes)
open Rime.Mldsa87.Bound (Choice Fit chosen Capped Inside Close HardKey rates)
open Rime.Mldsa87.Streamed (flows Bases kept digitsOf plantDigits words count fits offsetOf plantOffset)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn]

/-- Each honest signer of one set commits, binds one batch and signs one message, and all flag one attempt. -/
def Session (l : Play (Call.Reply (T := Streamed.signer ρ W))) : Prop :=
  ∃ S : SignerSet (setting ρ W), ∃ cms total sd ctr ctx M m, ∀ j ∈ S.1, Honest j → ∃ s k u salt o,
    (Live.recovered l)[s]? = some j ∧ (∃ r, ⟨.request s k (.commit u salt S), some r⟩ ∈ l) ∧
    ⟨.request s k (.bind u cms total), some (sd j)⟩ ∈ l ∧ ⟨.request s k (.sign u sd ctr ctx M), some o⟩ ∈ l ∧ (o m).isSome
/-- A run from key generation to Sign, with each hash value read from the two functions on bytes. -/
def Runs : Prop := Live.Each fun ρ W => ∃ w : Wire (setting ρ W), Wired w 10 "rime/stamped-87/" ∧ ∀ whole, ∃ l ok,
  Rime.Live.Plays (four w whole) (Wide.sent (code w) l ok) ∧ Rime.Live.Plays (zero w whole) (Wide.sent (code w) l ok) ∧
  Live.Keyed l ∧ Session l
/-- One adversary meets the hypotheses of Counted and Quantum and wins both games with a chance above 0. -/
def Met : Prop := ∀ z ∈ sizes, ∀ whole, ∃ e ∈ Num.table, e.row.t = z.1 ∧ e.row.n = z.2.1 ∧
  ∃ (W : World e.row.n) (w : Wire (setting e.row W)) (C' : PieceSet (setting e.row W)) (ld : Fin e.row.n) (n : ℕ)
    (x : Choice e.row (Fin (n + 1))) (A : Foe (code w)) (h N : ℕ), let o := hashes (code w);
    #W.C = z.2.2 ∧ 1 ≤ W.qG ∧ 1 ≤ W.qS ∧ Wired w 10 "rime/stamped-87/" ∧ Bound.Fit C' ld ∧ x.Ok ∧ A.Caps o 1 1 1 h ∧
    (∀ i, Law.Calls o (A.shadow i) (h + 1)) ∧ Sends o A.shadow N ∧
    growth W whole (.counted (h + 1)) N ≤ 8 * x.s ^ 2 ∧ growth W whole (.looks 1 1 h) N ≤ 8 * x.s ^ 2 ∧
    0 < (four w whole).chance A.shadow ∧ 0 < (zero w whole).chance A.shadow

def Shorts : Prop := (∀ e ∈ Num.table, ∃ (d : Digits e.row) (u : B _), (kept (plantDigits d u)).length < 256 * e.row.m ∧
    digitsOf (plantDigits d u) ≠ d) ∧
  ∃ y z, count fits 0 (words (plantOffset y z)) < 80 ∧ offsetOf (plantOffset y z) ≠ y
def NeedsShare : Prop := ∀ ρ : Row, ρ.bases = [5, 7] → ∃ (d : Digits ρ) (u : B _),
  256 * ρ.m ≤ (kept (plantDigits d u)).length ∧ digitsOf (plantDigits d u) ≠ d
def NeedsColumns : Prop := ∀ ρ : Row, ρ.bases = [3] →
  .ofReal (1 / 2 ^ 600) < (unif (B (280 * ρ.m))).toOuterMeasure {o | (kept o).length < 256 * ρ.m}
def Balds : Prop := Each fun _ _ _ _ _ w _ _ _ _ => Bald (code w)

variable (w : Wire (setting ρ W)) (whole : Bool)
/-- Each advantage that terms names, as in Bound.Hard, with a second forger for each identity key. -/
def Hard (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (x : Choice ρ Cn) (A : Both (code w)) (ε δ δa δs δr : ℝ) : Prop :=
  let T := Streamed.signer ρ W; let A₁ := (toWide (code w) whole).run A; let A₂ := (toMat T).run A₁
  HardKey T C' ld A₂ ε ∧ (∀ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf T).run ((toRec T).run A₂))) ≤ ε) ∧ ∀ r < W.qG,
    let B := (Share.toBox C').run ((flows ρ W).toValues.run ((planted T C' ld r).run A₁))
    let D := (Box.toIdeal C' x.O).run B; let E := (Box.toTokens C').run B
    mlweAt ρ.dist.exact ((Ideal.toKey W.qC x.O).run D) ≤ δ ∧ selfTarget ((Ideal.toSis W.qC x.O).run D) ≤ δ ∧
    mlwe x.w.one.Z x.w.two.Z ((Tokens.toMarks W.qC x.O x.w (rates x.s x.A x.M)).run E) ≤ δa ∧
    (∀ b, mlwe x.w.one.P x.w.two.P ((Tokens.toMates W.qC x.O x.w b).run E) ≤ δs) ∧
    mlwe ρ.vc1 ρ.vc2 ((Tokens.toNever W.qC x.O).run E) ≤ δr ∧ mlwe ρ.vc1 ρ.vc2 ((Tokens.toCols W.qC x.O).run E) ≤ δr
/-- The adversary keeps its counts, with 2 q and 2 h within the caps. -/
def Keeps (A : Foe (code w)) (q d h N : ℕ) : Prop :=
  Inside (2 * q) d (2 * h) N ∧ A.Caps (hashes (code w)) 1 q d h ∧ Sends (hashes (code w)) A.shadow N
/-- At each of the nine rows, with any cap on the length of messages, both wins of a quantum adversary are at most 2^-63,
within the caps and under the premises of the header. -/
def Small : Prop := ∀ e, Num.Listed e → ∀ (W : World e.row.n) (w : Wire (setting e.row W)) whole (C' : PieceSet (setting e.row W)) ld
  (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener e.row Cn) v (A : Foe (code w)) q d h N, Wired w 10 "rime/stamped-87/" →
  Bound.Fit C' ld → Capped W → Keeps w A q d h N → Close O → 1 / 2 ≤ Box.passRate (setting e.row W) →
  Hard w whole C' ld (chosen e.high O v) A.shadow (1 / 2 ^ 102) (1 / 2 ^ 80) (1 / 2 ^ 250) (1 / 2 ^ 210) (1 / 2 ^ 155) →
  (four w whole).chance A.shadow ≤ 1 / 2 ^ 63 ∧ (zero w whole).chance A.shadow ≤ 1 / 2 ^ 63
/-- The premises of Small hold at once at 2 of 3, for an adversary with no advantage. -/
def Idle : Prop := ∀ whole, ∃ e ∈ Num.table, e.row.t = 2 ∧ e.row.n = 3 ∧ ∃ (W : World e.row.n) (w : Wire (setting e.row W))
  (C' : PieceSet (setting e.row W)) (ld : Fin e.row.n) (n : ℕ) (O : Opener e.row (Fin (n + 1))) (v : Lemmas.OneRound.Tok.Widths e.row)
  (A : Foe (code w)), #W.C = 1 ∧ Wired w 10 "rime/stamped-87/" ∧ Bound.Fit C' ld ∧ Bound.Full W ∧
  Keeps w A (2 ^ 119) (2 ^ 30) (2 ^ 89) (2 ^ 93) ∧ Close O ∧ Box.passRate (setting e.row W) = 1 ∧
  Hard w whole C' ld (chosen e.high O v) A.shadow 0 0 0 0 0
/-- The witnesses and controls together. -/
def Witnessed : Prop := (Runs ∧ Met ∧ Idle) ∧ (Shorts ∧ NeedsShare ∧ NeedsColumns ∧ Balds ∧ Controls)
end Rime.Mldsa87.Joined
