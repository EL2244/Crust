import Rime.Mldsa87.Masked.Statement.Bytes
import Rime.Mldsa87.Masked.Statement.Number
import Rime.Mldsa87.Masked.Witness.Live.Spec
import Rime.Mldsa87.Masked.Witness.Spec
import Rime.Mldsa87.Proof.HashBytes.CtlSpec
/-! # The masked form at ML-DSA-87 on both hashes: the number, with runs and witnesses

Small is Sized of Rime.Mldsa87.Masked.Statement.Number on SHAKE256 and SHAKE128 as random functions on bytes, at half
its caps on quantum and classical calls and with 2^-67 in place of 2^-68. The limits of Sized hold. The solvers make more
calls of their own here. By the rule of that header a classical sieve meets all premises. A quantum sieve puts
ML-KEM-1024 above 2^-102 at 13 rows, at up to 2^-93.6, and MLWE above 2^-75 at ten rows, at up to 2^-70.9 (estimated,
code/calc/terms/premise_prices.py). Runs, Met and Idle
stand under the prefix rime/masked-87/, and their proofs take toy primitives and rows with Gaussian pieces. They show
that the steps can pass and that the hypotheses can be met, and no more. -/
open Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
/-- The verdicts of the three wins and of the win on c̃. -/
def Ends {ρ : Row} {W : World ρ.n} (e : Whole.Last (Masked.signer ρ W)) : Prop :=
  (∃ c, e = (game _ c).last) ∨ e = (Recorded.game _ Released).last
/-- A run from the first start to Sign, with each value of a hash read from the two functions. -/
def Runs : Prop := ∀ z ∈ Rime.Live.sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W, Live.Fair W ρ.t z.2.2 ∧ Live.Sound W ∧
  ∃ w : Wire (Masked.setting ρ W), Wired w w.suite "rime/masked-87/" ∧ ∀ whole e, Ends e → ∃ l ok,
    Rime.Live.Plays (both (code w) whole e) (Wide.sent (code w) l ok) ∧ Live.Keyed l ∧ Live.SessionMasked l
/-- An adversary meets the hypotheses of Counted and Quantum and wins with a chance above 0, by luck on SHAKE256. -/
def Met : Prop := (∃ x : Choice, x.Ok) ∧ ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧
  ∃ (W : World ρ.n) (w : Wire (Masked.setting ρ W)) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n),
    #W.C = z.2.2 ∧ 1 ≤ W.qG ∧ 1 ≤ W.qS ∧ Wired w w.suite "rime/masked-87/" ∧ Bound.Fit C' ld ∧ ∀ whole e, Ends e →
    ∃ (A : Quantum.Attacker _ (Wide.Ask (Bare (code w))) _ _) (h N : ℕ), let o := hashes (code w);
      A.Caps o 1 1 1 h ∧ (∀ i, Law.Calls o (A.shadow i) (h + 1)) ∧ Sends o A.shadow N ∧ 0 < (both (code w) whole e).chance A.shadow
/-- A string that is a bare 64-byte prefix of H or HK, with nothing after it, is sorted as an input of FIPS 204's hash. -/
def Balds : Prop := Each fun _ _ w _ _ _ _ => Bald (code w)

section
variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (whole : Bool)
/-- Each advantage that the terms need is at most δ in a lattice problem of the key, with the end at SelfTargetMSIS, and
otherwise at most ε. -/
def Hard (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win) (A : Both (code w)) (ε δ : ℝ) : Prop :=
  let T := Masked.signer ρ W; let A₁ := (toWide (code w) whole).run A; let A₂ := (toMat T).run A₁
  (∀ i, euf W.identity ((toSigner W.identity i).run ((Shell.toEuf T).run A₂)) ≤ ε ∧
    euf W.identity ((toSigner W.identity i).run ((Shell.toEuf T).run ((toRec T).run A₂))) ≤ ε) ∧
  ∀ r < W.qG, let B := (upper C' ld T r).run A₂; let D := (planted T C' ld r).run A₁
    (∀ j i, cca W.kem ((toPair W.kem (ρ.n ^ 2) j i).run ((toKem T c C' ld).run B)) ≤ ε) ∧
    (∀ i, prf W.prf ((toKey W.prf i).run ((toPrf T c C' ld).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T C').run D) ≤ δ) ∧
    HardBox (Core.Many.frame ρ W 480) (c = .weak) ((Core.Many.toIdeal C').run ((Share.toSums C').run D)) δ
/-- The adversary has q quantum calls in d layers, h classical calls and at most N messages, with 2 q and 2 h within the
caps. -/
def Keeps (A : Quantum.Attacker (Fin ρ.n → Option W.identity.VK) (Wide.Ask (Bare (code w))) (Wide.Ask.Reply Whole.Ask.Reply)
    (Forgery (Masked.setting ρ W))) (q d h N : ℕ) : Prop :=
  Within (2 * q) d (2 * h) N ∧ A.Caps (hashes (code w)) 1 q d h ∧ Sends (hashes (code w)) A.shadow N
end
/-- Each win has a chance of at most 2^-67 at one run of the party h, if the lattice advantages are at most 2^-75, the
others at most 2^-102, and a piece is kept at a rate of 1/2 or more. -/
def Small : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (Masked.setting ρ W)) whole (C' : PieceSet (Masked.setting ρ W)) ld A q d h N,
  WiredMasked w → Bound.Fit C' ld → Capped W → Keeps w A q d h N → 1 / 2 ≤ Core.passRate (Masked.setting ρ W) →
  ∀ c, Hard w whole C' ld c A.shadow (1 / 2 ^ 102) (1 / 2 ^ 75) →
    (both (code w) whole (game _ c).last).chance A.shadow ≤ 1 / 2 ^ 67 ∧
    (c = .released → (both (code w) whole (Recorded.game _ Released).last).chance A.shadow ≤ 1 / 2 ^ 67)
/-- The premises of Small are met at once at 2 of 3, with all advantages 0. The proof takes an adversary that makes no
call and sends no message. -/
def Idle : Prop := ∀ whole, ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (w : Wire (Masked.setting ρ W))
  (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n), ∃ A, #W.C = 1 ∧ Wired w w.suite "rime/masked-87/" ∧ Bound.Fit C' ld ∧ Bound.Full W ∧
  Keeps w A (2 ^ 119) (2 ^ 30) (2 ^ 89) (2 ^ 93) ∧ Core.passRate (Masked.setting ρ W) = 1 ∧ ∀ c, Hard w whole C' ld c A.shadow 0 0
def Witnessed : Prop := (Runs ∧ Met ∧ Idle) ∧ Balds ∧ Controls
end Rime.Mldsa87.MaskedForm.Joined
