import Sylvanite.Spec.Uc.QClaims
import Sylvanite.Spec.Uc.Price
/-!
The claim for clients that load any key when no honest key is made, with hash calls counted in two ways. The
reductions step through every string: their size is that of `T`, whatever count their distance takes.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Quantum

/-- Hash calls with a stream counted once, without key generation, upkeep and what honest parties hash
for the client's proof; `m` is the number of compromises. -/
def qmixLight (n : Count) (g m : ℕ) : ℕ :=
  n.hash + g + 2 ^ 12 * (n.eval + n.load + n.value + n.check + 2 * n.finish + m) + 2 ^ 10 * n.start + 2 ^ 12

/-- The count `h` with the hash calls of key generation and upkeep added; `withProvers` adds those of honest provers. -/
def withKeys (n : Count) (h : ℕ) : ℕ := h + 2 ^ 43 * (n.key + n.upkeep)
def withProvers (n : Count) (h : ℕ) : ℕ := withKeys n h + 2 ^ 39 * n.start
/-- The errors in the ideal and in the real world. -/
noncomputable def _root_.Sylvanite.Final.Numbers.qinnerLite (k : Numbers) (q h T : ℕ) : ℝ≥0∞ :=
  32 * q / 2 ^ k.b + q / 2 ^ 126 + h ^ 2 / 2 ^ num(level - 14) + T ^ 2 / 2 ^ num(digestBits - 6) + T ^ 3 / 2 ^ num(digestBits - 27)
noncomputable def _root_.Sylvanite.Final.Numbers.qouterLite (k : Numbers) (n : Count) (h T : ℕ) : ℝ≥0∞ :=
  10 * n.start / 2 ^ k.b + 70 * (withProvers n h : ℕ) ^ 2 / 2 ^ num(level) + n.start * (n.start + 2 ^ num(digestBits / 2 - 128)) / 2 ^ num(digestBits / 2 - 18) +
    n.start / 2 ^ 126 + n.start * (withProvers n h : ℕ) / 2 ^ num(digestBits / 2 - 28) + n.key * T / 2 ^ num(digestBits / 2 - 6) + T ^ 2 / 2 ^ num(digestBits - 25) +
    T ^ 3 / 2 ^ num(digestBits - 22)

variable {Leak α : Type} {M : Reg Bytes} {free : Bytes → Prop}
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Numbers)
  (X : ℕ → QSim (Bridge.RB Bytes Block) Digest M Leak)

/-- The calls are within `n`; `h` bounds the light count and `T` the count in which every string of a stream is a call. -/
def Weighed (E : Env (Qrom M) free Leak α) (n : Count) (h T : ℕ) : Prop :=
  Within E Call.srvCalls Call.cliCalls n ∧ ∃ g m, Calls E Call.wHash g ∧ Calls E Call.wCorrupt m ∧
    qmixLight n g m ≤ h ∧ qmixWork n g m + 2 ^ 43 ≤ T

/-- Simulation when no honest key is made. -/
def QForeignLit (v : Bool) : Prop :=
  ∀ (lim : ℕ∞) (R : ℕ) E n h T, Weighed E n h T → n.key = 0 → (v → lim = R) →
    NearBy (free := free) (α := α) S X v lim E 0
      (k.qinnerLite n.start (withKeys n h) T + if v then k.qtries R else 0)
      (qextract (withKeys n h)) (k.qouterLite n h T)

end Sylvanite.Final.Uc
