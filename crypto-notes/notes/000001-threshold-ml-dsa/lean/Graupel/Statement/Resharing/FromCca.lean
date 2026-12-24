import Graupel.Statement.Resharing.Kem
import Graupel.Statement.Resharing.LastMessage
/-! # Graupel across resharing: the claims down to IND-CCA security with one capsule

A machine makes capsules only when it takes up a request to reshare, one for each participant with which it makes a key,
and it opens a capsule only in answer to one that it made. So the cap of 2 ^ 32 requests bounds both counts, whatever
the number of messages.

The claims hold for each cap on capsules that the reduction keeps at each machine, and IND-CCA is paid once for each
capsule under the caps. The cap that holds for all adversaries is 2 ^ 32 at each honest member of each committee (most,
Counts). Its sum grows with the line, also over committees that are never used, although at most 2 ^ 40 capsules are
made. With 256 honest members the loss is 2 ^ 40, and failures add 2 ^ (-134.8) at δ = 2 ^ (-174.8). With 32 committees
of 128 these are 2 ^ 44 and 2 ^ (-130.8), which passes the floor of the bound, and with 2 ^ 24 committees they are
2 ^ 63 and 2 ^ (-111.8). No claim proves a smaller cap for an adversary that sends few requests to a committee. CcaRows,
in Costs, names the solvers.

The scheme kem is any structure of this type, and its three rates are premises with no proof for ML-KEM-1024. The figure
2 ^ (-174.8) of FIPS 203 is a heuristic mean. The rates δ' and γ speak of each key under fixed hash functions. No figure
is known to us for δ' but 1. The spread γ is at least 2 ^ (-256), since the coins have 32 bytes. Its terms sum to 2 ^ 81
γ at 256 members, so it must be under 2 ^ (-212) to stay below the floor, and the bound is void from γ = 2 ^ (-80) on.
Reshare/Witness/RatesSpec proves the figures on failure and the limit 2 ^ (-80). The others are computed. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment) (A : Adversary F)

/-- The reduction to ML-KEM with many capsules, which outer names. -/
def kemCaller := (toKem F C).run (caller F C moment A)
/-- The reduction asks for at most cap s capsules for the machine s. -/
def Keeps (cap : Seat L → ℕ) : Prop := ∀ x s, Law.Calls (KemCall.toward s) (kemCaller F C moment A x) (cap s)
/-- One capsule for each request at an honest party of a committee, and none at another machine. -/
def most (s : Seat L) : ℕ := if s ∉ C ∧ s.2.val < L.n s.1 then 2 ^ 32 else 0
/-- For each adversary: at most 2 ^ 40 capsules, 2 ^ 40 decapsulations, and most C s capsules for the machine s. -/
def Counts : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F),
  (∀ x, Law.Calls (· matches .enc _) (kemCaller F C moment A x) (2 ^ 40) ∧
    Law.Calls (· matches .dec ..) (kemCaller F C moment A x) (2 ^ 40)) ∧ Keeps F C moment A (most C)
/-- The rates of the scheme, which are premises: failure in the mean and at the worst key, and the spread of capsules. -/
structure Rates (kem : Kem) where
  (δ δ' γ : ℝ) (mean : kem.Fails δ) (worst : kem.FailsEach δ') (spread : kem.Spread γ)
/-- The terms of outer, with the sum over single capsules in the place of the term on ML-KEM. -/
def outerCca (ρ : Rates kem) (cap : Seat L → ℕ) : ℝ := collision F ((toCollision F C).run A ()) +
  rungs (kemCaller F C moment A) cap (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run (caller F C moment A) ())
/-- This sum bounds outer for all caps that the adversary keeps. -/
def KemTerm : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F) ρ cap,
  Keeps F C moment A cap → outer F C moment A ≤ outerCca F C moment A ρ cap
/-- Both classical claims, with a message counted at the opening or at the last message, for each cap that is kept. -/
def UnforgeableFromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (ρ : Rates kem) (cap : Seat L → ℕ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  (Keeps F C .opened A cap →
    forge F .opened C A ≤ bound (calls qH M) ε (outerCca F C .opened A ρ cap) (machinery F C A) (core F C A)) ∧
  (Keeps F C .answered A cap → forge F .answered C A ≤ bound (calls qH M) ε (outerCca F C .answered A ρ cap)
    (LastMessage.machinery F C A) (2 ^ (1.21 : ℝ) * LastMessage.core F C A))
/-- Both quantum claims. -/
def QuantumUnforgeableFromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (ρ : Rates kem) (cap : Seat L → ℕ)
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  (Keeps F C .opened A cap → forge F .opened C A ≤
    quantumBound (d * q + calls (q + h) M) ε (outerCca F C .opened A ρ cap) (machinery F C A) (core F C A)) ∧
  (Keeps F C .answered A cap → forge F .answered C A ≤ quantumBound (d * q + calls (q + h) M) ε
    (outerCca F C .answered A ρ cap) (LastMessage.machinery F C A) (2 ^ (1.21 : ℝ) * LastMessage.core F C A))
end Graupel.Reshare
