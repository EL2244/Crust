import Faest.QProof.IcmInjCount
import Faest.QProof.IcmResampleA
/-! Programming one value under two keys: definitions. -/
namespace Faest.QI.Cube
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {κ m d b : Nat} {α : Type}

/-- All ciphers at once. -/
noncomputable def runF (H : Fn m) : CP (RO m) κ 128 m d α → CState κ 128 d → (α → CState κ 128 d → Rat) → Rat
  | .pure a, Φ, K => K a Φ
  | .unif _ k, Φ, K => avg fun i => runF H (k i) Φ K
  | .query (.ask q) k, Φ, K => runF H (k (H q)) Φ K
  | .query (.call c) k, Φ, K => lsum Enum.elems fun r => runF H (k r) (part c r Φ) K
  | .query (.super u) k, Φ, K => runF H (k ()) (fun E => sup u E.answer (Φ E)) K
  | .gate U _ k, Φ, K => runF H k (fun E => applyGate U (Φ E)) K
  | .measure f k, Φ, K => runF H (k true) (fun E => cut f true (Φ E)) K + runF H (k false) (fun E => cut f false (Φ E)) K
  | .qquery x put _ k, Φ, K => runF H k (fun E w => Φ E (put (H (x w)) w)) K

def prs (hb : b ≤ 4) (X : Block) (v : Vector Block b) : List (Block × Block) := ((counter b hb).win X).zip v.toList

/-- The influence of programming one key. -/
noncomputable def infl (hb : b ≤ 4) (Φ : CState κ 128 d) : Rat :=
  avg fun X : Block => avg fun v : Vector Block b => avg fun k : BitVec κ =>
    dist (fun E => Φ (program E k (prs hb X v))) Φ

/-- The second difference. -/
def dd (l : List (Block × Block)) (k k' : BitVec κ) (Φ : CState κ 128 d) (E : Cipher κ 128) : QState d := fun w =>
  Φ (program (program E k l) k' l) w - Φ (program E k l) w - Φ (program E k' l) w + Φ E w

noncomputable def DD (hb : b ≤ 4) (Φ : CState κ 128 d) : Rat :=
  avg fun X : Block => avg fun v : Vector Block b => avg fun k : BitVec κ => avg fun k' : BitVec κ =>
    ind (k ≠ k') * icm fun E => qnorm (dd (prs hb X v) k k' Φ E)

/-- The weight on lists that hold the value of a random key on a random window. -/
noncomputable def hon (hb : b ≤ 4) (L : Nat) (l : Pairs) (Φ : CState κ 128 d) : Rat :=
  icm fun E => avg fun X : Block => avg fun k : BitVec κ => ind (l.length ≤ L ∧ (X, gE hb E k X) ∈ l) * qnorm (Φ E)

end Faest.QI.Cube
