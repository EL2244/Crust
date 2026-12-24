import Sylvanite.Spec.Uc.Bound
import Sylvanite.Spec.Uc.Simulator
import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
/-!
The world of keys: the queries `KQ` with their answers and weights, the state `Keys` with the event `Keys.Bad`, and
the condition `EntropyCore` on simulated requests.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type}
variable [DecidableEq Q] [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)

variable {P}
/-! ### The world of keys -/

/-- The servers, the loading of keys, the simulator's search for the key of a reference, and a
look at the servers' keys. -/
inductive KQ
  | srv (q : Srv)
  | load (l : Load)
  | probe (ref : Bytes)
  | keys

abbrev KQ.Ans (P : Shape S C O F) : KQ → Type
  | .srv q => q.Ans Leak
  | .load _ => (List Leak × Option Bytes) × Option S.CK
  | .probe _ => Option ℕ × Option P.Key
  | .keys => List (Option (S.SK × Bytes))

def KQ.wKey : KQ → ℕ | .srv q => q.wKey | _ => 0
def KQ.wUpkeep : KQ → ℕ | .srv q => q.wUpkeep | _ => 0
def KQ.wEval : KQ → ℕ | .srv q => q.wEval | _ => 0
/-- The other calls of the servers. -/
def KQ.wOther : KQ → ℕ | .srv q => q.wValue + q.wCheck + q.wSession + q.wFinish | _ => 0
def KQ.wLoad : KQ → ℕ | .load _ => 1 | _ => 0
def KQ.wProbe : KQ → ℕ | .probe _ => 1 | _ => 0

structure Keys (P : Shape S C O F) where
  servers : S.Servers := {}
  clients : S.Clients := {}
  /-- The key found for a reference at each probe and load. -/
  seen : List (Bytes × Option P.Key) := []
  /-- The keys loaded, and the honest keys as a client loads them. -/
  cks : List S.CK := []
  /-- An honest key got a reference that was in use. -/
  stale : Prop := False

/-- A reference does not name one key throughout. -/
def Keys.Bad (s : Keys P) : Prop :=
  s.stale ∨ (∃ a ∈ s.seen, ∃ b ∈ s.seen, a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    ∃ a ∈ s.cks, ∃ b ∈ s.cks, S.cref a = S.cref b ∧ a ≠ b

variable [Fintype A] [Nonempty A]
noncomputable abbrev Rom (Q A : Type) [DecidableEq Q] [Fintype A] [Nonempty A] := rom Q fun _ => A

variable (S C) in
/-- The prefix of a simulated request is hard to predict. -/
def EntropyCore (ε ε' : ℝ≥0∞) : Prop :=
  ∀ (H : Q → A) ck t lens (ps : Finset Bytes),
    Pr ((C.start ck t lens).eval H) (fun o => ∃ r ∈ o.2, S.reqId r.1 ∈ ps) ≤ ps.card * ε + ε'

end Sylvanite.Final.Uc
