import Runs.Run
import Lang.Eval
import Lang.EraseTree
import OnBinary.Stmt
/-! What it means that a binary carries out a program. Each call ends. -/
namespace MlDsa.Processor.Ends
open Lang

variable {ε : Type} (B : Binary ε) (code : ε → Proc) (F : ε → Place → Tr)
/-- With the hash functions as oracles. For all places, contents of registers and memory, inputs and oracles, if the program does not
fault: the machine stops without a fault, with the reveals and replies of the program, and the transducer F for the place
computes all that it shows from the leakage of the program. -/
def Implements : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace O (code e) ins →
    ∃ u, c.Runs O s u ∧ noLeak u = marks O (code e) ins ∧ u = ((F e P).feed (trace O (code e) ins)).1
/-- With its own code for the hash functions, the binary has the events of the run under SHAKE, with G in the place of each call. -/
def Real (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk
    (c true).Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins →
    ∃ u v, (c false).Runs O s u ∧ (c true).Runs keccakOracle s v ∧ u = replace G v
/-- Each call of the code that runs ends in the cleared state. -/
def Wipes : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u, c.Runs O s u ∧ u.getLast? = some (.leak c.clean)
variable (G : Dom → List Nat → List (List Nat))
def Carries : Prop :=
  Implements B code F ∧ Real B code G ∧ Wipes B code ∧ (∃ H : Shell ε, H.Ok B code) ∧ Extends code B
/-- What a call shows is computed from the place, the public inputs, the lengths of the secret ones, and the public parts of reveals and
replies, by the run of the program on zeros and F: under every oracle, and under SHAKE with G for the code of the hash functions. -/
def Simulated : Prop :=
  ∀ e P inp msg priv coins junk s O, let ins := [inp, msg, priv, coins]
    let c := B.call code e P ins junk
    let S O := ((F e P).feed ((eraseEntry (code e) inp msg priv.length coins.length).feedO O
      ((marks O (code e) ins).map outside)).1).1
    (c true).Ready s ins → (Ev.fault ∉ trace O (code e) ins → ∃ u, (c true).Runs O s u ∧ u.map outside = S O) ∧
      (Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u, (c false).Runs O s u ∧ u.map outside = replace G (S keccakOracle))
/-- The call ends. Its reveals and replies are those that f gives under SHAKE, and it leaves nothing behind. -/
def Computes (e : ε) (ins : List Bytes) (f : Orc Events) : Prop :=
  ∀ O L junk s, let c := B.call code e L ins junk false
    c.Ready s ins → ∃ u, c.Runs O s u ∧ Gives keccakOracle f (noLeak u) ∧ u.getLast? = some (.leak c.clean)
/-- The events before reveal or reply number k, counted from 0. -/
def before : Nat → Events → Events
  | _, [] => []
  | 0, e :: t => if e.isLeak then e :: before 0 t else []
  | k + 1, e :: t => e :: before (if e.isLeak then k + 1 else k) t
end MlDsa.Processor.Ends
