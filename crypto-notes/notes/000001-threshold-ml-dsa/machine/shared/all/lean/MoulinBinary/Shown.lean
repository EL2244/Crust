import MoulinBinary.Time
import Lang.EraseTree
/-! Timing of machine code in the form with a simulator, which keeps its meaning where the revealed values fix the secrets. -/
namespace Threshold.Processor
open Lang

/-- replace, on what is seen from outside. -/
def swap (G : Dom → List Nat → List (List Nat)) : Lang.Seen → Lang.Seen
  | .leak l :: .hash d _ _ :: t => (G d l).map .leak ++ swap G t
  | e :: t => e :: swap G t
  | [] => []
/-- All that a call reveals, with Keccak as code, is computed from the place, the public inputs, the lengths of the secret ones and the
public parts of reveals, commits and replies: by the erased run, the transducer F, and G for the calls of Keccak. -/
def ShownIn {ε : Type} (B : Binary ε) (code : ε → Proc) (bare : ε → Prop) (F : ε → Place → List Nat → Tr) : Prop :=
  ∃ G, ∀ e P pub sec inp msg priv coins junk s O,
    let ins := [pub, sec, inp, msg, priv, coins]
    let c := B.call code e P ins junk false
    c.Ready s ins → (bare e → pub = [] ∧ sec = []) → Ev.fault ∉ trace keccakOracle (code e) ins →
    (B.kept code e P ins junk false O s).map open_ = swap G ((F e P c.lens).feed
      ((eraseEntry (code e) pub inp msg sec.length priv.length coins.length).feedO keccakOracle
        ((marks keccakOracle (code e) ins).map open_)).1).1

end Threshold.Processor
