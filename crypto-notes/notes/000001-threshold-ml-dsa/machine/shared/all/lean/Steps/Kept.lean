import Steps.Run
import MoulinBinary.Shown
/-! The statements on a binary whose store stays in memory, on the relation. -/
namespace Threshold.Processor
open Lang

variable {ε : Type} (B : Binary ε) (code : ε → Proc) (bare : ε → Prop) (F : ε → Place → List Nat → Tr)
/-- The call ends, and u are its events with the store kept in memory. -/
def Binary.Ends (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) (O : Oracle) (s : State) (u : Events) : Prop :=
  ∃ l, (B.call code e P ins junk ideal).Runs O s l ∧ u = settle (ins.getD 0 [], ins.getD 1 []) l
/-- As InPlace. -/
def EndsInPlace : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins junk true
    c.Ready s ins → (bare e → ins.take 2 = [[], []]) →
    (Ev.fault ∉ trace O (code e) ins → ∃ u, B.Ends code e P ins junk true O s u ∧
      noLeak u = marks O (code e) ins ∧ u = ((F e P c.lens).feed (trace O (code e) ins)).1) ∧
    (Ev.fault ∉ trace keccakOracle (code e) ins → ∃ u v, B.Ends code e P ins junk false O s u ∧
      B.Ends code e P ins junk true keccakOracle s v ∧ u = replace G v ∧ u.getLast? = some (.leak c.swept))
/-- As Steady. -/
def EndsSteady : Prop :=
  ∀ e P (pub inp msg sec sec' priv priv' coins coins' : Bytes) junk junk' s s' O, (bare e → pub = [] ∧ sec = []) →
    sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length →
    let ins := [pub, sec, inp, msg, priv, coins]
    let ins' := [pub, sec', inp, msg, priv', coins']
    (B.call code e P ins junk false).Ready s ins → (B.call code e P ins' junk' false).Ready s' ins' →
    Ev.fault ∉ trace keccakOracle (code e) ins ∧ Ev.fault ∉ trace keccakOracle (code e) ins' →
    (marks keccakOracle (code e) ins).map open_ = (marks keccakOracle (code e) ins').map open_ →
    ∃ u u', B.Ends code e P ins junk false O s u ∧ B.Ends code e P ins' junk' false O s' u' ∧ u.map open_ = u'.map open_
/-- As ShownIn. -/
def EndsShown : Prop :=
  ∃ G, ∀ e P pub sec inp msg priv coins junk s O,
    let ins := [pub, sec, inp, msg, priv, coins]
    let c := B.call code e P ins junk false
    c.Ready s ins → (bare e → pub = [] ∧ sec = []) → Ev.fault ∉ trace keccakOracle (code e) ins →
    ∃ u, B.Ends code e P ins junk false O s u ∧ u.map open_ = swap G ((F e P c.lens).feed
      ((eraseEntry (code e) pub inp msg sec.length priv.length coins.length).feedO keccakOracle
        ((marks keccakOracle (code e) ins).map open_)).1).1

end Threshold.Processor
