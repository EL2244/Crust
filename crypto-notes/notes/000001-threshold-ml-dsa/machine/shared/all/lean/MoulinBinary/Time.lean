import MoulinBinary.Keep
/-! Constant time, calling programs, and the statements on a binary put together. -/
namespace Threshold.Processor
open Lang

/-- All but the secret parts of stores and replies. -/
def open_ : Ev Store → Ev Bytes
  | .leak l => .leak l | .hash d l n => .hash d l n | .reveal l => .reveal l | .commit s => .commit s.1
  | .reply a _ => .reply a [] | .fault => .fault
variable {ε : Type} (B : Binary ε) (code : ε → Proc) (bare : ε → Prop)
/-- Two calls on the same public inputs, at the same place, that reveal, commit and reply the same reveal the same. -/
def Steady : Prop :=
  ∀ e P (pub inp msg sec sec' priv priv' coins coins' : Bytes) junk junk' s s' O, (bare e → pub = [] ∧ sec = []) →
    sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length →
    let ins := [pub, sec, inp, msg, priv, coins]
    let ins' := [pub, sec', inp, msg, priv', coins']
    (B.call code e P ins junk false).Ready s ins → (B.call code e P ins' junk' false).Ready s' ins' →
    Ev.fault ∉ trace keccakOracle (code e) ins ∧ Ev.fault ∉ trace keccakOracle (code e) ins' →
    (marks keccakOracle (code e) ins).map open_ = (marks keccakOracle (code e) ins').map open_ →
    (B.kept code e P ins junk false O s).map open_ = (B.kept code e P ins' junk' false O s').map open_
/-- Calling programs that keep their rules exist, and one that sets up the calls whose lengths meet p is part of such a calling program. -/
def Served : Prop :=
  ∀ (H : Caller ε) (p : ε → List Nat → Prop),
    (∀ e ins, p e (ins.map (·.length)) → (∀ b ∈ ins, ∀ x ∈ b, x < 256) → (H.call B code e ins).Ready (H.start e ins) ins) →
    ∃ H' : Caller ε, H'.Ok B code ∧ ∀ e ins, p e (ins.map (·.length)) → H'.call B code e ins = H.call B code e ins ∧ H'.start e ins = H.start e ins
def HoldsAll (F : ε → Place → List Nat → Tr) : Prop :=
  InPlace B code bare F ∧ Steady B code bare ∧ (∃ H : Caller ε, H.Ok B code) ∧ Served B code

end Threshold.Processor
