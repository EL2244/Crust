import GyreHelped.Engine.Proof.Luck.Host
/-! # What the bound on luck needs of the game's runs

The potential argument reads the game through `hostGG`: the host on the engine's state and the table, with a record of the coin
inputs that the adversary called before they were armed (as in `hostG`) and of those that an honest helper read before they were
armed. It needs four facts of the runs.

* `CoinsRead`: each coin in an honest helper's view is the table's value at that view's input.
* `ArmedStays`: a step keeps every armed input armed, with the same bad values.
* `Doomed`: an input that an honest helper read before it was armed is never armed afterwards. Such a read was at a view with a
  list that some honest helper's values refute, and that stays so.
* `LuckyArmed`: luck is a coin value in the table, at an armed input, among that input's bad values. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

section Runs
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- The coin input that an honest helper's process reads at the move: at a toss, if the process stands at a coin. -/
def tossed (ω : Table p L) (s : State p L) : Move p L → Option (CoinIn p)
  | .toss (.inl n) => match s.batches[n]? with
    | some x => match x.party, x.nonces with
      | .inl _, some ns => if x.halted then none else match x.signAt expandA ω x.view with
        | .coin t _ => some (.inl (⟨x.run, x.task, ns⟩, Input.hashed x.view), t)
        | _ => none
      | _, _ => none
    | none => none
  | .toss (.inr n) => match s.keys[n]? with
    | some x => match x.party with
      | .inl _ => if x.halted then none else match x.keyAt expandA sl ω x.view with
        | .coin t _ => some (.inr (x.run, Input.hashed x.view), t)
        | _ => none
      | .inr _ => none
    | none => none
  | _ => none

/-- The host with two records: the coin inputs that the adversary called, and those that an honest helper read, before they were
armed. -/
def hostGG (ω : Table p L) (mv : Move p L) (st : State p L × Tab p L × Set (CoinIn p) × Set (CoinIn p)) :
    PMF (mv.Reply × (State p L × Tab p L × Set (CoinIn p) × Set (CoinIn p))) :=
  (host H expandA sl ω mv (st.1, st.2.1)).map fun r => (r.1, r.2.1, r.2.2,
    (match mv with
      | .coin x => if ArmedIn expandA sl ω st.1 x then st.2.2.1 else insert x st.2.2.1
      | _ => st.2.2.1),
    match tossed expandA sl ω st.1 mv with
    | some x => if ArmedIn expandA sl ω st.1 x then st.2.2.2 else insert x st.2.2.2
    | none => st.2.2.2)

/-- One step of the host. -/
def Step (ω : Table p L) (st st' : State p L × Tab p L) : Prop :=
  ∃ (mv : Move p L) (r : mv.Reply), (r, st') ∈ (host H expandA sl ω mv st).support
/-- The states and tables that runs of the host reach. -/
abbrev Runs (ω : Table p L) : State p L × Tab p L → Prop :=
  Relation.ReflTransGen (Step H expandA sl ω) (State.empty, fun _ => none)
end Runs

/-! ## The facts -/

/-- **Coins read.** In a state that a run reaches, each coin of an honest helper's view, signing or key generation, is the table's
value at the view's input before it, with the tag of the coin node there. -/
def CoinsRead : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (st : State p L × Tab p L), p.Ok → Runs H expandA sl ω st →
  (∀ rid a x V r, a ∉ p.Ch → st.1.member rid a = some x → V ++ [.coin r] <+: x.view →
    ∃ t k, x.signAt expandA ω V = .coin t k ∧ st.2 (.coin (.inl (rid, Input.hashed V), t)) = some r) ∧
  ∀ run a x V c, a ∉ p.Ch → st.1.keyProc (.inl a) run = some x → V ++ [.coin c] <+: x.view →
    ∃ t k, x.keyAt expandA sl ω V = .coin t k ∧ st.2 (.coin (.inr (run, Input.hashed V), t)) = some c

/-- **Armed stays.** A step of a run keeps each armed input armed, with the same bad values. -/
def ArmedStays : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (st st' : State p L × Tab p L), p.Ok → Runs H expandA sl ω st → Step H expandA sl ω st st' →
  ∀ x, ArmedIn expandA sl ω st.1 x → ArmedIn expandA sl ω st'.1 x ∧ BadAt expandA sl ω st'.1 x = BadAt expandA sl ω st.1 x

/-- **Doomed.** An input that an honest helper reads at a toss before it is armed is armed in no later state of the run. -/
def Doomed : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (st : State p L × Tab p L) (mv : Move p L) (x : CoinIn p), p.Ok → Runs H expandA sl ω st →
  tossed expandA sl ω st.1 mv = some x → ¬ ArmedIn expandA sl ω st.1 x →
  ∀ st', Relation.ReflTransGen (Step H expandA sl ω) st st' → ¬ ArmedIn expandA sl ω st'.1 x

/-- **Luck is armed.** In a state that a run reaches, luck is a value of the table at an armed coin input, among its bad values. -/
def LuckyArmed : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L) (st : State p L × Tab p L), p.Ok → Runs H expandA sl ω st → Lucky expandA sl ω st.1 →
  ∃ x r, ArmedIn expandA sl ω st.1 x ∧ st.2 (.coin x) = some r ∧ r ∈ BadAt expandA sl ω st.1 x
end GyreHelped.Engine.Luck
