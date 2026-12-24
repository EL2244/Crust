import Refine.GlazeEngine.Statement.Honest
import Refine.GlazeEngine.Statement.Model
/-! # Whole runs of the code

The translated drivers run a pool on the lattice engine, from the request to the coins. What they return is what the honest network of the text
returns, so Ended and Deals speak of the code's coins. That they return is not claimed. Under any coordinator a member says what the text says, and a
run that ends is a run of the text, so Composed speaks of it. Each run here is lent one reference string in all its calls. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake keyOf coinsOf CoinWords)
open _root_.Moulin.Engine (Setup Scene)
variable [X : glaze_engine.Ext] {E : Type} (I : engine.Engine E) (c : crs.Crs)

def passed {α : Type} : core.result.Result α Abort → Option α | .Ok x => some x | .Err _ => none
/-- The coordinator takes the messages ys of these places. It is none if one is refused. -/
def takeAll (ys : List (alloc.vec.Vec U8)) : List Usize → session.Coordinator (pool.Pool E) → Result (Option (session.Coordinator (pool.Pool E)))
  | [], k => ok (some k)
  | j :: L, k => do
    let r ← session.Coordinator.take (code I) k j (ys.getD j.val (.new _)).deref
    match r.1 with
    | .Ok _ => takeAll ys L r.2
    | .Err _ => ok none
/-- What a member's call returns. -/
abbrev Turned (E : Type) := core.result.Result (session.Step glaze.session.Coins) Abort × session.Party (pool.Pool E)
def sent : session.Step glaze.session.Coins → alloc.vec.Vec U8 | .Send y => y | _ => .new _
def made : session.Step glaze.session.Coins → Option glaze.session.Coins | .Done x => some x | _ => none
/-- At most n rounds under the reference string c. It gives the name and the members' coins, or none at the first abort. -/
def rounds : ℕ → List (session.Party (pool.Pool E)) → List (alloc.vec.Vec U8) → session.Coordinator (pool.Pool E) →
    Result (Option (Std.Array U8 32#usize × List glaze.session.Coins))
  | 0, _, _, _ => ok none
  | n + 1, ps, ys, k => do
    let owing ← session.Coordinator.owing (code I) k
    let taken ← takeAll I ys owing.val k
    match taken with
    | none => ok none
    | some k => do
      let r ← session.Coordinator.close (code I) k c
      match r.1 with
      | .Err _ => ok none
      | .Ok t => do
        let next : List (Turned E) ← (ps.zip t.readers.val).mapM fun x : _ × Usize => do
          let y ← session.Replies.to t.replies x.2
          session.Party.round (code I) x.1 c y.deref
        match next.mapM (passed ·.1), t.done with
        | none, _ => ok none
        | some steps, some id => ok ((steps.mapM made).map (id, ·))
        | some steps, none => rounds n (next.map (·.2)) (steps.map sent) r.2
/-- A pool on the request q, for members with these keys and fresh bytes, in the order of the set. -/
def wholePool (q : pool.Request) (members : List (glaze.session.Key × Std.Array U8 64#usize)) (n : ℕ) :
    Result (Option (Std.Array U8 32#usize × List glaze.session.Coins)) := do
  let r ← pool.Pool.coordinator I q
  match r with
  | .Err _ => ok none
  | .Ok x => do
    let s ← members.mapM fun y => pool.Pool.party I c y.1 q x.2.deref y.2
    match s.mapM passed with
    | none => ok none
    | some l => rounds I c n (l.map (·.1)) (l.map (·.2)) x.1

abbrev lattice := engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
/-- The members are those of the set with one key for each pair, the string is expanded, and the scene D has the party at j at each place j. -/
structure Ready (q : pool.Request) (members : List (glaze.session.Key × Std.Array U8 64#usize)) {G : Setup} (D : Scene G)
    (at' : ℕ → Moulin.Engine.Party G) : Prop where
  far : q.far.val < Moulin.P
  ids : members.map (·.1.id.val) = (askOf q).set
  pairs : ∀ x ∈ members, ∀ y ∈ members, (keyOf x.1).pairs[y.1.id.val]! = (keyOf y.1).pairs[x.1.id.val]!
  string : Engine.Expanded calls c
  seats : ∀ j < members.length, Sits (askOf q).model D (at' j) ⟨(askOf q).indices, j, some ((askOf q).seed cshake)⟩
/-- **What the drivers return is what the text returns.** N is the network of these members on the lattice engine of the text. -/
def Returns : Prop := Wide → ∀ c q members n (G : Setup) (D : Scene G) at' id coins, Ready c q members D at' →
  wholePool lattice c q members n = ok (some (id, coins)) → let a := askOf q; let En j := Engine.lattice calls (at' j) D (shown a.model) (held a.model)
  ∃ (N : Network _ _) (x : _) (given : ℕ → Given), N.a = a ∧ N.A = En ∧ N.C = En 0 ∧
    (∀ y ∈ members, N.key y.1.id.val = keyOf y.1 ∧ N.seed y.1.id.val = bytes y.2.val) ∧ N.Starts cshake calls ∧
    N.relay cshake calls G Met.read n = .ok (bytes id.val, x) ∧ coins.length = members.length ∧
    (∀ j (h : j < coins.length), x j = .ok (.done (some (coinsOf coins[j]), given j)) ∧ ∀ y ∈ coins[j].shares.val, CoinWords y) ∧
    N.Ended G (bytes id.val) (fun j => coins[j]?.map coinsOf) given
/-- A member takes these replies in turn. It gives the last step, or the first abort. -/
def feed : session.Party (pool.Pool E) → List (Slice U8) → Result (core.result.Result (session.Step glaze.session.Coins) Abort)
  | _, [] => ok (.Err .OutOfTurn)
  | p, y :: ys => do
    let r ← session.Party.round (code I) p c y
    if ys = [] ∨ (passed r.1).isNone then ok r.1 else feed r.2 ys
/-- **A run of the code that ends is a run of the text**, on any replies ys, from a start that meets the premises of Composed. -/
def Traced : Prop := Wide → ∀ c (q : pool.Request) K (task : Slice U8) seed (G : Setup) (D : Scene G) j z ys coins, let a := askOf q
  let σ : Seat := ⟨a.indices, a.set.idxOf K.id.val, some (a.seed cshake)⟩
  let S := pooling cshake calls (Engine.lattice calls j D (shown a.model) (held a.model)) (run a.model G Met.read)
  q.far.val < Moulin.P → Engine.Expanded calls c → Sits a.model D j σ → pool.Pool.party lattice c K q task seed = ok (.Ok z) →
  feed lattice c z.1 ys = ok (.Ok (.Done coins)) → ∃ p tr last, ∃ (y : Slice U8), ∃ l x,
    Pooling.party cshake calls True (keyOf K) a (bytes task.val) (bytes seed.val) = .ok (p, bytes z.2.val) ∧
    (Fits a.model ∧ p.ch.party ∧ p.ch.seat = σ ∧ p.state.phase = .nonces ∧ p.state.ask = a ∧ p.state.own = some (K.id.val, (keyOf K).pairs)) ∧
    Through calls S p tr last ∧ ys.getLast? = some y ∧ (Party.round calls S (some last) (bytes y.val)).1 = .ok (.done x) ∧ Made coins x ∧
    List.Forall₂ (fun (y : Slice U8) t => land t.1.waiting.fields t.1.ch.parties t.1.ch.place (bytes y.val) = some t.2) ys (tr ++ [(last, l)])
/-- All that a member's calls return, in the code and in the text. -/
def steps : session.Party (pool.Pool E) → List (Slice U8) → Result (List (core.result.Result (session.Step glaze.session.Coins) Abort))
  | _, [] => ok []
  | p, y :: ys => do let r ← session.Party.round (code I) p c y; let t ← steps r.2 ys; ok (r.1 :: t)
def told {σ A B : Type} (S : Session σ A B) : Option (Party σ) → List (Slice U8) → List (Except Abort (Step A))
  | _, [] => []
  | st, y :: ys => (Party.round calls S st (bytes y.val)).1 :: told S (Party.round calls S st (bytes y.val)).2 ys
/-- **Each message, abort and end of a member is that of the text**, on any replies ys, after a start that passed and if all calls return. -/
def Says : Prop := Wide → ∀ c (q : pool.Request) K (task : Slice U8) seed (G : Setup) (D : Scene G) j z ys rs, let a := askOf q
  let σ : Seat := ⟨a.indices, a.set.idxOf K.id.val, some (a.seed cshake)⟩
  let S := pooling cshake calls (Engine.lattice calls j D (shown a.model) (held a.model)) (run a.model G Met.read)
  q.far.val < Moulin.P → Engine.Expanded calls c → Sits a.model D j σ → pool.Pool.party lattice c K q task seed = ok (.Ok z) →
  steps lattice c z.1 ys = ok rs → ∃ p, Pooling.party cshake calls True (keyOf K) a (bytes task.val) (bytes seed.val) = .ok (p, bytes z.2.val) ∧
    List.Forall₂ (Ends (StepIs Made)) rs (told S (some p) ys)
/-- The premises can be met, and then each member and the coordinator start. -/
def Begun : Prop := Wide → ∃ (c : _) (q : _) (members : _) (G : Setup) (D : Scene G) (at' : _), Ready c q members D at' ∧ members.length = 2 ∧
  ∃ x, pool.Pool.coordinator lattice q = ok (.Ok x) ∧ ∀ y ∈ members, ∃ z, pool.Pool.party lattice c y.1 q x.2.deref y.2 = ok (.Ok z)
omit X in
/-- For some calls, on an engine written in Lean that makes no test and meets Box at both seats, the text ends on true products, and the drivers
return. The request lies on no row. -/
def PlainEnds : Prop := ∃ _ : glaze_engine.Ext, Wide → ∃ (E ε : Type) (I : engine.Engine E) (G : Setup) (N : Network ε Unit) (c : _) (q : pool.Request) (pl : _)
    (members : _) (n : ℕ) (id : Bytes) (x : _) (coins : ℕ → Glaze.Coins) (given : ℕ → Given) (τ : _),
  q.placement = ok (.Ok pl) ∧ N.a = askOf q ∧ members.length = 2 ∧ (∀ y ∈ members, N.key y.1.id.val = keyOf y.1 ∧ N.seed y.1.id.val = bytes y.2.val) ∧
  (∀ j < 2, ∃ B : Box I pl.layout (N.A j) ⟨N.a.indices, j, some (N.a.seed cshake)⟩, B.Ready c ∧ Follows pl q.far B (run N.a.model G fun _ => ())) ∧
  N.Starts cshake calls ∧ N.relay cshake calls G (fun _ => ()) n = .ok (id, x) ∧ (∀ j < 2, x j = .ok (.done (some (coins j), given j))) ∧
  Exact N.a.model G 2 given τ ∧ ∃ y, wholePool I c q members n = ok (some y)
end Refine.GlazeEngine
