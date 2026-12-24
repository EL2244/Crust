import Refine.GlazeEngine.Statement.Pool
/-! # The calls of the crate glaze-engine compute the pool

The claims hold on any incoming bytes, for any engine of the code that meets Box and any program that its stages follow. Statement/Met gives
both for the lattice engine and the model's program. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake setting keyOf coinsOf CoinWords)

def askOf (q : pool.Request) : Ask :=
  ⟨nats q.set.val, q.attempts.val, q.chain.val, q.far.val, bytes q.group.val, q.signers.val, q.parties.val, q.row.val, q.«name».map (bytes ·.val)⟩
/-- The code's coins are those of the text, in words below P, as take_coins asks. -/
def Made (c : glaze.session.Coins) (x : Option Glaze.Coins × Given) : Prop := x.1 = some (coinsOf c) ∧ ∀ y ∈ c.shares.val, CoinWords y

variable [X : glaze_engine.Ext]
abbrev code {E : Type} (I : engine.Engine E) := pool.Pool.Insts.Moulin_mpcSessionSessionCrsCoinsArrayU832 I
/-- **Requests.** new reads the group, placement refuses just the requests that the text refuses, and each start then refuses too. -/
def Requests : Prop := Wide →
  (∀ g (set : Slice Usize) (blocks : Usize), (setting g).Ok g → pool.Request.new g set blocks ⦃ q =>
    askOf q = .of cshake (setting g) (nats set.val) blocks.val ∧ q.far.val < Moulin.P ⦄) ∧
  ∀ q : pool.Request, (pool.Request.impl.set q ⦃ s => s.val = q.set.val ⦄ ∧ pool.Request.impl.attempts q = ok q.attempts) ∧
    if (askOf q).Placed then ∃ pl, q.placement = ok (.Ok pl) ∧ place.Placement.new q.attempts q.chain = ok (some pl)
    else q.placement = ok (.Err .Task) ∧ (∀ c, q.expand c = ok (.Err .Task, c)) ∧ ∀ (E : Type) (I : engine.Engine E),
      pool.Pool.coordinator I q = ok (.Err .Task) ∧ ∀ c K y seed, pool.Pool.party I c K q y seed = ok (.Err .Task)
/-- A call of a member on any bytes never panics. It gives the step or the abort of the text and the state after it, and it fails to end
just where a draw of pads does not end. -/
def PartyRuns {E ε ω : Type} (Is : pool.Pool E → Chan → Pooling ε ω → List Field → Prop) (I : engine.Engine E)
    (S : Session (Pooling ε ω) (Option Glaze.Coins × Given) Bytes) (c : crs.Crs) : Prop :=
  ∀ p st (y : Slice U8), PartyIs (·.channel) Is p st → let x := Party.round calls S st (bytes y.val)
    Glaze.Runs (session.Party.round (code I) p c y) (if ∃ g, x.1 = .ok (.done (none, g)) then none else some x) fun r x =>
      Ends (StepIs Made) r.1 x.1 ∧ PartyIs (·.channel) Is r.2 x.2
/-- **The two starts and each round.** Is says which state of the text a state of the code holds. The reference string c of a round is ready
for the engine if it passes the test. -/
def Pools : Prop := Wide → ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ (q : pool.Request) pl (B : Box I pl.layout En σ) run,
  let a := askOf q; let ready c := Stocks c pl.layout σ.crs σ.signers
  q.placement = ok (.Ok pl) → Follows pl q.far B run → σ.signers = a.indices → σ.crs = some (a.seed cshake) → ∃ Is,
    (∀ c, let S := (pooling cshake calls En run).guarded (ready c)
      ((ready c → B.Ready c) → PartyRuns Is I S c) ∧ CoordinatorMeets (·.channel) Is (code I) calls S c (bytes ·.val = ·)) ∧
    (∀ c K (y : Slice U8) seed, (K.id.val ∈ a.set → σ.place = a.set.idxOf K.id.val) → pool.Pool.party I c K q y seed ⦃ r =>
      Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) r
        (Pooling.party cshake calls (ready c) (keyOf K) a (bytes y.val) (bytes seed.val)) ⦄) ∧
    (σ.place = 0 → pool.Pool.coordinator I q ⦃ r =>
      Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) r (Pooling.coordinator cshake a) ⦄)
end Refine.GlazeEngine
