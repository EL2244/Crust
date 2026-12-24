import Refine.GlazeJoined.Statement.Pool
/-! # The calls of a pool compute the text

The claims hold on any incoming bytes, for any engine of the code that meets Box and any program that its stages follow. Boxed gives both for
the lattice engine and the model's program. -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Box Chan CoordinatorIs CoordinatorMeets Ends Engine Field Party PartyIs Seat StepIs Stocks Wide calls)
open _root_.Glaze.Game.Joined.OnEngine (Request)
open _root_.Moulin.Engine (Setup Scene)
open Refine.Glaze (cshake Small ip)

def askOf (q : pool.Request) : Ask := let s := q.setting
  ⟨nats s.set.val, bytes s.group.val, bytes s.«name».val, s.blocks.val, s.per_block.val, s.threshold.val, layoutOf q.form, s.secret.val,
    q.chain.val, q.far.val, q.comb.val, q.signers.val, q.parties.val, formOf q.form⟩
/-- What Request::new gives on a group off the tossed kind: the layout of its form, a secret of at most 64 bytes, a far below P, and the layout by kinds. -/
def Built (q : pool.Request) : Prop := LayoutIs q.setting.layout (layoutOf q.form) ∧ q.setting.secret.val ≤ 64 ∧ q.far.val < Moulin.P ∧
  q.family = .Kinds ∧ q.setting.tossed = false ∧ q.form.kind.val ≠ 4
/-- The code's pool is that of the text, with nothing in the fields of the tossed kind, and it has the shape that a signer asks on each group with the sizes of the request. -/
def Gave (a : Ask) (r : pool.Ready) (x : Ready) : Prop := readyOf r = x ∧ (bytes r.early.val = zeros 64 ∧ r.halves.val = [] ∧ ∀ y ∈ r.roots.val, y.val = []) ∧
  ∀ Γ : Setting, Γ.L = a.L → Γ.per = a.per → Γ.T = a.T → Shaped Γ r

variable [X : glaze_joined.Ext]
abbrev code {E : Type} (I : engine.Engine E) := pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic I
/-- **Requests.** new reads the group, placement refuses just the requests that the text refuses, and each start then refuses too. -/
def Requests : Prop := Wide →
  (∀ g A Φ (set : Slice Usize) (blocks : Usize), Made g A Φ → let Γ := setting g A Φ
    pool.Request.new g set blocks ⦃ q => Built q ∧ askOf q = ⟨nats set.val, Γ.group, Γ.sn, blocks.val, Γ.per, Γ.T, Γ.L, Γ.secret,
      g.row.core.chain.val, far g.row, g.row.comb.val, Γ.signers, Γ.n, Γ.form⟩ ⦄) ∧
  (∀ r : pool.Ready, r.public ⦃ p => (p.sid, p.last, p.set, p.blocks) = (r.sid, r.last, r.set, r.blocks) ⦄) ∧
  ∀ q : pool.Request, q.family = .Kinds →
    if (askOf q).Placed then ∃ pl G, q.placement = ok (.Ok (.Kinds pl)) ∧ G.val = (askOf q).quartets ∧ place.Placement.new G q.chain q.comb = ok (some pl)
    else q.placement = ok (.Err .Task) ∧ (∀ c, q.expand c = ok (.Err .Task, c)) ∧ ∀ (E : Type) (I : engine.Engine E),
      pool.Pool.coordinator I q = ok (.Err .Task) ∧ ∀ c K y n u, pool.Pool.party I c K q y n u = ok (.Err .Task)
/-- **The two starts and each round.** Is says which state of the text a state of the code holds, and it binds no erasure. A call of a member on any bytes never panics. It
gives the step or the abort of the text and the state after it, and it fails to end just where a draw of the text does not end. -/
def Pools : Prop := Wide → ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ (q : pool.Request) pl (B : Box I pl.layout En σ) run,
  let a := askOf q; let ready c := Stocks c pl.layout σ.crs σ.signers
  Built q → q.placement = ok (.Ok (.Kinds pl)) → Stages pl q.far B a.quartets run → σ.signers = a.indices → σ.crs = some (a.seed cshake) → ∃ Is,
    (∀ c, let S := (pooling cshake calls En run).guarded (ready c)
      ((ready c → B.Ready c) → ∀ p st (y : Slice U8), PartyIs (·.channel) Is p st →
        Glaze.Runs (session.Party.round (code I) p c y)
          (if ready c ∧ Stuck cshake calls En run st (bytes y.val) then none else some (Party.round calls S st (bytes y.val)))
          fun r x => Ends (StepIs (Gave a)) r.1 x.1 ∧ PartyIs (·.channel) Is r.2 x.2) ∧
      CoordinatorMeets (·.channel) Is (code I) calls S c fun p x => (bytes p.sid.val, bytes p.last.val, nats p.set.val, p.blocks.val) = x) ∧
    (∀ c (K : keys.Key) ν (y : Slice U8) n u, Small 31 (ip K.tested.kappa) → (K.id.val ∈ a.set → σ.place = a.set.idxOf K.id.val) →
      pool.Pool.party I c K q y n u ⦃ r => Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) r
        (Pooling.party cshake a calls (ready c) (keyWith K ν) (bytes y.val) n.val (bytes u.val)) ⦄) ∧
    (σ.place = 0 → pool.Pool.coordinator I q ⦃ r =>
      Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) r (Pooling.coordinator cshake a) ⦄)
/-- **The pads cancel.** If the members of a set hold the same key for each pair, their padded shares add up to the sum of their shares. This speaks
of a set whose members all follow the text, and nothing is claimed of what the pads hide. -/
def Cancels : Prop := ∀ H (a : Ask) sid (m : ℕ → Member) (e : ℕ → List Glaze.F) (mu : ℕ → List Glaze.Four) (x : ℕ → List Glaze.F × List Glaze.Four), a.set.Nodup →
  (∀ i ∈ a.set, (m i).key.id = i ∧ (∀ j ∈ a.set, (m i).key.pairs[j]! = (m j).key.pairs[i]!) ∧ (e i).length = 4 * a.quartets ∧
    (mu i).length = a.quartets ∧ (m i).padded H a sid (e i) (mu i) = some (x i)) →
  (∀ k, (a.set.map fun i => (x i).1.getD k 0).sum = (a.set.map fun i => (e i).getD k 0).sum) ∧
  ∀ g, (a.set.map fun i => (x i).2.getD g 0).sum = (a.set.map fun i => (mu i).getD g 0).sum

variable (r : Request)
/-- The opened products, and those that place i of n is handed, counted from the first product. -/
def shown : List ℕ := (shownSlots r).map fun x => 16384 * x.1.val + x.2.val
def held (i n : ℕ) : List ℕ := (List.range (16384 * r.pairs.length)).filter fun a => a / 16384 % n = i ∧ a ∉ shown r
/-- The scene has the model's layout of the pool, and the party j has its place among the signers of the seat. -/
structure Sits {G : Setup} (D : Scene G) (j : Moulin.Engine.Party G) (σ : Seat) : Prop where
  layout : D.L = r.layout True G
  signers : σ.signers = (Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (Engine.signers D)[σ.place]? = some j
/-- Each seat of rising indices in [1, 128] has such a scene. -/
def Seats : Prop := ∀ r (σ : Seat), σ.signers.IsChain (· < ·) → (∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128) → σ.place < σ.signers.length →
  ∃ (G : Setup) (D : Scene G) (j : Moulin.Engine.Party G), Sits r D j σ
/-- **The engine meets the box** at the seat, an expanded reference string that passes the test is ready, and the stages follow the model's program. -/
def Boxed : Prop := Wide → ∀ (q : pool.Request) pl, q.placement = ok (.Ok (.Kinds pl)) → Built q → let r := (askOf q).model
  ∀ (G : Setup) (D : Scene G) j σ, Sits r D j σ →
  ∃ B : Box engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine pl.layout (Engine.lattice calls j D (shown r) (held r)) σ,
    (∀ c, Engine.Expanded calls c → Stocks c pl.layout σ.crs σ.signers → B.Ready c) ∧ Stages pl q.far B (askOf q).quartets (run r Met.read)
/-- **expand** keeps a reference string expanded with all that it held, and makes it pass the test of the pool. -/
def Expands : Prop := Wide → ∀ (q : pool.Request) pl c, q.placement = ok (.Ok (.Kinds pl)) → Engine.Expanded calls c → c.keys.val.length < 2 ^ 63 →
  q.expand c ⦃ y => y.1 = .Ok () ∧ Engine.Expanded calls y.2 ∧ Stocks y.2 pl.layout (some ((askOf q).seed cshake)) (askOf q).indices ∧
    (∀ L s S, Stocks c L s S → Stocks y.2 L s S) ∧ y.2.keys.val.length ≤ c.keys.val.length + 128 ⦄
end Refine.GlazeJoined.Pooled
