import Refine.GlazeEngine.Statement.Whole
import Refine.GlazeDealer.Statement.Keys
/-! # Keys and pool together

Ready and Paired are the terms in which Refine.GlazeDealer speaks of the keys of deal_for and deal_listed. On such keys a pool starts, and what it returns leaves an honest run
of Glaze no premise on keys or coins but true products. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake setting keyOf coinsOf)
variable [X : glaze_engine.Ext]

/-- The keys K of a set are ready and paired in the group g, and q is their request for this count of blocks. -/
structure Asked (g : glaze.session.Group) (K : List glaze.session.Key) (blocks : Usize) (q : pool.Request) : Prop where
  group : (setting g).Ok g
  ready : ∃ A, Glaze.Dealer.Ready g A K
  paired : Glaze.Dealer.Paired K
  request : ∃ set : Slice Usize, set.val = K.map (·.id) ∧ pool.Request.new g set blocks = ok q
/-- **No member refuses to start**, if the request is placed and the string was expanded for it. The premises of Returns on keys hold. -/
def Opens : Prop := Wide → ∀ g K blocks q pl c (seeds : List _), Asked g K blocks q → q.placement = ok (.Ok pl) → Engine.Expanded calls c →
  Stocks c pl.layout (some ((askOf q).seed cshake)) (askOf q).indices → seeds.length = K.length →
  (∃ (G : _) (D : Moulin.Engine.Scene G) (at' : _), Ready c q (K.zip seeds) D at') ∧
  ∃ x, pool.Pool.coordinator lattice q = ok (.Ok x) ∧ ∀ y ∈ K.zip seeds, ∃ z, pool.Pool.party lattice c y.1 q x.2.deref y.2 = ok (.Ok z)
/-- **A session on these keys and coins is prepared, and dealt if the products were true.** N, id, coins and given are as Returns gives them. The
premises that remain are on sizes, on the signers' states, and on samplers, steering and argument. -/
def Serves : Prop := Wide → ∀ g K blocks q (ε ω : Type) G (N : Network ε ω) (coins : List glaze.session.Coins) given (S : Glaze.Session) O ρ,
  let Γ := setting g
  Asked g K blocks q → (askOf q).Placed → N.a = askOf q → N.Ended G S.id (fun j => coins[j]?.map coinsOf) given → coins.length = K.length →
  O.H = cshake → S.set = K.map (·.id.val) → S.blocks = blocks.val → (∀ k ∈ K, S.key k.id.val = keyOf k) →
  (∀ j (h : j < coins.length), S.coins S.set[j]! = coinsOf coins[j]) →
  (S.id.length = 32 ∧ S.M.length < 2 ^ 32 ∧ S.b < S.blocks ∧ S.k < Γ.perBlock ∧ Γ.n < 2 ^ 16) →
  (∀ i ∈ S.set, (S.state 0 i).coins = some (S.coins i) ∧ (S.state 0 i).last ≠ some S.id) → (∀ i ∈ S.set, Glaze.Shaped (S.outside O i) Γ ρ) →
  ((∀ c s x, ∀ y ∈ (O.blockCommit c s x).join, y.length = 64) ∧ ∀ c k x s, (O.leafDigest c k x s).length = 64) →
  (∀ (st : Glaze.Input) (x : Glaze.Before) r s s', (∀ j < 4, st.links[j]! = x.mu[j]! + st.lambda[j]! * x.e) →
    ∀ π ∈ (O.prove st x r s s').join, O.verify st π ≠ some false) →
  S.Prepared O Γ ρ ∧ ∀ τ, Exact N.a.model G K.length given τ → S.Dealt O Γ ρ
omit X in
/-- **Two full layouts fit** at each chain of 3 to 23 bits. -/
def Roomy : Prop := ∀ r : Glaze.Game.OnEngine.Request, 0 < r.A → r.A ≤ 32768 → 3 ≤ r.n → r.n ≤ 23 → Fits r
def Keyed : Prop := Opens ∧ Serves ∧ Roomy
omit X in
/-- Some keys and request meet these premises. -/
def SomeAsked : Prop := Wide → ∃ (_ : glaze_engine.Ext) (g : _) (K : _) (blocks : _) (q : _), Asked g K blocks q ∧ (askOf q).Placed
end Refine.GlazeEngine
