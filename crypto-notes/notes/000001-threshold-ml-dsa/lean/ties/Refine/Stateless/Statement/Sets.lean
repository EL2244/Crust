import Refine.Stateless.Statement.Calls
/-!
# The view fixes an evaluator's key tags

A repair can give a party another set of key tags under the same names of pair keys. Take two values of one party's stored
keys, each with a named key to the dealer, and a run of one session for attempts on each. Reply E + 1, after E exchanges,
carries the proofs. If both runs come to one view after the delivery that follows it, they prove with the same key tags, unless
one name under one key digest stands for two pair keys, or the hash of views collides on inputs that the claim lists.

The message to the dealer in this reply can itself differ under one pad, so the network can see the sum of two hashes, which no
claim bounds (by hand: only a corrupt dealer gives two sets, and it holds the pad). The claim does not follow the views on to
steps 6 to 8, does not show that a name fixes its key, and says nothing of dealt keys, which have no names. No witness of the
premises is proved.
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions
open nunatak_stateless

/-- Two inputs with one hash for the purpose p. -/
def Collide (T : Streams) (p : String) (a b : Bytes) : Prop := a ≠ b ∧ T.view (ascii p) a = T.view (ascii p) b
/-- What the next view hashes. -/
def viewInput (r : party.Run) (x : Carried) : Bytes := bytes r.view.val ++ x.2.flatMap fun s => s.elim [0] (1 :: ·)
/-- The key tags with which the evaluator e proves in the session of r. -/
def provesWith (O : Oracles) (K : Keys) (e : Party) (r : party.Run) : Poly → Fin 256 → Tag :=
  (setting O K (listing r.session) e 0 0 0).U
/-- The evaluator e, under a named key with the dealer, takes the last exchange's delivery d in the run r, sends reply E + 1
with messages under 2^30 bytes, holds r' after it, and opens the next delivery x, as Rounds.opens and Rounds.step give these
for the code. -/
structure Proving [nunatak_stateless.Ext] (T : Streams) (O : Oracles) (K : Keys) (e : Party) (k : keys.Keys)
    (r r' : party.Run) (x : Carried) : Prop where
  keys : HoldsKeys K e k ∧ K.Z.mac = O.mac ∧ K.Fits (listing r.session) e ∧
    K.M.named e (listing r.session).D ≠ List.replicate 64 0
  begun : (listing r.session).attempts = true ∧ ∃ g, Begun (listing r.session) (setting O K (listing r.session) e g 0 0) r
  round : 1 ≤ r.exchanges.val ∧ r.exchanges.val ≤ 6 ∧ r.round = r.exchanges ∧ r.done = false ∧ r.report.val = []
  sends : ∃ d z p v o r₁ y, IsCarried d z ∧ party.Run.open_delivery r k d = ok (.Ok p) ∧
    bytes v.val = nextView T (bytes r.view.val) z.2 ∧
    party.Run.evaluator_round { r with view := v } k p r.view = ok (.Ok o, r₁) ∧ (∀ m ∈ o.1.val, m.val.length < 2 ^ 30) ∧
    party.Run.step r k d = ok (y, r')
  opens : (∃ d, IsCarried d x) ∧ ∃ ps, opens T O.mac k r' x = .ok ps
/-- **The claim.** -/
def Fixes : Prop := Words64 → ∀ [nunatak_stateless.Ext] O T, Runs O → Draws T → ∀ K₁ K₂ e k₁ k₂ r₁ r₂ r₁' r₂' x₁ x₂,
  Proving T O K₁ e k₁ r₁ r₁' x₁ → Proving T O K₂ e k₂ r₂ r₂' x₂ → listing r₁.session = listing r₂.session →
  nextView T (bytes r₁'.view.val) x₁.2 = nextView T (bytes r₂'.view.val) x₂.2 →
  let D := (listing r₁.session).D
  provesWith O K₁ e r₁ = provesWith O K₂ e r₂ ∨
  (k₁.kd = k₂.kd ∧ k₁.names.val[D]! = k₂.names.val[D]! ∧ k₁.pair.val[D]! ≠ k₂.pair.val[D]!) ∨
  Collide T "V" (viewInput r₁' x₁) (viewInput r₂' x₂) ∨
  (∃ m₁ ∈ r₁'.sent.val[0]!, ∃ m₂ ∈ r₂'.sent.val[0]!,
    Collide T "slot" (bytes k₁.kd.val ++ str8 (bytes m₁.val)) (bytes k₂.kd.val ++ str8 (bytes m₂.val))) ∨
  Collide T "held-set" (bytes r₁'.view.val ++ setBytes (provesWith O K₁ e r₁)) (bytes r₂'.view.val ++ setBytes (provesWith O K₂ e r₂))

end Refine.Stateless
