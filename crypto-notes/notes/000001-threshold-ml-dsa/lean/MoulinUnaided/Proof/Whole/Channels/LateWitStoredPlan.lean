import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitBoard
open MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.DigestLayer (Hold Started)
variable {G : MoulinUnaided.Box.Setup} (k : Kit G) (ρ₀ : ℕ)

abbrev inside (z : (W G).K.σ) : State G := z.2.2.2.w.1
def after (cs : List (Common (E G))) (L : List (Item G)) : Hold (E G) (Item G) := { hold k ρ₀ cs with after := MoulinUnaided.Whole.DigestLayer.past L }
abbrev ridAt := (side (G := G) k.pk).sid (k.A.of (k.A.sid (rid k ρ₀)))
variable (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N) (sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N)
structure Beyond (cs : List (Common (E G))) (L : List (Item G)) (X : Board k) : Prop where
  len : cs.length = 21
  world : X.w.runs.length = (seatsOf (G := G) ρ₀).length ∧
    ∀ (c : ℕ) (j : MoulinUnaided.Box.Party G), (seatsOf ρ₀)[c]? = some j → (MoulinUnaided.Whole.LatticeCommit.seenOf X.w)[c]? = some (j, (task ρ₀, cs), none)
  runs : X.b.runs = (seatsOf ρ₀).map (began k ρ₀)
  gates : X.b.gates = [hold k ρ₀ cs] ∧ X.b.listed = []
  rids : ∀ c, X.b.rid c = X.u.rid c ∧ X.u.rid c = if c < (seatsOf (G := G) ρ₀).length then some (rid k ρ₀) else none
  met : ∀ c < (seatsOf (G := G) ρ₀).length, c ∈ X.b.met
  held : ∀ a ∈ X.b.held, (∃ ds, ds <:+ cs ∧ a = hold k ρ₀ ds) ∨ ∃ L', L' <:+ L ∧ a = after k ρ₀ cs L'
  names : ∀ y ∈ X.b.names, ∃ L', L' <:+ L ∧ L'.length = 7 ∧ y.2 = ((stack k idle).made [task ρ₀] 0 L', after k ρ₀ cs L')
  out : X.u.out = [] ∧ X.v.lost = false
  keys : ∀ j ∈ (task (G := G) ρ₀).old, MoulinUnaided.Whole.Pairwise.Holds X.u X.v (rid k ρ₀) j (· ∈ Others ρ₀ j) (key k ρ₀ dr sl j)
  record : ∀ j ∈ (task (G := G) ρ₀).old, (X.u.rings (.inr 0, j)).isSome ∧ X.u.rings (.inr 0, j) = X.u.rings (.inl (rid k ρ₀), j)
  rings : ∀ r j, r ≠ rid k ρ₀ → X.u.rings (.inl r, j) = none
  used : ∀ j i, j ∉ (task (G := G) ρ₀).old ∨ i ∉ (task (G := G) ρ₀).old → X.u.used j i = 0
  coins : X.c.made.length = (seatsOf (G := G) ρ₀).length ∧ ∀ x ∈ X.c.sent, x.1.2.2.1 = task ρ₀
  passed : ∀ c ∈ X.w.passed, c < X.w.runs.length
  kept : ∀ x ∈ X.c.kept, x.1.1 < (seatsOf (G := G) ρ₀).length
  sent : ∀ y ∈ X.b.sent, y.hold.rid = rid k ρ₀
variable {k ρ₀ dr sl} in
theorem Beyond.more {cs L M X} (h : Beyond k ρ₀ dr sl cs L X) (e : L <:+ M) : Beyond k ρ₀ dr sl cs M X :=
  { h with
    held := fun a ha => (h.held a ha).imp_right fun ⟨L', s, q⟩ => ⟨L', s.trans e, q⟩
    names := fun y hy => let ⟨L', s, q⟩ := h.names y hy; ⟨L', s.trans e, q⟩ }
def Nets (OK : (y : (W G).K.Z) → (W G).K.V y) (j : MoulinUnaided.Box.Party G) (x : Item G) (z : (W G).K.σ) (l : List ℕ) (z' : (W G).K.σ) : Prop :=
  ∃ r sh, Walk OK ((W G).K.answer (call (.net 0 j x)) z) (r, z') ∧ MoulinUnaided.Whole.BaseLayer.shown (.net 0 j x) r = some sh ∧ MoulinUnaided.Whole.BaseLayer.said sh = l

def BeyondClean : Prop := ∀ (G : MoulinUnaided.Box.Setup) (k : Kit G) ρ₀ dr sl cs L X, Beyond k ρ₀ dr sl cs L X → ¬ X.b.Lost k.A (stack k idle)
end Moulin.Proof.Late.Wit
