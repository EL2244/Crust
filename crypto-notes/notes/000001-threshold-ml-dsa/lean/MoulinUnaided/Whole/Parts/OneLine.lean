import MoulinUnaided.Whole.Lines
/-! # Unforgeability and secrecy of shares in one game
This module states unforgeability and the secrecy of shares in one game. The game has real channels and committees
given as bytes, and the adversary names the corrupt parties late. The game `flat` serves as the only game of a family,
so one state after the final check serves all keys, and all keys share the caps. Key generation starts only on a
committee whose first honest party stands among the first l + 1 places, with l below 127. Each such place gets its own
bound at the whole caps, while the terms of the channels are paid once. In these bounds a simulator stands in for the
ideal preprocessing F_prep. The term `signing` is a sum of three parts: the checks, twice the hiding of the lattice
commitment after the final check, and a bound on the ideal signer F_sign. Secrecy of shares also pays q^-1280 for each
place. The corrupt parties of a committee are any T - 1 or fewer. Consistency of keys and strong unforgeability are
not stated here. -/
open Moulin.Engine Moulin.Proof MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.DigestLayer.Lines (Many)
open MoulinUnaided.Whole.Committees.OneWorld (Family)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping naming)
open _root_.Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type}

variable (l : Places) (k : Committees.Kit G) (last : α → State G → X Bool)
/-- The game `flat l k.nb last true` as the only game of a family with index 0. It takes its state, its oracles, its
handler of calls and its last step from that game, and it starts every index from one fixed initial state. -/
abbrev one : Lines.Many 0 (Reply G) α where
  σ _ := (flat l k.nb last true).σ
  Z := (flat l k.nb last true).Z
  V := (flat l k.nb last true).V
  ν := (flat l k.nb last true).ν
  init _ := ((.empty, ⟨[], [], [], []⟩, ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), none, fun _ => none, false), ())
  host _ := (flat l k.nb last true).host
  last _ := (flat l k.nb last true).last
/-- The family whose only game is `one l k last`, over the stack built from the empty set, `last` and the key map
`k.pk`. It takes the channel data of each index from that stack. Every call gets the index 0, so each call of a run
names index 0, and this is only notation. Its calls that read the oracles are `ask l k.nb last`. -/
abbrev world : Family G 0 (Reply G) α (flat l k.nb last true).σ := let B := ProtocolLayer.stack ∅ last k.pk
  ⟨B, one l k last, fun _ => ⟨B.sealed, B.regate, B.pads, B.repad⟩, fun _ _ => some 0, ask l k.nb last⟩

variable {l k last} (A : Player k (world l k last)) (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α) (x : Fin 128)
def lined := (apart l k.nb last (idle x) x name).run (hashless A 0)
def coinless := (CrsLayer.plain (F := ProtocolLayer.face G) (but x) sidOf (fun no => (recOf no).run) k.nb).run
  (lined A idle name x)
def boxed : Caller G (Names G) (Store (but x) (eng G)) α := (keeping (Keyed G (but x)) α).run
  ((Engine.Shared.simulator (F := coordinator (Keyed G (but x))) (CrsLayer.naming (but x) (eng G)) (rules G k.nb)).run (coinless A idle name x))
def ahead (v : Gains) (M : ℕ) : Gains := (front 2048 v M).under id (4096 * (12 * M + 62))
def back (v : Gains) (M : ℕ) : Gains := (ahead v M).under (max · 1) (24 * M + 126)
def engine (y : ℝ) : ℝ :=
  let K := coordinated (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors (but x))); let ν := CrsLayer.naming (but x) (eng G)
  trapdoorTerms ν (rules G k.nb) K (coinless A idle name x) + soundnessError k.nb + factor k.nb * (hidingTerms ν (rules G k.nb) K (coinless A idle name x) + y)
def side (v : Gains) (M : ℕ) (y : ℝ) : ℝ := let u := ahead v M
  (√(engine A idle name x y + (trapdoorTerm (but x) sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G k.nb) (lined A idle name x) +
      swapping (eng G) k.nb + G.coins * max 0 (u.freshE 1 (48 * M + 252) 1 (1 / 2 ^ 512)) +
      max 0 (u.freshE 1 (24 * M + 126) (3 * k.nb) (1 / 2 ^ 512)) + (G.coins ^ 2 + 9 * k.nb ^ 2) / 2 ^ 512)) +
    (G.coins * max 0 (u.freshX 1 (48 * M + 252) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (24 * M + 126) (3 * k.nb) (1 / 2 ^ 512)))) ^ 2
def signing (C : Chain.Constants) (a : ℝ) (v : Gains) (M : ℕ) (out : α → Sim G → Box.Boxed Box.Output) : ℝ :=
  checks G + 2 * Parts.hides G + Chain.bound G.caps C a ((back v M).under id (131 * 1024 * (120 * M + 636))) (131 * 32 * (120 * M + 636))
    ((own (G := G) Store.ring (withTrapdoors (but x)) out).run (boxed A idle name x))
def Within (v : Gains) (M : ℕ) (y : Fin 128 → ℝ) : Prop :=
  ∀ (ι L : Type) (d : Draws.Marking ι L (OneWorld.game k (world l k last))) g,
    (d.seeded g).chance A - Draws.seeds g (d.solver.run A) - OneWorld.links A - coll A ≤ ∑ x ∈ lines l, side A idle name x v M (y x)

def Each (G : Box.Setup) (p : ∀ (_ : Places) (_ : Committees.Kit G) (_ : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)), Prop) : Prop :=
  ∀ l k idle, Kit.Ok k → (∀ x ∈ lines l, Idle x (idle x)) → p l k idle
def Bound : Prop := Box.Each fun G C a => Each G fun l k idle =>
  Against k (world l k (verdict Unmet)) (fun v M A => Within A idle onClaim v M fun x =>
    signing A idle onClaim x C a v M fun o m => pure (Sim.last o m)) ∧
  Against k (world l k (verdict Unsigned)) fun v M A => Within A idle onClaim v M fun x =>
    signing A idle onClaim x C a v M (fun o m => pure (Sim.last o m)) +
      ((back v M).under id (2 * (120 * M + 636))).collide 1 (1024 * (31200 * M + 165624)) (1 / 2 ^ 512)
def Hidden : Prop := Box.Each fun G C a => Each G fun l k idle =>
  Against k (world l k leaked) fun v M A => Within A idle onLeak v M fun x => signing A idle onLeak x C a v M Sim.leak + 1 / q ^ 1280
def Silent : Prop := ∀ (G : Box.Setup) l (k : Committees.Kit G) idle r x (A : Player k (world l k (verdict Unmet))),
  (∀ i, Leaves (· matches .found ..) (A i)) →
  Shared.Gauss.selfTarget ((Chain.toSis G.caps).run ((Chain.toCore G.caps).run ((Chain.toOne G.caps r).run
    ((own (G := G) Store.ring (withTrapdoors (but x)) fun o m => pure (Sim.last o m)).run (boxed A idle onClaim x))))) = 0
def Spare : Prop := ∀ (G : Box.Setup) (k : Committees.Kit G), G.Ok → k.Fine → 0 < k.count →
  ∃ idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G), ∀ l, ∀ x ∈ lines l, Idle x (idle x)
def Serves : Prop := ∀ (G : Box.Setup) (l : Fin 127) ρ s, G.Ok → Shapes.Shaped G ρ s → #s.C ≤ l.val → (G.on ρ \ G.C).Nonempty →
  Early (.upTo l) G ρ
def Claims : Prop := Bound ∧ Hidden ∧ Silent ∧ Spare ∧ Serves
end MoulinUnaided.Whole.Lines
