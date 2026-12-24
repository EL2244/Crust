import Moulin.Proof.Engine.TossLaw
import Moulin.Proof.Majority.Link.ComCoinLoose
import MoulinUnaided.Proof.Whole.Crs.Law
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg Tab Near)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Pledge Reply Bits)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (lower Taking pulled start Narrow)
open MoulinUnaided.Whole.KeyStore (Source Store Suits)
variable {G : Setup} {F : Face G} {α τ : Type} {D : Finset (Fin 256)}

abbrev Named (F : Face G) (D : Finset (Fin 256)) := lower F (Slot G) (Store D G)
variable (name : Digest G → Piece) (K : Taking F α) (ρ : Rules G) (k : Supply D G)
abbrev after : After (coordinator (Named F D)) α := coordinated (pulled K Store.ring (pure k.1))
abbrev up : Upper (coordinator (Named F D)) := Toss.up (after K k)
abbrev Ground := World G × (up K k).σ
def run (y : Move (coordinator (Named F D))) (z : Ground K k) : PMF (y.Reply × Ground K k) :=
  (lawU 0 (up K k) (Engine.Shared.answer ρ ((naming D G).str k.2) (Engine.Shared.real ρ) y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def seenOf (w : World G) : List (Party G × Digest G × Option Echo) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
def step : (y : Move (Named F D)) → Ground K k → PMF (y.Reply × Ground K k)
  | .base y, z => run K ρ k (.base (.inl y)) z
  | .start j t, z => run K ρ k (.start j t) z
  | .audit c, z => run K ρ k (.audit c) z
  | .coin e d, z => run K ρ k (.coin e d) z
  | .pass c v, z => if ∃ a ∈ (seenOf z.1)[c]?, Suits a.2.1.1 v.2 then run K ρ k (.pass c v) z else .pure (none, z)
  | .reply c r held off, z => run K ρ k (.reply c r held off) z
  | .look, z => run K ρ k .look z
abbrev Blocks := Written × Tab fun _ : Option Piece => Block
def block (s : Option Piece) (z : Blocks) : PMF (Block × Blocks) :=
  (z.1.1 s).elim ((tab (V := fun _ => Block) (fun _ => unif _) s z.2).map fun r => (r.1, z.1, r.2)) fun b => .pure (b, z)
def write (m : Lead G) (z : Blocks) : PMF Blocks := if m.Keys then (k.write m z.1).map (·, z.2) else .pure z
abbrev Coins (G : Setup) := Point G → Option (Val G)
def drawn (p : Point G) (T : Coins G) : PMF (Val G × Coins G) := tab (V := fun _ => Val G) (fun _ => unif _) p T
def asked (p : Point G) (z : Coins G × Coins G) : PMF (Val G × Coins G × Coins G) :=
  (z.1 p).elim ((drawn p z.2).map fun r => (r.1, z.1, r.2)) fun v => .pure (v, z)
def point (m : Lead G) (y : Piece × Bits) : Point G := (name m.d.near, m.e, k.total { m with y := y })
def Good (G : Setup) : Source → Prop | .fixed _ => True | .string _ n => n < G.R
structure Tosser (G : Setup) (τ : Type) where
  (ask : Point G → τ → PMF (Val G × τ)) (pick : Lead G → τ → PMF ((Piece × Bits) × τ))
def timely : Tosser G (Coins G) := ⟨drawn, fun m T => .pure (m.y, T)⟩
def boxer (new : Bool) : Tosser G ((ℕ × Coins G) × Coins G) where
  ask p z := (asked p (z.1.2, z.2)).map fun r => (r.1, z.1, r.2.2)
  pick m z := if Good G m.source then (Maj.Com.late m.K m.made).bind fun y =>
      if z.1.1 < 3 * ρ.nb then (unif (Val G)).map fun v =>
        (y, (z.1.1 + 1, if new then Function.update z.1.2 (point name k m y) (some v) else z.1.2), z.2)
      else .pure (y, z)
    else .pure (m.y, z)
abbrev Call (F : Face G) (D : Finset (Fin 256)) := Tell F (Slot G) (Store D G)
def realH (S : Tosser G τ) : (x : Call F D) → (Ground K k × Blocks) × τ → PMF (x.Reply × (Ground K k × Blocks) × τ)
  | .move y, z => (step K ρ k y z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .start j t _, z => (step K ρ k (.start j t) z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .ask p, z => (S.ask p z.2).map fun r => (r.1, z.1, r.2)
  | .fix e d v, z => .pure ((), ((z.1.1.1.fix e d v, if e = .four then ((z.1.1.2.1.1, some v.2), z.1.1.2.2) else z.1.1.2), z.1.2), z.2)
  | .last .., z => .pure ((), z)
  | .block s, z => (block s z.1.2).map fun r => (r.1, (z.1.1, r.2), z.2)
  | .ring s, z => .pure (((k.1.ring s.slot).1, s.slot), z)
  | .lead m, z => (S.pick m z.2).bind fun r => (write k { m with y := r.1 } z.1.2).map fun W => (r.1, (z.1.1, W), r.2)
def idealH (anew : Bool) : (x : Call F D) → (Ground K k × Blocks) × Coins G × Coins G →
    PMF (x.Reply × (Ground K k × Blocks) × Coins G × Coins G)
  | .move y, z => (step K ρ k y z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .start j t _, z => (step K ρ k (.start j t) z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .ask p, z => (asked p z.2).map fun r => (r.1, z.1, r.2)
  | .fix e _ v, z => if e = .four then (run K ρ k (.base (.inr (some v.2))) z.1.1).map fun r => ((), (r.2, z.1.2), z.2) else .pure ((), z)
  | .last .., z => .pure ((), z)
  | .block s, z => (block s z.1.2).map fun r => (r.1, (z.1.1, r.2), z.2)
  | .ring s, z => .pure (((k.1.ring s.slot).1, s.slot), z)
  | .lead m, z => (if anew ∧ Good G m.source then Maj.Com.late m.K m.made else .pure m.y).bind fun y =>
      (step K ρ k (.coin m.e m.d) z.1.1).bind fun c => (unif (Val G)).bind fun v =>
        (write k { m with y := y } z.1.2).map fun W => (y, (c.2, W),
          c.1.elim z.2.1 fun c => Function.update z.2.1 (point name k m y) (some (m.e.mix c v)), z.2.2)
def loose : Drawing := fun h keying s n two four => if h ∧ Good G s then
    each 4 fun e => if e = 3 then oneReal four else oneLoose two else pledges h keying s n two four
variable (gate : ℕ → ℕ) (A : F.I → Prog (Act (upper F)) Reply α)
def played (h : (x : Call F D) → (Ground K k × Blocks) × τ → PMF (x.Reply × (Ground K k × Blocks) × τ)) (μ : Drawing) (t : τ) : ℝ≥0∞ :=
  start K fun i w T => val h (fun r z => Toss.pay (after K k) r.1 z.1.1.2)
    ((A i).serve (layer (X := Store D G) D name gate ρ.nb μ) .empty)
    (((.empty, ((k.1, w), none), T), k.first, fun _ => none), t)
abbrev atTime (μ : Drawing) := played name K ρ k gate A (realH K ρ k timely) μ fun _ => none
abbrev atBox (new : Bool) := played name K ρ k gate A (realH K ρ k (boxer name ρ k new)) (loose (G := G)) ((0, fun _ => none), fun _ => none)
abbrev atIdeal (anew : Bool) (μ : Drawing) := played name K ρ k gate A (idealH name K ρ k anew) μ (fun _ => none, fun _ => none)

def All (p : ∀ (G : Setup) (F : Face G) (α : Type) (D : Finset (Fin 256)) (_ : Digest G → Piece) (_ : Taking F α) (_ : Rules G)
    (_ : Supply D G) (_ : ℕ → ℕ) (_ : F.I → Prog (Act (upper F)) Reply α), Prop) : Prop :=
  ∀ G F α D name K ρ k gate A, G.Ok → ρ.Ok → Narrow K → k ∈ (distM 0 (supply D (withTrapdoors D))).support → p G F α D name K ρ k gate A
def Names : Prop := All fun G _ _ D name K ρ k gate A =>
  atStore D name gate K ρ G.R A pledges (some k) ≤ atTime name K ρ k gate A pledges
def Loosens : Prop := All fun G _ _ _ name K ρ k gate A =>
  atTime name K ρ k gate A pledges ≤ atTime name K ρ k gate A (loose (G := G)) + 3 * ρ.nb * k.1.gap ∧
  atIdeal name K ρ k gate A false (loose (G := G)) ≤ atIdeal name K ρ k gate A false pledges + 3 * ρ.nb * k.1.gap
def Defers : Prop := All fun G _ _ _ name K ρ k gate A =>
  atTime name K ρ k gate A (loose (G := G)) ≤ atBox name K ρ k gate A false ∧
  atIdeal name K ρ k gate A true (loose (G := G)) ≤ atIdeal name K ρ k gate A false (loose (G := G))
def Boxes : Prop := Each fun G _ _ D name gate K ρ A v M => ∀ k : Supply D G,
  Near (atBox name K ρ k gate A false).toReal (atBox name K ρ k gate A true).toReal
    (v.freshX 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512)) (v.freshE 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512))
def Matches : Prop := All fun G _ _ _ name K ρ k gate A =>
  atBox name K ρ k gate A true ≤ atIdeal name K ρ k gate A true (loose (G := G)) + 9 * ρ.nb ^ 2 / 2 ^ 512
def Plain : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name (K : Taking F α) ρ gate A,
  ENNReal.ofReal ((game (naming D G) ρ (coordinated (pulled K Store.ring (withTrapdoors D)))).chance
    ((plain D name gate ρ.nb).run A)) = avg (distM 0 (supply D (withTrapdoors D))) fun k => atIdeal name K ρ k gate A false pledges
end MoulinUnaided.Whole.CrsLayer.Land
