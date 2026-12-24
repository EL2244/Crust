import Moulin.Proof.Majority.Roster.FirmAfter
import Moulin.Proof.Majority.Roster.Half
import MoulinUnaided.Whole.Commit.Relaxed
import MoulinUnaided.Whole.Parts.Layouts
open Moulin.Proof.Box Moulin.Proof.FirmUp MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Taken.Firm
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Engine.Maj (Unread Relaxed)
open MoulinUnaided.Whole.SeedLayer (pulled Narrow)
open MoulinUnaided.Whole.KeyStore (entire)
open Moulin.Engine.Maj.Dig (ridOf)
open Moulin.Proof.FirmUp (Book Plea verdict)
open Common (onBelow)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι Y : Type}

def ideal (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : Engine.M Y) (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y α) : Attacker G α :=
  (MoulinUnaided.Whole.Parts.Layouts.relay G).run (MoulinUnaided.Whole.PadLayer.plain.run ((Half.late ring k).run B))
def Carried : Prop := ∀ (G : Setup) b B,
  (tops (booked (G := G) true (FirmUp.verdict b))).chance B = (tops (booked false (FirmUp.verdict b))).chance B
def Boxed : Prop := ∀ (G : Setup) (ι Y : Type) ring k Hides ε b (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y Plea), Half.Good ring k Hides ε →
  Half.Covered Hides B → (pulled (booked false (FirmUp.verdict b)) ring k).ideal.chance B ≤
    (FirmUp.game b).chance (ideal ring k B) + hides G ε
def Lifted : Prop := ∀ (G : Setup) (α : Type) (last : α → MoulinUnaided.Box.State G → Book → X Bool),
  Narrow (booked false last) ∧ (booked false last).ideal.Profile (Ask.isOra ·.1) (fun _ => false) (fun _ => 1) ∧
  (∀ (ι Y : Type) (ring : Y → ι → _) k, Engine.Maj.Unread (pulled (booked false last) ring k) ∧
    (G.Ok → (∀ t, t.Ok → (placing (kindOf (G := eng G) t)).Ok (kindOf t)) →
      (pulled (booked false last) ring k).IdealRules (layoutOf placing G.cls) ∧
      ((∀ l, Unmarked fun b s => last b s l) → Relaxed (pulled (booked false last) ring k) (layoutOf placing G.cls) False))) ∧
  ∀ D ρ pk, let B := stack D last ρ pk
    (∃ Good view Has, B.Lawful (entire D ridOf (fun no => (recOf no).run) (booked true last) ρ true) Good view Has) ∧
    (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) 2) ∧ B.look.Calls B.free 0 ∧ B.look.Calls (!B.free ·) 2
def Backed : Prop := ∀ (G : Setup) (ι Y : Type) ring k, (∀ Hides ε (B : MoulinUnaided.Whole.CheckKeys.Caller G ι Y Plea), Half.Good ring k Hides ε →
    Half.Covered Hides B → (Firm.firm G.caps).chance ((FirmUp.sim G).run (ideal ring k B)) ≤
      (Firm.firm G.caps).chance ((own ring k).run B) + hides G ε) ∧
  let o : Ask G × Option ι → Bool := (Ask.isOra ·.1)
  (∃ ans, (own ring k).Reads o Box.Call.isOra (fun _ => ()) ans id) ∧
  (own ring k).Steps o (Sum.elim Box.Call.isOra fun _ => true) (fun _ => True) (131 * 1024) ∧
  (own ring k).Steps o (onBelow (!Box.Call.isOra ·)) (fun _ => True) (131 * 32)
end Moulin.Proof.Taken.Firm
