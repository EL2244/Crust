import Moulin.Proof.Majority.Roster.FirmPlan
import MoulinUnaided.Whole.StrongWin
open Moulin.Proof MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.SeedLayer (pulled)
open Moulin.Proof.FirmUp (Plea noting)
open Moulin.Proof.Taken.Firm (booked ideal)
open Common (onBelow)
open Moulin.Proof.Box (Ora)

def listed (G : Setup) (byMsg : Bool) : Game Unit (Call.Reply (G := G)) Plea :=
  .on Ora.law (pure ((), (.init, []))) (noting Box.answer FirmUp.adds) fun o s => verdict byMsg o s.1 s.2
def Carried : Prop := ∀ (G : Setup) b B,
  (tops (booked (G := G) true (verdict b))).chance B = (tops (booked false (verdict b))).chance B
def Boxed : Prop := ∀ (G : Setup) (ι Y : Type) ring k Hides ε b (B : Caller G ι Y Plea), Half.Good ring k Hides ε →
  Half.Covered Hides B → (pulled (booked false (verdict b)) ring k).ideal.chance B ≤ (listed G b).chance (ideal ring k B) + hides G ε
def Deferred : Prop := ∀ (G : Setup) (ι Y : Type) ring k b (B : Caller G ι Y Plea),
  (listed G b).chance (ideal ring k B) ≤ (FirmUp.game b).chance (ideal ring k ((defer G ι Y Plea).run B))
def Passing : Prop := ∀ (G : Setup) (ι Y α : Type), let o : Ask G × Option ι → Bool := (Ask.isOra ·.1); let L := defer G ι Y α
  (∃ ans, L.Reads o o (fun _ => ()) ans id) ∧ L.Steps o (Sum.elim o fun _ => true) (fun _ => True) 0 ∧
  L.Steps o (onBelow (!o ·)) (fun _ => True) 3 ∧ ∀ Hides B, Half.Covered Hides B → Half.Covered Hides (L.run B)
end MoulinUnaided.Whole.StrongWin
