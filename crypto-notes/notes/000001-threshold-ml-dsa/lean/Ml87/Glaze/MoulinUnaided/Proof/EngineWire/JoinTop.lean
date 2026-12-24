import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.JoinCalls
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Names
-- A copy of `MoulinUnaided.Proof.EngineWire.JoinTop`, cut to what is used here, with no constant changed.
/-! # Counting the calls of the shared engine -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Rules Crs Face Mid Top Mode World inTop family below crs)
open EngineWire (Limits naming)
open EngineWire.Join (netMark)
section
variable {G : Engine.Setup} {α : Type}
variable {F : Face G} {e : Top F → Bool} {b : F.Q → Bool} {t : Bool}
attribute [local irreducible] family Engine.elt in
theorem cnt_trapdoors (hd : ∀ x l, e (.draw x l) = false) (ν : Engine.Shared.Naming G) : Cnt e (Engine.Shared.trapdoors ν : Mid F _) 0 := by
  unfold Engine.Shared.trapdoors
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
theorem cnt_shared (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (hb : ∀ y, e (.base y) = b y)
    (hx : ∀ v x, Cnt e (inTop F (F.box v x)) t.toNat) (ρ : Rules G) (S π i own back) (x : Engine.Move F) (w : World G) :
    Cnt e (Engine.Shared.answer ρ S (Engine.Shared.hybrid ρ S π i own back) x w) (netMark b t x).toNat := by
  have mode (s) (x : Engine.Move F) (hx' : ∀ y, x ≠ .base y) :
      Cnt e (Engine.answer ρ s (Engine.Shared.hybrid ρ S π i own back) x w) t.toNat := by
    refine cnt_mode hd (fun _ _ => hx _ _) ρ s (fun w i a v => ?_) x (fun y h => absurd h (hx' y)) w
    show Cnt e ((if _ then _ else _ : F.W → _) v) _
    split
    · unfold World.finalCall
      split
      · split
        exacts [hx _ _, trivial]
      · trivial
    · exact cnt_real he ρ _ w i a v
  cases x with
  | base y => exact .ite (.map _ (.call (by rw [hb]; exact le_rfl))) trivial
  | start j t =>
    refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) le_rfl) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | audit => trivial
  | look => trivial
  | coin => exact .ite trivial (mode _ _ nofun)
  | pass c v => exact mode Engine.Shared.noStr (.pass c v) nofun
  | reply c r h o => exact mode Engine.Shared.noStr (.reply c r h o) nofun
end
variable {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ}
end MoulinUnaided.JoinedReal
