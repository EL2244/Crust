import MoulinUnaided.Proof.Shared.RingEarly
import MoulinUnaided.Proof.Shared.RingTop
import MoulinUnaided.Proof.Whole.Channels.LateRingEarlyKeys
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Parts.Ring
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.DigestLayer (View)
open MoulinUnaided.Whole.DigestLayer.Ring (Gated host_gated)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {k : Kit G} {last : α → State G → X Bool} {Good Has}
  {view : (under last k).σ → View (eng G) (Item G)}

theorem reached_gated (ok : G.Ok) (hB : (stack k last).Lawful (under last k) Good view Has) {z} (h : Reached k last z) :
    Safe view z.1 ∧ Gated z.1.2.2.2.1.1 := by
  induction h with
  | first hr =>
    refine ⟨safe_first _ ⟨_, _, hr⟩, Can.leaves (P := fun y : _ × (game k last).σ => Gated y.2.2.2.2.1.1)
      (Pairwise.Ring.leaves_via (leaves_bind (leaves_true _) fun _ _ => ?_) _) ⟨_, _, hr⟩⟩
    change Gated _
    nofun
  | @step z x r _ hr ih =>
    have h : Can (game k last).ν (raise ((game k last).host x z.1)) r.1 := ⟨_, _, hr⟩
    refine ⟨safe_host ok hB x _ _ ih.1 h, ?_⟩
    obtain ⟨_, h⟩ := can_host h
    exact host_gated (Λ := below k last true) hB x _ _ ih.2 h
end MoulinUnaided.Whole.Parts.Ring
