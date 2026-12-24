import Moulin.Proof.Majority.Link.RingDraw
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Whole.Committees.ToldMarkRingServe
import MoulinUnaided.Proof.Whole.Flat.MarkRingCarry
import MoulinUnaided.Proof.Whole.Flat.MarkRingTies
import MoulinUnaided.Whole.PairwiseAgree
open Common.Hop MoulinUnaided.Whole.DigestLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Ring
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.DigestLayer.Handed.Ring (eye host_safe)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends.Ring (read)
open MoulinUnaided.Whole.DigestLayer.Lines.Ring (gates_join)
open MoulinUnaided.Whole.Real.Carry (of_host of_last of_first)
open MoulinUnaided.Whole.Committees.Ring (tied)
open Common.Hop (raise)
open Common (Nothing)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} {l : Places} {k : Kit G} {last : α → State G → X Bool}

def Safe (t : (game l k last).σ) : Prop := (eye (Λ := (family l k last).Λ) k.A (family l k last).Y k.nb
  (family l k last).route (family l k last).S (fun _ => view last) fun _ => Committees.Ring.tied last ∅).Safe t.2.2.1 (Lines.Ends.Ring.read t.2.2.2)
theorem safe_first (y) (h : Can (game l k last).ν (raise ((game l k last).first ())) y) : Safe y.2 := by
  obtain ⟨d, e⟩ := of_first h
  rw [e]
  refine .inr ⟨⟨⟨rfl, fun x => ⟨?_, sound_empty, nofun, rfl, nofun, nofun⟩, fun _ => nofun, fun ⟨_, _, _, _, ⟨_, h, _⟩, _⟩ => nomatch h⟩,
    fun _ => nofun⟩,
    rfl, nofun, fun _ _ => Iff.intro nofun fun ⟨_, _, h, _⟩ => (nomatch h), fun _ _ _ _ h => (nomatch h.1), nofun, fun _ _ _ => rfl, rfl⟩
  rintro (h | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩)
  exacts [h .nil, (nomatch h), (nomatch h), (nomatch h)]
theorem safe_last (a t b) (hs : Safe t) (hp : Apart t) (h : Can (game l k last).ν (raise ((game l k last).last a t)) b) :
    b = true := by
  obtain ⟨_, h1, rfl⟩ := of_last h
  obtain ⟨_, -, rfl⟩ := (raise_map _ _ ▸ h1).map
  obtain (hl | hl) | ⟨hg, hi⟩ := hs
  · exact Bool.or_eq_true_iff.2 (.inr hl)
  · exact Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inr (decide_eq_true hl))))
  obtain ⟨x, hx, hn⟩ := hp
  have hg := (hg.1.2.good 0).2.2.2
  obtain ⟨u, hu, ht⟩ := hg.named x hx
  have e := congrArg (·[x.2.run]?) hg.same
  simp only [List.getElem?_map, show _ = some u from hu, Option.map_some, ht] at e
  obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 e.symm
  have := hi.records _ _ ((gates_join 0 _ x.2.run).trans (congrArg (Option.map _) h1))
  rw [Lines.apart_new, Moulin.Engine.Task.new, h2,
    show Lines.wide (n := 0) 0 x.2.run = x.2.run from Nat.mul_one _] at this
  exact (hn this).elim
variable (ok : G.Ok)
include ok
theorem safe_host (x t y) (hs : Safe t) (h : Can (game l k last).ν (raise ((game l k last).host x t)) y) : Safe y.2 := by
  choose Good Has hL using line l k last
  obtain e | ⟨_, _, x', r, hr, e⟩ := of_host h <;> rw [Safe, e]
  · exact hs
  exact host_safe (Λ := (family l k last).Λ) ((serves G).2.2.2 ok) (fun x => (hL x).law) (fun x => (hL x).rings) x' _ r hs hr

omit ok
theorem rings : Rings := fun G α ι L l k last d g A ok _ => by
  have e (M : Layer _ _ α Unit (fun _ : Draws.Draw ι L => ℕ) Bool) :
      Game.chance ((M.comp (Draws.number ι L)).comp (Draws.keying g ι true)) A =
        Game.chance ((Draws.number ι L).comp (Draws.keying g ι true)) (M.run A) := by
    simp only [Game.chance, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]
  rw [ringed, Draws.Marking.seeded, e, e]
  exact d.adds (safe_host ok) safe_last safe_first _ A
end MoulinUnaided.Whole.Real.Ring
