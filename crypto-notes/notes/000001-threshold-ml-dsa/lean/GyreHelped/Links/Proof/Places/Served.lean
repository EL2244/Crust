import GyreHelped.Links.Proof.Places.Tools
import GyreHelped.Engine.Proof.Leaves
/-! # The play with peeks is the play of the lifted adversary, with streams cut -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Lazy (bind_congr_leaves)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- The calls of the play with peeks, as calls of the parties' code: streams are cut, and a peek calls the whole stream. -/
def expand : (x : Call p L κ ⊕ Peek p L κ) → Code p L κ (Two Call.Reply (fun _ => Fq) x)
  | .inl c => cutUse c
  | .inr x => (fun v => (ofRaw x.1.1).get x.1.2 v x.2) <$> links (.raw x.1.1)
theorem neat_empty : Neat (State.empty : State p L) := ⟨nofun, nofun⟩
variable (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
  (sees : Role p → Prop) (𝒜 : Adversary p L κ) (keys : Party p → κ.EK)
include hp hs
theorem lifted_neat (hN : PartiesNeat) (x : Ask p L κ) (s : State p L) (h : Neat s) :
    Leaves (fun r => Neat r.2) ((lifted x).serve (answerWith sees cap.n H E sl) s) := by
  rcases x with mv | x
  · simp only [lifted, serve_call]
    exact hN p L sl κ sees cap.n H E _ s hp hs h
  · simp only [lifted, serve_map, serve_call]
    exact leaves_map _ (hN p L sl κ sees cap.n H E (.raw x.1.1) s hp hs h)
theorem served_cut (hC : PartiesCut) (hN : PartiesNeat) :
    (fun r => (r.1, cutParties r.2)) <$> ((lift 𝒜 keys).serve (answerWith sees cap.n H E sl) .empty).via cutSignal =
      (served cap H E sl sees 𝒜 keys).via expand := by
  unfold lift served
  rw [serve_via, via_serve, via_serve]
  refine serve_abs_on cutParties (I := Neat) (fun x s h => ?_) (fun x s h => Engine.leaves_via (lifted_neat cap H E sl hp hs sees hN x s h) _)
    (𝒜 keys) neat_empty
  rcases x with mv | x
  · simp only [lifted, serve_call, parties, via_via, via_call]
    exact hC p L sl κ sees cap.n H E mv.1 s hp hs mv.2 h
  · simp only [lifted, serve_map, serve_call, parties, via_map, via_call, answerWith, links, cutSignal, expand, Functor.map_map]
end GyreHelped.Links.Places
