import Moulin.Proof.Majority.Grant.CountUpperBase
import MoulinUnaided.Proof.Shared.GrantUpperKeys
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical
open Moulin.Proof.Taken
open List (Sublist)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α E I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem} {nb : ℕ}
  {text : Bool} {pk : Host N → Bytes} {tab : Slot N → Bytes}

def Calm : Low B N → Prop | .go .. => False | .ora q => B.free q | _ => True
theorem calm_adds (x a e u r done) : Grant.Coins (Calm (B := B)) (adds K text tab x a e u r done) := by
  unfold adds
  repeat' first
    | with_reducible refine Grant.Coins.family fun _ => ?_ | (show Grant.Coins _ (pairs ..); unfold pairs)
    | with_reducible refine Grant.Coins.map ?_ | with_reducible refine Grant.Coins.bind ?_ fun _ => ?_
    | with_reducible refine Grant.Coins.ite (fun _ => ?_) fun _ => ?_ | exact Grant.Coins.pure _ | exact Grant.Coins.call trivial | split
theorem single_layer (c : Up B N) (u : Notes N T) : Grant.Single Calm (Fine c) (layer K nb text pk tab c u) := by
  cases c
  case ora => exact .ite (fun h => .map (.call h)) fun _ => .pure _
  case go =>
    refine .late (.call trivial) fun a => ?_
    simp only [moves]
    repeat' first
      | ((with_reducible refine Grant.Single.now ?_ fun _ => ?_); exact ⟨_, rfl⟩) | with_reducible refine Grant.Single.late ?_ fun _ => ?_
      | with_reducible refine Grant.Single.ite (fun _ => ?_) fun _ => ?_ | with_reducible refine Grant.Single.map ?_
      | with_reducible exact Grant.Single.pure _ | exact Grant.Single.call ⟨_, rfl⟩
      | with_reducible exact calm_adds ..
      | with_reducible refine Grant.Coins.allM (fun _ => ?_) _ | with_reducible refine Grant.Coins.family fun _ => ?_
      | (show Grant.Coins _ (pairs ..); unfold pairs) | with_reducible refine Grant.Coins.map ?_
      | with_reducible refine Grant.Coins.bind ?_ fun _ => ?_ | with_reducible refine Grant.Coins.ite (fun _ => ?_) fun _ => ?_
      | exact Grant.Coins.pure _ | exact Grant.Coins.call trivial | split
  case key | seat => exact .map (.call trivial)
  case outside => exact .ite (fun _ => .map (.call trivial)) fun _ => .pure _
  case aside => exact .ite (fun _ => .late (.call trivial) fun _ => .map (.call trivial)) fun _ => .pure _
theorem noted_plain {f : Public N → Prf G T} {up : B.Q → List E} {note : Q₀ → List E} {P : α → List E → Prop} {A}
    (free : ∀ q, B.free q → note q = []) (aim : ∀ x μ, Grant.Coins (note · = []) (B.aim x μ))
    (go : ∀ x v μ, Grant.Single (note · = []) (fun q => Sublist (note q) (up x)) (B.go x v μ))
    (down : ∀ a m o, P a m → Sublist o m → P a o) (hA : Grant.Noted (Up.notes up) P A) :
    Grant.Noted note P ((plain N K nb f B).run A) := by
  refine hA.thins _ id (fun _ => .pure _) (fun c s => ?_) (fun _ _ => rfl) down
  rw [plain_host]
  have calm (y : Low B N) (w) (hy : Calm y) : Grant.Asks (Grant.Among note []) (idle K f s.1 y w) := by
    cases y with
    | aim x => exact .map (Grant.Asks.via (aim x _) fun q e => .call (List.sublist_nil.2 e))
    | go => exact hy.elim
    | ora q => exact .map (.call (List.sublist_nil.2 (free q hy)))
    | logged | sealed | refit => exact .pure _
    | svc y =>
      refine .map (Grant.Asks.via (.all (S := fun _ => True) (fun _ => trivial) _) fun z _ => ?_)
      cases z
      exacts [.pure _, .call trivial, .call trivial]
  refine .map (Grant.Once.serve (single_layer c _) calm (fun y w hy => ?_) _)
  cases y
  case go =>
    obtain ⟨e, rfl⟩ := hy
    exact .map (Grant.Once.via (go ..) (fun q e => .call (List.sublist_nil.2 e)) fun q e => .call e)
  all_goals exact Grant.Asks.once (calm _ w (by exact hy))
end MoulinUnaided.Whole.Pairwise.OnHosts
