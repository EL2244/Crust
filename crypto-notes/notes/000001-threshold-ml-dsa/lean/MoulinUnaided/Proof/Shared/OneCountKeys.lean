import MoulinUnaided.Proof.Shared.GrantCountUpperKeys
import MoulinUnaided.Proof.Shared.OneGrantKeys
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common
noncomputable section
open Classical
open Moulin.Proof.Taken
open List (Sublist)
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
variable {G : Moulin.Engine.Setup} {T : Kinds} {α E I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem} {nb : ℕ}
theorem noted_plain {f : Public N → Prf G T} {up : B.Q → List E} {note : Q₀ → List E} {P : α → List E → Prop} {A}
    (free : ∀ q, B.free q → note q = []) (aim : ∀ x μ, Grant.Coins (note · = []) (B.aim x μ))
    (go : ∀ x v μ, Grant.Single (note · = []) (fun q => Sublist (note q) (up x)) (B.go x v μ))
    (down : ∀ a m o, P a m → Sublist o m → P a o) (hA : Grant.Noted (Sum.elim (Up.notes up) fun _ : Site => []) P A) :
    Grant.Noted (Sum.elim note fun _ : Site => []) P ((plain K nb f B).run A) := by
  refine hA.thins _ id (fun _ => .pure _) (fun c s => ?_) (fun _ _ => rfl) down
  have code {γ : Type} {l : List E} (p : Code γ) : Grant.Asks (Grant.Among (Sum.elim note fun _ : Site => []) l)
      (p.via fun z => (Common.call (Sum.inl (Sum.inr z)) :
        Prog ((Q₀ ⊕ Site) ⊕ Ora N T) (Two (Two R₀ Val) Ora.Reply) _)) :=
    .via (.all (S := fun _ => True) (fun _ => trivial) _) fun _ _ => .call (List.nil_sublist _)
  rcases c with c | z
  swap
  · exact Grant.Once.map (Grant.Once.call (List.nil_sublist _))
  refine .ite (fun _ => .pure _) fun _ => .late (code _) fun K' => ?_
  refine .map (Grant.Once.serve (single_layer c _) (fun y w hy => ?_) (fun y w hy => ?_) _)
  · cases y with
    | aim x => exact .map (Grant.Asks.via (aim x _) fun q e => .call (List.sublist_nil.2 e))
    | go => exact hy.elim
    | ora q => exact .map (.call (List.sublist_nil.2 (free q hy)))
    | logged | sealed | refit => exact .pure _
    | svc y =>
      refine .map (Grant.Asks.via (.all (S := fun _ => True) (fun _ => trivial) _) fun z _ => ?_)
      cases z
      exacts [code _, .call trivial, .call trivial]
  · cases y with
    | go =>
      obtain ⟨e, rfl⟩ := hy
      exact .map (Grant.Once.via (go ..) (fun q e => .call (List.sublist_nil.2 e)) fun q e => .call e)
    | aim x => exact Grant.Asks.once (.map (Grant.Asks.via (aim x _) fun q e => .call (List.sublist_nil.2 e)))
    | ora q => exact Grant.Asks.once (.map (.call (List.sublist_nil.2 (free q hy))))
    | logged | sealed | refit => exact Grant.Asks.once (.pure _)
    | svc y =>
      refine Grant.Asks.once (.map (Grant.Asks.via (.all (S := fun _ => True) (fun _ => trivial) _) fun z _ => ?_))
      cases z
      exacts [code _, .call trivial, .call trivial]
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode

namespace Moulin.Proof.Taken.Grant
variable {I Q E α : Type} {R : Q → Type} {fine : Q → Prop}
theorem noted_narrow {note : Q → List E} {ask read} (quiet : ∀ rho, note (ask rho) = []) {P : α → List E → Prop}
    (down : ∀ a m o, P a m → Sublist o m → P a o) {A} (hA : Noted (wideNotes note) P A) :
    Noted note P ((ExpandA.narrow I R α fine ask read).run A) := by
  refine hA.thins _ id (fun _ => .pure _) (fun c s => ?_) (fun _ _ => rfl) down
  cases c
  · exact .inr ⟨(List.sublist_nil.2 (quiet _) :), fun _ => ⟨trivial, fun _ => trivial⟩⟩
  · exact .inr ⟨List.Sublist.refl _, fun _ => trivial⟩
end Moulin.Proof.Taken.Grant
