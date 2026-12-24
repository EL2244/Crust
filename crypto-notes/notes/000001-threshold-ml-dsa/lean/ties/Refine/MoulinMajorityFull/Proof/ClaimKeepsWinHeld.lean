import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Approvals.JoinCount
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals.Join (d_bind)
variable {G : Setup} {β γ : Type}

def HSame (a b : Hosts G) : Prop := ({ a with seen := [] } : Hosts G) = { b with seen := [] }
theorem HSame.refl (a : Hosts G) : HSame a a := rfl
theorem HSame.trans {a b c : Hosts G} (h : HSame a b) (h' : HSame b c) : HSame a c := Eq.trans h h'
def SeenOnly (p : D G β) : Prop := ∀ s, Leaves (fun r => HSame r.2 s) (p s)
theorem leaves_bind {Q α δ : Type} {R : Q → Type} {P : α → Prop} {P' : δ → Prop} {p : Prog Q R α} {f : α → Prog Q R δ}
    (h : Leaves P p) (u : ∀ x, P x → Leaves P' (f x)) : Leaves P' (p.bind f) := by
  induction p with
  | ret x => exact u x h
  | draw q g ih => exact fun y => ih y (h y)
  | ask x g ih => exact fun y => ih y (h y)
theorem leaves_mono {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret x => exact i x h
  | draw q g ih => exact fun y => ih y (h y)
  | ask x g ih => exact fun y => ih y (h y)
theorem so_pure (x : β) : SeenOnly (pure x : D G β) := fun s => HSame.refl s
theorem so_fail : SeenOnly (failure : D G β) := fun s => HSame.refl s
theorem so_pass (x : ByteMove G) (f : x.Reply → Option β) : SeenOnly (Approvals.pass x f) := fun s _ => HSame.refl s
theorem so_ora (z : Box.Ora) : SeenOnly (ora z : D G _) := so_pass _ _
theorem so_hashed (w : String) (y : List Bytes) : SeenOnly (hashed w y : D G _) := fun s _ => rfl
theorem so_hashed' {w : String} {y : List Bytes} : SeenOnly (hashed w y : D G _) := so_hashed w y
theorem so_need (P : Prop) : SeenOnly (Approvals.need P : D G Unit) := by
  unfold Approvals.need; split_ifs; exacts [so_pure _, so_fail]
theorem so_bind {p : D G β} {f : β → D G γ} (hp : SeenOnly p) (hf : ∀ x, SeenOnly (f x)) : SeenOnly (p >>= f) := fun s => by
  rw [d_bind]
  refine leaves_bind (hp s) fun r hr => ?_
  rcases r with ⟨_ | x, s'⟩
  · exact hr
  · exact leaves_mono (hf x s') fun _ h => h.trans hr
theorem so_map {p : D G β} (f : β → γ) (h : SeenOnly p) : SeenOnly (f <$> p) := so_bind (f := fun x => pure (f x)) h fun _ => so_pure _
theorem so_ite {P : Prop} [Decidable P] {p q : D G β} (h : SeenOnly p) (h' : SeenOnly q) : SeenOnly (if P then p else q) := by
  split_ifs <;> assumption
theorem so_holding (r : Report) : SeenOnly (holding r : D G _) := so_map _ (so_hashed _ _)
theorem so_key (r : Report) : SeenOnly (r.keyHash : D G _) := by
  unfold Report.keyHash
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact so_pure _ | with_reducible_and_instances exact so_fail
    | with_reducible_and_instances exact so_hashed _ _ | with_reducible_and_instances exact so_pass _ _
    | with_reducible_and_instances refine so_bind so_hashed' fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_ora _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pass _ _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pure _) fun _ => ?_
    | with_reducible_and_instances refine so_bind so_fail fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_need _) fun _ => ?_

    | with_reducible_and_instances refine so_ite ?_ ?_
    | with_reducible_and_instances refine so_bind ?_ fun _ => ?_ | split | dsimp only)
theorem so_verify (pk m σ) : SeenOnly (verify (fun y => (ora (.h y) : D G _)) pk m σ) := by
  unfold verify recompute digest
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact so_pure _ | with_reducible_and_instances exact so_fail
    | with_reducible_and_instances exact so_hashed _ _ | with_reducible_and_instances exact so_pass _ _
    | with_reducible_and_instances refine so_bind so_hashed' fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_ora _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pass _ _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pure _) fun _ => ?_
    | with_reducible_and_instances refine so_bind so_fail fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_need _) fun _ => ?_

    | with_reducible_and_instances refine so_ite ?_ ?_
    | with_reducible_and_instances refine so_bind ?_ fun _ => ?_ | split | dsimp only)
theorem so_cert (f : File) : SeenOnly (certified f : D G _) := by
  unfold certified
  repeat' (first
    | exact fun (_ : Hosts G) => rfl | with_reducible_and_instances exact so_pure _ | with_reducible_and_instances exact so_fail
    | with_reducible_and_instances exact so_hashed _ _ | with_reducible_and_instances exact so_pass _ _
    | with_reducible_and_instances refine so_bind so_hashed' fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_ora _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pass _ _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_pure _) fun _ => ?_
    | with_reducible_and_instances refine so_bind so_fail fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_need _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_holding _) fun _ => ?_
    | with_reducible_and_instances refine so_bind (so_verify _ _ _) fun _ => ?_
    | with_reducible_and_instances refine so_ite ?_ ?_
    | with_reducible_and_instances refine so_bind ?_ fun _ => ?_ | split | dsimp only)
theorem so_tested (o : Aim) : SeenOnly (tested o : D G _) := by
  rcases o with w | o | o
  · exact so_pure _
  · exact so_bind (so_cert _) fun _ => so_bind (so_holding _) fun _ => so_pure _
  · exact so_bind (so_cert _) fun _ => so_bind (so_key _) fun _ => so_bind (so_key _) fun _ => so_bind (so_holding _) fun _ => so_pure _
end Refine.MoulinMajorityFull
