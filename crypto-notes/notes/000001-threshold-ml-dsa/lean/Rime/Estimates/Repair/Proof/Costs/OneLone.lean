import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTac
import Rime.Estimates.Repair.Proof.OverTerms
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem leaves_fmap {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by
  rw [← bind_pure_comp]; exact leaves_bind h fun a ha => ha
theorem lone_weaken {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  rw [← bind_pure p]; exact leaves_bind h fun a ha => i a ha
def Lone (s : Up T) : Prop := (∀ z ∈ s.signers, z.isRight) ∧ ∀ n, s.insts[n]?.map (·.1) = some G.W.h → s.mine = some n
theorem lone_keep {s : Up T} (h : Lone s) {β : Type} {f : Unit → W T β} {P : β → Prop} :
    Gives P (keep (∃ n, s.insts[n]?.map (·.1) = some G.W.h ∧ s.mine ≠ some n) >>= f) := by
  rw [keep, if_neg fun ⟨n, u, v⟩ => v (h.2 n u)]
  exact gives_bind (P := fun _ => False) (fun _ _ e => nomatch e) fun _ u => u.elim
theorem lone_recover {s : Up T} (h : Lone s) (p i r) : Gives (fun s' => Lone s' ∧ s'.insts = s.insts) (Still.Keygen.recover p i s r) := by
  refine gives_any fun b => gives_any fun o => ?_
  cases o
  · exact lone_keep h
  · exact gives_pure ⟨⟨fun z e => (List.mem_append.1 e).elim (h.1 z) fun e => by rw [List.mem_singleton.1 e]; rfl, h.2⟩, rfl⟩
theorem lone_adopt {s : Up T} (h : Lone s) (p i r) (l : List (Still.Offer G)) :
    Gives (fun y => Lone y.2 ∧ y.2.insts = s.insts) (Still.Keygen.adopt p i s r l) := by
  refine gives_any fun b => gives_any fun o => ?_
  cases o
  · exact lone_keep h
  · refine gives_any fun ok => gives_pure ⟨⟨fun z e => (List.mem_append.1 e).elim (h.1 z) fun e => ?_, h.2⟩, rfl⟩
    split at e
    · rw [List.mem_singleton.1 e]; rfl
    · cases e
theorem lone_serve (hR : G.W.qG ≤ 1) (x : Still.Call T) (hx : ∀ i, x ≠ .start i) (hy : ∀ m r, x ≠ .step m r) {s : Up T} (h : Lone s) :
    Leaves (fun y => Lone y.2 ∧ y.2.insts = s.insts) (serve C' ld 0 x s) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => ⟨h, rfl⟩
  | name p => exact ⟨by split <;> exact ⟨h.1, h.2⟩, by split <;> rfl⟩
  | start i => exact absurd rfl (hx i)
  | step m r => exact absurd rfl (hy m r)
  | recover i r =>
    rw [serve]; split
    · split_ifs
      · refine leaves_bind (lone_recover h _ i r) fun y u => leaves_map _ fun _ => ?_
        cases y
        · exact ⟨h, rfl⟩
        · exact u _ rfl
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
  | request n l y =>
    rw [serve]; split
    · rename_i g a e; cases h.1 _ (List.mem_of_getElem? e)
    · exact leaves_map _ fun _ => ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
  | away i y =>
    rw [serve]; split_ifs
    · exact leaves_map _ fun _ => ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
  | spare n o q => exact ⟨h, rfl⟩
  | adopt r q l =>
    rw [serve]; split
    · split
      · refine leaves_fmap (lone_weaken (lone_adopt h _ q r l) fun o u => ?_)
        cases o
        · exact ⟨h, rfl⟩
        · exact u _ rfl
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
end Rime.Estimates.Repair.Costs
