import Rime.BoundSessions.Proof.Bound.RowKey
import Rime.BoundSessions.Proof.HashBytes.Lift
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit made_signer)
export Common.Hop (Shaped Shaped.comp' Shaped.mono)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (weight)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
theorem forger (tl : Tools) (ls : Lasts) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) : Forger T w := fun i => by
  obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
  obtain ⟨ans, r⟩ := (shape G T).2
  have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) : (toRec T).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  refine ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨ans, _, r, s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩ ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩
      (made_signer G.W.identity i 1)).mono (w' := work G w) (fits' := fun _ => True) (by simp) fun _ _ => trivial)).mono (by simp)
    fun _ _ => trivial).solver' tl ls (fun A => by rw [tl.composes, tl.composes]) rfl False.elim False.elim
theorem behind (tl : Tools) (ls : Lasts) : Behind := fun G T C whole _ _ _ _ _ L o data ans c fits Inv w r s f => by
  have t (m : Call T ⊕ Bytes → Bool) (n) (e : ∀ x : Call T, ¬ x.isOra → (m (.inl x)).toNat ≤ n) :
      (toTyped C whole).Steps Ask.isOra m (fun _ => True) n := ⟨fun _ => trivial, fun x s o _ => by
    rcases x with _ | ⟨x, ok⟩
    · exact (o rfl).elim
    · exact ⟨e x fun h => o ((point_ora C (.send x ok)).symm.trans h), fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ((Shaped.comp' tl ls (Nat.le_add_left 1 _) (j := weight whole (c 1) + 1) (adds := False) (fits := fun _ => True) ⟨_, _, typed_reads C whole,
    t _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], t _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
    ⟨ans, Inv, r, s, f, False.elim⟩).elim fun a ⟨I, h⟩ => Shaped.mono (j := weight whole (c 1)) (fits := fun d : Unit × _ => True ∧ fits d.2) ⟨a, I, h.1, h.2.1, h.2.2.1, False.elim⟩
      (by simp) fun _ h => h.2).solver' tl ls (fun A => by rw [tl.composes]) rfl False.elim False.elim
end Rime.BoundSessions.Whole
