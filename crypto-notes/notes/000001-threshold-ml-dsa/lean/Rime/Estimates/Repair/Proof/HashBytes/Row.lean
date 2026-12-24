import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.RowKey
import Rime.Estimates.Repair.Proof.HashBytes.Lift
import Rime.Estimates.Repair.Proof.HashBytes.RowOpen
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
open Classical Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Keygen
open Rime.Estimates.Bound (Made)
theorem made_forger (tl : Tools) (ls : Lasts) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (i) {j : ℕ}
    (hj : 1 ≤ j) {ok : Clause} : Made ((toRec T).comp (((Moves.moves 0 T).comp (toEufOpen T)).comp (toSigner G.W.identity i)))
      Call.isOra (fun _ => false) (fun _ => ((), (), ())) (fun _ => True) (fun _ => 1) (2 * work G w) j False ok := by
  obtain ⟨a, b, d⟩ := openShape tl G T C' ld w h
  obtain ⟨ans, r⟩ := (shape G T).2
  have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) : (toRec T).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact (Made.comp tl ls hj (fits := fun _ => True) ⟨ans, _, r, s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o],
    s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩ ((Made.comp tl ls hj (fits := fun _ => True)
      ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i j)).mono (w' := work G w) (fits' := fun _ => True)
      (by simp) fun _ _ => trivial)).mono (by simp) fun _ _ => trivial
theorem forger (tl : Tools) (ls : Lasts) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) : Forger T w := fun i =>
  (made_forger tl ls h i le_rfl).solver tl (fun A => by rw [tl.composes, tl.composes, tl.composes]) rfl False.elim
theorem behind (tl : Tools) (ls : Lasts) : Behind := fun G T C whole _ _ _ _ _ L o data ans c fits Inv w r s f => by
  have t (m : Call T ⊕ Bytes → Bool) (n) (e : ∀ x : Call T, ¬ x.isOra → (m (.inl x)).toNat ≤ n) :
      (toTyped C whole).Steps Ask.isOra m (fun _ => True) n := ⟨fun _ => trivial, fun x s o _ => by
    rcases x with _ | ⟨x, ok⟩
    · exact (o rfl).elim
    · exact ⟨e x fun h => o ((point_ora C (.send x ok)).symm.trans h), fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ((Made.comp tl ls (Nat.le_add_left 1 _) (j := weight whole (c 1) + 1) (adds := False) (ok := fun _ _ _ => True) (fits := fun _ => True) ⟨_, _, typed_reads C whole,
    t _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], t _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
    ⟨ans, Inv, r, s, f, False.elim⟩).elim fun a ⟨I, h⟩ => Made.mono (j := weight whole (c 1)) (fits := fun d : Unit × _ => True ∧ fits d.2) ⟨a, I, h.1, h.2.1, h.2.2.1, False.elim⟩
      (by simp) fun _ h => h.2).solver tl (fun A => by rw [tl.composes]) rfl False.elim
theorem row (tl : Tools) (ls : Lasts) : Row :=
  fun _ hl _ _ _ _ f _ => forger tl ls (fitFlags hl f)
end Rime.Estimates.Repair.Whole
