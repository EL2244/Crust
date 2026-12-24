import Rime.Mldsa87.Proof.HashBytes.WideRow
import Rime.Mldsa87.Proof.Identity.Row
import Rime.Mldsa87.Statement.IdentityClaims
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Tool Rime.Mldsa87.Identity
theorem leads_rec {G : Setting} (T : Signer G) (j : ℕ) :
    ShapedAbove (Whole.toRec T) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 0 1 j False := by
  have s (c : Call T ⊕ _root_.Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
      (Whole.toRec T).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ⟨_, _, Wide.rec_reads T, s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩
theorem rows : Rows := fun G T C' ld w i d fit => by
  have r {j} (hj : 1 ≤ j) := (Shaped.comp' tools lasts hj (leads_rec T j) (made_forger fit i d hj)).mono (w' := 2 * work G w)
    (fits' := fun _ => True) (by simp) fun _ _ => trivial
  refine ⟨(r le_rfl).solver' tools lasts (fun A => ?_) rfl False.elim False.elim, fun C whole => ⟨
    Wide.behind C whole tools lasts ((Shaped.comp' tools lasts (j := 2) one_le_two (Wide.leads_mat T 2)
      (made_forger fit i d one_le_two)).mono (by simp; omega) fun _ _ => trivial) (fun A => ?_) rfl,
    Wide.behind C whole tools lasts ((Shaped.comp' tools lasts (j := 2) one_le_two (Wide.leads_mat T 2)
      (r one_le_two)).mono (by simp; omega) fun _ _ => trivial) (fun A => ?_) rfl⟩⟩
  all_goals simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
end Rime.Mldsa87.MaskedForm.Model.Identity
