import Moulin.JLine
import SpongeJoin.JFace
/-! What depends on ML-KEM or on the pad in Moulin/JLine, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {U : Setup} {o : Ops} {P Q : SP} {e : Entry} {inp msg : Bytes} {x : Nxt}

theorem logged_stuck (hI : SInv U P) (h : Stuck P) (l : List Call) : logged U o P l = [] := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [logged, stuck_call hI h]; exact ih
theorem logged_sub (hI : SInv U P) (l : List Call) (hl : Loud U o P l) : logged U o P l ⊆ plog o U (pub P) l := by
  induction l generalizing P with
  | nil => exact List.Subset.refl _
  | cons c l ih =>
    by_cases hS : Stuck P
    · rw [logged_stuck hI hS]; exact List.nil_subset _
    have hQ := sinv_call (o := o) hI c.e c.inp c.msg
    rw [logged, plog]
    rcases three (o := o) hI hS c.e c.inp c.msg with ⟨a, z⟩ | ⟨x, a, n, d | g⟩
    · have k := ih hQ hl.2
      rw [a.resolve_right fun y => z.idle y hl.1, logOf_same z]
      obtain ⟨_, z, -⟩ := z
      rw [z] at k ⊢; exact k
    · rw [logOf_dies d, logged_stuck hQ d.stuck]; exact List.nil_subset _
    · rw [a]
      dsimp only
      rw [logOf_goes g]
      split
      · next t => rw [logged_stuck hQ (.inl (g.dead.trans (decide_eq_true t)))]; exact List.Subset.refl _
      · exact List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ (g.pub ▸ ih hQ hl.2)⟩
theorem line (hP : SInv U P) (hQ : SInv U Q) (h : pubOf P = pubOf Q) (_ : P.rid = none) {l l' : List Call} (hl : l <+: l')
    (lp : Loud U o P l) (lq : Loud U o Q l') : Line U (logged U o P l ++ logged U o Q l') := by
  obtain ⟨t, rfl⟩ := hl
  have s : logged U o P l ++ logged U o Q (l ++ t) ⊆ plog o U (pub Q) (l ++ t) :=
    List.append_subset.2 ⟨fun v m => plog_mono l t (pub_iff.1 h ▸ logged_sub hP l lp m), logged_sub hQ _ lq⟩
  have a := line_plog (o := o) (pinv hQ) (l ++ t)
  exact ⟨fun _ _ _ _ _ _ _ _ _ x y => a.1 _ _ _ _ _ _ _ _ _ (s x) (s y), fun _ _ _ _ _ _ _ x y => a.2.1 _ _ _ _ _ _ _ (s x) (s y),
    fun _ _ _ _ _ _ _ x y => a.2.2 _ _ _ _ _ _ _ (s x) (s y)⟩
end Threshold.Moulin.Ora
