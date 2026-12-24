import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.PackedShow
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem fine_congr {m : Prog} {pts pts' : Bool → ℕ → Moulin.Fp} (h : m.Fine pts)
    (e : ∀ b k, k < m.dealt b → pts b k = pts' b k) : m.Fine pts' := by
  refine ⟨h.one, fun w hw => ⟨(h.dealt w hw).1, fun ys => ?_⟩, h.taken, h.unused, h.claims, h.shown, h.bare⟩
  rw [(h.dealt w hw).2 ys]
  unfold Prog.dealtVal
  split_ifs with h1 h2
  · exact e false w h1
  · exact e true _ (by omega)
  · rfl

theorem place_three_le (b : Bool) {n : ℕ} (h3 : 3 ≤ n) : (count t b).1 ≤ place t b n := by
  have e : place t b 3 = (count t b).1 + gives t b 0 + gives t b 1 := by
    simp [place, Finset.sum_range_succ, gives]
  have hm : place t b 3 ≤ place t b n :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h3)
  omega

theorem lastFirst_lt {cnt first j : ℕ} (hf : first ≤ cnt) (hj : j < cnt) : lastFirst cnt first j < cnt := by
  unfold lastFirst; split_ifs <;> omega

theorem fineW_agree {m : Prog} {V V' : Dealt} {n : ℕ} (h : m.Fine (ptsW t V)) (hV : Agrees t n V V') (h3 : 3 ≤ n)
    (hd : m.dealt false = (count t false).1) (hr : rest t false ≤ (count t false).1) : m.Fine (ptsW t V') := by
  refine fine_congr h fun b k hk => ?_
  cases b
  · simp only [ptsW, Bool.false_eq_true, if_false]
    rw [hd] at hk
    have := lastFirst_lt hr hk
    have := place_three_le (t := t) false h3
    exact (hV false _ (by omega)).symm
  · simp [ptsW]

theorem fineS_agree {m : Prog} {V V' : Dealt} {n : ℕ} (h : m.Fine (ptsS t V)) (hV : Agrees t n V V') (h3 : 3 ≤ n)
    (hd : m.dealt true = (count t true).1) (hr : rest t true ≤ (count t true).1) : m.Fine (ptsS t V') := by
  refine fine_congr h fun b k hk => ?_
  cases b
  · simp [ptsS]
  · simp only [ptsS, if_true]
    rw [hd] at hk
    have := lastFirst_lt hr hk
    have := place_three_le (t := t) true h3
    exact (hV true _ (by omega)).symm

theorem gives_le (ht : Ok t) (r : Broadcast G) (b : Bool) {e : ℕ} (h3 : 3 ≤ e) (h11 : e ≤ 11) :
    gives t b e ≤ (t.slots + 2) * openedIn t e := by
  have hs := sides_round ht r h3 h11
  have hl := hs.2
  cases b
  · have e0 : sideSum t.slots 0 (opensIn t r e) = gives t false e := by
      have := congrArg (·[0]?) hs.1; simpa using this
    rw [← e0, ← hl]; exact sideSum_le _ _ _
  · have e1 : sideSum t.slots 1 (opensIn t r e) = gives t true e := by
      have := congrArg (·[1]?) hs.1; simpa using this
    rw [← e1, ← hl]; exact sideSum_le _ _ _

theorem place_succ (b : Bool) (e : ℕ) : place t b (e + 1) = place t b e + gives t b e := by
  simp [place, Finset.sum_range_succ]

theorem placesTo_succ' {e : ℕ} (h3 : 3 ≤ e) : placesTo t (e + 1) = placesTo t e + openedIn t e := by
  unfold placesTo; rw [Finset.sum_Ico_succ_top h3]

theorem place_diff_le (ht : Ok t) (r : Broadcast G) (b : Bool) {n : ℕ} (h3 : 3 ≤ n) (h12 : n ≤ 12) :
    place t b n - place t b 3 ≤ (t.slots + 2) * placesTo t n := by
  induction n, h3 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have := ih (by omega)
    rw [place_succ, placesTo_succ' hm, Nat.mul_add]
    have h3' : place t b 3 ≤ place t b m := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hm)
    have := gives_le ht r b hm (by omega)
    omega
end Refine.MoulinMajorityFull.Packed
