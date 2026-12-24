import Faest.Proof.SanityWin
import Faest.Proof.TreeAnc
import Faest.Spec.Instances
/-! The all-zero challenge is admissible. -/
namespace Faest
namespace Ctx

private def ancList : Nat → Nat → List Nat
  | 0, b => [b]
  | f + 1, b => b :: ancList f ((b - 1) / 2)

private theorem mem_ancList {a : Nat} (f b : Nat) (hb : b < 2 ^ f) (h : isAnc a b = true) :
    a ∈ ancList f b := by
  induction f generalizing b with
  | zero => have := isAnc_le h; simp [ancList]; omega
  | succ f ih =>
    rcases (isAnc_iff a b).1 h with rfl | ⟨_, h'⟩
    · simp [ancList]
    · exact List.mem_cons_of_mem _ (ih _ (by rw [Nat.pow_succ] at hb; omega) h')

private theorem length_le_of_subset {l s : List Nat} (hl : l.Nodup) (h : ∀ a ∈ l, a ∈ s) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have ha := h a (by simp)
    have := ih (s := s.erase a) h2 fun b hb =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 hb)).2 (h b (by simp [hb]))
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    simp; omega

private def cover (P : Params) : List Nat :=
  ((List.range P.tau).flatMap fun i => ancList 18 (P.pos i 0)).eraseDups

private def check (P : Params) : Bool :=
  (List.range P.tau).all (fun i => P.pos i 0 < 2 ^ 18) && (cover P).length + 1 ≤ P.Topen + 2 * P.tau

private theorem admissible_zero_of {C : Ctx} (h : check C.P = true) : C.admissible 0 = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  simp only [admissible, grindOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp, Nat.le_trans (Nat.succ_le_succ ?_) h.2⟩
  rw [List.countP_eq_length_filter]
  refine length_le_of_subset (List.nodup_range.filter _) fun a ha => ?_
  obtain ⟨i, hi, hα⟩ := (hidden_iff _ a).1 (List.mem_filter.1 ha).2
  rw [show (0 : C.Key).setWidth C.P.nD = 0 by simp, idx_zero] at hα
  rw [cover, List.mem_eraseDups]
  exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, mem_ancList _ _ (h.1 i hi) hα⟩

end Ctx

theorem admissible_zero (s : ParamSet) (T b) : (faest s T b).admissible 0 = true :=
  Ctx.admissible_zero_of (by show Ctx.check s.params = true; cases s <;> decide +kernel)

end Faest
