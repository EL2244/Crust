import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i j : Party G}
theorem nodup_parts (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  simp only at hx hy
  split_ifs at hx hy
  have k := congrArg Subtype.val ((Option.some.inj hx).trans (h.trans (Option.some.inj hy).symm))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < G.n
  · have := congrArg ((⟨i, c⟩ : Party G) ∈ ·) k; simpa using this
  · rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem part_mem (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem led_iff (h : dealer C' = some ld) : C' ∈ dealtBy i ↔ i = ld := by simp [dealtBy, part_mem, h, eq_comm]
theorem nodup_led (i : Party G) : (dealtBy i).Nodup := (nodup_parts G).filter _
theorem mem_above : j ∈ above i ↔ i < j := by simp [above]
theorem mem_below : j ∈ below i ↔ j < i := by simp [below]
theorem nodup_above (i : Party G) : (above i).Nodup := (List.nodup_finRange _).filter _
theorem map_set [BEq α] [LawfulBEq α] {l : List α} (n : l.Nodup) {c : α} {f f' : α → β} (h : ∀ x ∈ l, x ≠ c → f' x = f x) :
    (l.map f').set (l.idxOf c) (f c) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 n
    by_cases e : a = c
    · subst e
      simp only [List.map_cons, List.idxOf_cons_self, List.set_cons_zero, List.cons.injEq, true_and]
      exact List.map_congr_left fun x hx => h x (by simp [hx]) fun k => n₁ (k ▸ hx)
    · rw [List.idxOf_cons_ne _ e, List.map_cons, List.set_cons_succ, ih n₂ fun x hx => h x (by simp [hx]), h a (by simp) e]; rfl
theorem map_idx [BEq α] [LawfulBEq α] (f : α → β) (l : List α) (x : α) : (l.map f)[l.idxOf x]? = if x ∈ l then some (f x) else none := by
  split_ifs with h
  · simp [List.getElem?_idxOf h]
  · simp [List.idxOf_eq_length h]
theorem below_idx (f : Party G → β) : ((below i).map f)[j.val]? = if j < i then some (f j) else none := by
  have : below i = (List.finRange G.n).take i.val := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange _).filter _)
      ((List.pairwise_lt_finRange _).sublist (List.take_sublist ..)) fun a => ?_
    rw [mem_below, List.mem_take_iff_getElem]
    exact ⟨fun h => ⟨a.val, by simpa using h, by simp⟩, fun ⟨k, h, e⟩ => by subst e; simp [Fin.lt_def] at h ⊢; omega⟩
  rw [this]; split_ifs with h
  · simp [show j.val < i.val from h]
  · simp [show ¬ j.val < i.val from h]
theorem zip_same (l : List α) : l.zip l = l.map fun a => (a, a) := by induction l <;> simp [*]
theorem zip_mapM (l : List α) (f : α → β) (F : α × β → W T ι) :
    (l.zip (l.map f)).mapM F = l.mapM fun a => F (a, f a) := by
  rw [List.zip_map_right, zip_same, List.map_map, List.mapM_map]; rfl
theorem mapM_each {l : List α} {f : α → Option β} {v : List β} (d : β) (h : l.mapM f = some v) :
    (∀ a ∈ l, f a = some ((f a).getD d)) ∧ v = l.map fun a => (f a).getD d := by
  induction l generalizing v with
  | nil => cases h; simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases e : f a with _ | x <;> rcases e' : l.mapM f with _ | y <;> rw [e, e'] at h <;> cases h
    obtain ⟨h, rfl⟩ := ih e'
    exact ⟨by simpa [e] using h, by simp [e]⟩
theorem wr_loop {f : ι → W T α} {v : ι → α} (st : List ι → Box' T) (l pre : List ι)
    (h : ∀ p a q, pre ++ l = p ++ a :: q → wr g C' ld (f a) (st p) = some (v a, st (p ++ [a]))) :
    wr g C' ld (l.mapM f) (st pre) = some (l.map v, st (pre ++ l)) := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih => rw [List.mapM_cons, wr_then (h pre a l rfl), wr_then (ih _ (by simpa using h))]; simp
end Rime.Estimates.Repair.Still.Keygen.Shell.On
