import NistP.Vartime.Recode.Merge
/-! # The planned steps are the rows' steps in the order of their words -/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

variable {c : SlotParams} {k : ℕ → W} {widths signs : W} {t : ℕ} {A B : List PosStep}

theorem key_ne {a b : PosStep} (ha : Fits a) (hb : Fits b) (h : a.table ≠ b.table) : (keyed a).toNat ≠ (keyed b).toNat := by
  have := Bool.toNat_le a.neg
  have := Bool.toNat_le b.neg
  rw [keyed_toNat ha, keyed_toNat hb]
  obtain ⟨_, _, _⟩ := ha
  obtain ⟨_, _, _⟩ := hb
  omega

/-- Lists of different tables merge into an ordered list. -/
theorem sorted_ordered (oA : Ordered A) (oB : Ordered B) (d : ∀ a ∈ A, ∀ b ∈ B, a.table ≠ b.table) :
    Ordered (sorted (A ++ B)) ∧ (A ++ B).Perm (sorted (A ++ B)) := by
  have p : (A ++ B).Perm (sorted (A ++ B)) := (List.mergeSort_perm _ _).symm
  have ne : (A ++ B).Pairwise fun a b => (keyed a).toNat ≠ (keyed b).toNat :=
    List.pairwise_append.2 ⟨oA.2.imp Nat.ne_of_lt, oB.2.imp Nat.ne_of_lt, fun a ha b hb => key_ne (oA.1 a ha) (oB.1 b hb) (d a ha b hb)⟩
  have le : (sorted (A ++ B)).Pairwise fun a b => decide ((keyed a).toNat ≤ (keyed b).toNat) = true :=
    List.pairwise_mergeSort (fun a b c => by simp; omega) (fun a b => by simp; omega) _
  refine ⟨⟨fun s hs => (List.mem_append.1 (p.symm.subset hs)).elim (oA.1 s) (oB.1 s),
    (le.and ((p.pairwise_iff fun h => Ne.symm h).1 ne)).imp fun h => ?_⟩, p⟩
  have := of_decide_eq_true h.1
  have := h.2
  omega

theorem eq_of_ordered : ∀ {l l' : List PosStep}, (l.Pairwise fun a b => (keyed a).toNat < (keyed b).toNat) →
    (l'.Pairwise fun a b => (keyed a).toNat < (keyed b).toNat) → l.Perm l' → l = l'
  | [], _, _, _, p => p.symm.eq_nil.symm
  | a :: r, l', h, h', p => by
    have e := head_of_perm h' p List.mem_cons_self fun y hy =>
      (List.mem_cons.1 hy).elim (fun e => e ▸ le_rfl) fun m => (List.rel_of_pairwise_cons h m).le
    obtain _ | ⟨b, r'⟩ := l'
    · cases e
    · cases e
      rw [eq_of_ordered h.of_cons h'.of_cons p.cons_inv]

/-- A list in the order of tables and then positions, sorted by position without changing the order of equals. -/
theorem byPos_ordered {L : List PosStep} (f : ∀ s ∈ L, Fits s)
    (h : L.Pairwise fun a b => a.table < b.table ∨ a.table = b.table ∧ a.pos < b.pos) :
    (L.mergeSort fun a b => a.pos ≤ b.pos).Pairwise fun a b => (keyed a).toNat < (keyed b).toNat := by
  have tr : ∀ a b c : PosStep, decide (a.pos ≤ b.pos) = true → decide (b.pos ≤ c.pos) = true → decide (a.pos ≤ c.pos) = true :=
    fun a b c => by simp; omega
  have tot : ∀ a b : PosStep, (decide (a.pos ≤ b.pos) || decide (b.pos ≤ a.pos)) = true := fun a b => by simp; omega
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, e1, e2, h3⟩ := List.mergeSort_cons tr tot a l
    have ih := ih (fun s hs => f s (List.mem_cons_of_mem _ hs)) h.of_cons
    have all := List.pairwise_mergeSort tr tot (a :: l)
    rw [e1] at all ⊢
    rw [e2] at ih
    have mem : ∀ b, b ∈ l₁ ++ l₂ → b ∈ l := fun b hb => List.mem_mergeSort.1 (e2 ▸ hb)
    have fa := f a List.mem_cons_self
    have fb := fun b hb => f b (List.mem_cons_of_mem _ (mem b hb))
    obtain ⟨i1, i2, i3⟩ := List.pairwise_append.1 ih
    refine List.pairwise_append.2 ⟨i1, List.pairwise_cons.2 ⟨fun b hb => ?_, i2⟩, fun b hb d hd => ?_⟩
    · have le := of_decide_eq_true (List.rel_of_pairwise_cons (List.pairwise_append.1 all).2.1 hb)
      have := List.rel_of_pairwise_cons h (mem b (List.mem_append_right _ hb))
      exact keyed_lt fa (fb b (List.mem_append_right _ hb)) (by omega)
    · rcases List.mem_cons.1 hd with rfl | hd
      · have := h3 b hb
        exact keyed_lt (fb b (List.mem_append_left _ hb)) fa (.inl (by simpa using this))
      · exact i3 b hb d hd

theorem row_eq : boothSteps (widthOf widths t).toNat t (decide (signOf signs t * wordsValue k c.W (t * c.stride) < 0)) 0
    (2 * (signOf signs t * wordsValue k c.W (t * c.stride)).natAbs) = rowSteps c k widths signs t := by
  rw [rowSteps, signOf]
  generalize wordsValue k c.W (t * c.stride) = v
  rcases Nat.eq_zero_or_pos v with rfl | h
  · simp [booth_zero]
  · cases signs.getLsbD t <;> simp [h, show ¬ (v : ℤ) < 0 by omega]

/-- The steps before they are sorted. -/
def rowsOf (c : SlotParams) (rows : List ℕ) (k : ℕ → W) (widths signs : W) : List PosStep :=
  (List.range 4).flatMap fun t => if t ∈ rows then rowSteps c k widths signs t else []

theorem planned_eq (rows : List ℕ) :
    planned c rows k widths signs = (rowsOf c rows k widths signs).mergeSort fun a b => a.pos ≤ b.pos := by
  rw [planned, recode, rowsOf, List.length_map, List.length_range]
  refine congrArg (List.mergeSort · _) (List.flatMap_congr fun t ht => ?_)
  have ht := List.mem_range.1 ht
  have g {α : Type} (f : ℕ → α) (d : α) : ((List.range 4).map f).getD t d = f t := by simp [List.getD_eq_getElem?_getD, ht]
  rw [g, g, tableScalar]
  split
  · exact row_eq
  · simp [booth_zero]

theorem Suits.row {rows : List ℕ} (h : Suits c rows k widths) (ht : t < 4) (hr : t ∈ rows) : RowSuits c k widths t := by
  have := h t ht
  rw [ite_eq_left hr] at this
  exact ⟨ht, this⟩

theorem rowsOf_mem {rows : List ℕ} {s : PosStep} (hs : s ∈ rowsOf c rows k widths signs) :
    ∃ t < 4, t ∈ rows ∧ s ∈ rowSteps c k widths signs t := by
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
  split at hs
  · exact ⟨t, List.mem_range.1 ht, ‹_›, hs⟩
  · cases hs

theorem planned_ordered (hc : Ours c) {rows : List ℕ} (h : Suits c rows k widths) :
    Ordered (planned c rows k widths signs) ∧ (rowsOf c rows k widths signs).Perm (planned c rows k widths signs) := by
  have f : ∀ s ∈ rowsOf c rows k widths signs, Fits s := fun s hs =>
    let ⟨_, ht, hr, hs⟩ := rowsOf_mem hs; (rowSteps_ordered hc (Suits.row h ht hr)).1.1 s hs
  have tab : ∀ t < 4, ∀ s ∈ (if t ∈ rows then rowSteps c k widths signs t else []), s.table = t := fun t ht s hs => by
    split at hs
    · exact (rowSteps_ordered hc (Suits.row h ht ‹_›)).2.2 s hs
    · cases hs
  rw [planned_eq]
  refine ⟨⟨fun s hs => f s (List.mem_mergeSort.1 hs), byPos_ordered f (List.pairwise_flatMap.2 ⟨fun t ht => ?_, ?_⟩)⟩,
    (List.mergeSort_perm _ _).symm⟩
  · have ht := List.mem_range.1 ht
    have tb := tab t ht
    split
    · rename_i hr
      rw [ite_eq_left hr] at tb
      exact (booth_from (by have := (Suits.row h ht hr).2.2.1; omega) _ _).2.imp_of_mem fun ha hb e =>
        .inr ⟨(tb _ ha).trans (tb _ hb).symm, e⟩
    · exact .nil
  · exact List.pairwise_lt_range.imp_of_mem fun ha hb e x hx y hy =>
      .inl (by rw [tab _ (List.mem_range.1 ha) x hx, tab _ (List.mem_range.1 hb) y hy]; exact e)

theorem planned_two (hc : Ours c) (h : Suits c [0, 2] k widths) :
    RowSuits c k widths 0 ∧ RowSuits c k widths 2 ∧
    planned c [0, 2] k widths signs = sorted (rowSteps c k widths signs 0 ++ rowSteps c k widths signs 2) := by
  have r0 := Suits.row h (t := 0) (by decide) (by decide)
  have r2 := Suits.row h (t := 2) (by decide) (by decide)
  obtain ⟨a0, -, b0⟩ := rowSteps_ordered (signs := signs) hc r0
  obtain ⟨a2, -, b2⟩ := rowSteps_ordered (signs := signs) hc r2
  obtain ⟨o, p⟩ := sorted_ordered a0 a2 fun a ha b hb => by rw [b0 a ha, b2 b hb]; decide
  obtain ⟨o', p'⟩ := planned_ordered (signs := signs) hc h
  refine ⟨r0, r2, eq_of_ordered o'.2 o.2 (p'.symm.trans (.trans (.of_eq ?_) p))⟩
  simp [rowsOf, List.range_succ]

theorem planned_four (hc : Ours c) (h : Suits c [0, 1, 2, 3] k widths) :
    (∀ t < 4, RowSuits c k widths t) ∧ planned c [0, 1, 2, 3] k widths signs =
      sorted (sorted (rowSteps c k widths signs 0 ++ rowSteps c k widths signs 1) ++
        sorted (rowSteps c k widths signs 2 ++ rowSteps c k widths signs 3)) := by
  have r : ∀ t < 4, RowSuits c k widths t := fun t ht => Suits.row h ht (by interval_cases t <;> decide)
  have a := fun t ht => (rowSteps_ordered (signs := signs) hc (r t ht)).1
  have b := fun t ht => (rowSteps_ordered (signs := signs) hc (r t ht)).2.2
  obtain ⟨o1, p1⟩ := sorted_ordered (a 0 (by decide)) (a 1 (by decide)) fun x hx y hy => by
    rw [b 0 (by decide) x hx, b 1 (by decide) y hy]; decide
  obtain ⟨o2, p2⟩ := sorted_ordered (a 2 (by decide)) (a 3 (by decide)) fun x hx y hy => by
    rw [b 2 (by decide) x hx, b 3 (by decide) y hy]; decide
  obtain ⟨o, p⟩ := sorted_ordered o1 o2 fun x hx y hy => by
    rcases List.mem_append.1 (p1.symm.subset hx) with hx | hx <;> rcases List.mem_append.1 (p2.symm.subset hy) with hy | hy <;>
      rw [b _ (by decide) x hx, b _ (by decide) y hy] <;> decide
  obtain ⟨o', p'⟩ := planned_ordered (signs := signs) hc h
  refine ⟨r, eq_of_ordered o'.2 o.2 (p'.symm.trans (.trans (.of_eq ?_) ((p1.append p2).trans p)))⟩
  simp [rowsOf, List.range_succ]

end NistP.Vartime.Recode
