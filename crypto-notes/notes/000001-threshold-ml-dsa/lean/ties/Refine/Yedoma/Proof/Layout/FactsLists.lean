import Refine.Yedoma.Statement.Builder
/-! # Lists: writes, prefix sums and tiles -/
namespace Refine.Yedoma

/-- Writes each value at its index, in turn. -/
def writes (w : List (ℕ × ℕ)) (l : List ℕ) : List ℕ := w.foldl (fun out x => out.set x.1 x.2) l
theorem writes_length (w : List (ℕ × ℕ)) (l : List ℕ) : (writes w l).length = l.length := by
  induction w generalizing l with
  | nil => rfl
  | cons x w ih => simpa [writes] using ih (l.set x.1 x.2)
theorem writes_at {w : List (ℕ × ℕ)} {l : List ℕ} {i v : ℕ} (h : (i, v) ∈ w) (hi : i < l.length) : (i, (writes w l)[i]!) ∈ w := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w x ih =>
    have e : writes (w ++ [x]) l = (writes w l).set x.1 x.2 := by simp [writes]
    have hl := writes_length w l
    by_cases c : x.1 = i
    · rw [e, getElem!_pos _ i (by simpa [hl] using hi)]
      subst c; simp
    · have : (i, v) ∈ w := by
        rcases List.mem_append.1 h with h | h
        · exact h
        · simp at h; subst h; simp at c
      rw [e, getElem!_pos _ i (by simpa [hl] using hi), List.getElem_set_ne c]
      have := ih this
      rw [getElem!_pos _ i (by simpa [hl] using hi)] at this
      exact List.mem_append_left _ this
theorem mem_writes {w : List (ℕ × ℕ)} {l : List ℕ} {k : ℕ} (h : k ∈ writes w l) : k ∈ l ∨ ∃ i, (i, k) ∈ w := by
  induction w generalizing l with
  | nil => exact .inl h
  | cons x w ih =>
    rcases ih (l := l.set x.1 x.2) h with h | ⟨i, h⟩
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact .inl h
      · exact .inr ⟨x.1, by simp [h]⟩
    · exact .inr ⟨i, List.mem_cons_of_mem _ h⟩

theorem modify_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (f : α → α) (h : i < l.length) : (l.modify i f)[i]! = f l[i]! := by
  simp [h]
theorem modify_last {α : Type} (l : List α) (y : α) (f : α → α) : (l ++ [y]).modify l.length f = l ++ [f y] := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih
theorem prefix_split {l : List ℕ} {i : ℕ} (h : i < l.sum) : ∃ g < l.length, (l.take g).sum ≤ i ∧ i < (l.take g).sum + l[g]! := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    by_cases c : i < a
    · exact ⟨0, by simp, by simp, by simpa using c⟩
    · obtain ⟨g, h1, h2, h3⟩ := ih (i := i - a) (by simp at h; omega)
      refine ⟨g + 1, by simpa using h1, by simp; omega, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons, List.getElem!_cons_succ]; omega
theorem sum_range_mono (c : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : ((List.range a).map c).sum ≤ ((List.range b).map c).sum := by
  induction h with
  | refl => rfl
  | step _ ih => simp [List.range_succ]; omega
theorem sum_range_div (g : ℕ → ℕ) (S c : ℕ) : ((List.range (S * c)).map fun i => g (i / c)).sum = c * ((List.range S).map g).sum := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih, List.range_succ, List.map_append, List.sum_append, List.map_map]
    have : (List.range c).map ((fun i => g (i / c)) ∘ fun j => S * c + j) = List.replicate c (g S) := by
      apply List.ext_getElem (by simp)
      intro i h _
      have h : i < c := by simpa using h
      simp [Nat.mul_comm S c, Nat.mul_add_div (show 0 < c by omega), Nat.div_eq_of_lt h]
    rw [this]; simp [Nat.mul_add]
theorem sum_list_range (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]
theorem sum_filter_eq {α : Type} (l : List α) (f : α → ℕ) {S : ℕ} (h : ∀ x ∈ l, f x < S) :
    ((List.range S).map fun r => (l.filter (f · = r)).length).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : (fun r => ((a :: l).filter (f · = r)).length) = fun r => (l.filter (f · = r)).length + if f a = r then 1 else 0 := by
      funext r; by_cases c : f a = r <;> simp [c]
    rw [e, List.sum_map_add, ih fun x hx => h x (List.mem_cons_of_mem _ hx), List.length_cons, ← sum_list_range]
    simp [h a (by simp)]

theorem tile_append {l m : List (ℕ × ℕ)} {a b n : ℕ} (h : Tile l a b) (h' : Tile m b n) : Tile (l ++ m) a n := by
  induction l generalizing a with
  | nil => cases h; exact h'
  | cons x l ih => exact ⟨h.1, ih h.2⟩
theorem tile_split {l m : List (ℕ × ℕ)} {a n : ℕ} (h : Tile (l ++ m) a n) : ∃ b, Tile l a b ∧ Tile m b n := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons x l ih => obtain ⟨b, h1, h2⟩ := ih h.2; exact ⟨b, ⟨h.1, h1⟩, h2⟩
theorem Tile.sum {l : List (ℕ × ℕ)} {a n : ℕ} (h : Tile l a n) : a + (l.map (·.2)).sum = n := by
  induction l generalizing a with
  | nil => cases h; simp
  | cons x l ih => have := ih h.2; simp; omega
theorem Tile.mem {l : List (ℕ × ℕ)} {a n : ℕ} (h : Tile l a n) {x} (hx : x ∈ l) : a ≤ x.1 ∧ x.1 + x.2 ≤ n := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h.2.sum; have := h.1; omega
    · have := ih h.2 hx; omega
theorem tile_range (f : ℕ → ℕ × ℕ) (S : ℕ) (h : ∀ s < S, (f s).1 = ((List.range s).map fun i => (f i).2).sum) :
    Tile ((List.range S).map f) 0 ((List.range S).map fun i => (f i).2).sum := by
  induction S with
  | zero => rfl
  | succ S ih =>
    rw [List.range_succ, List.map_append]
    refine tile_append (ih fun s hs => h s (by omega)) ⟨h S (by omega), ?_⟩
    simp [Tile]

/-- The lanes of c parts with j slots each, part by part, are all lanes. -/
theorem turned_perm (c j : ℕ) : ((List.range (c * j)).map fun i => i % j * c + i / j).Perm (List.range (j * c)) := by
  refine List.Subperm.perm_of_length_le (List.Nodup.subperm ?_ ?_) (by simp [Nat.mul_comm])
  · refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
    have ha : a < c * j := by simpa using ha
    have hb : b < c * j := by simpa using hb
    have ha' : a / j < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hb' : b / j < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have e1 : a / j = b / j := by
      have := congrArg (· % c) e
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using this
    have e2 : a % j = b % j := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ha') (by rw [e1] at e; exact Nat.add_right_cancel e)
    rw [← Nat.div_add_mod a j, ← Nat.div_add_mod b j, e1, e2]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi : i < c * j := by simpa using hi
    have h1 : i / j < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h2 : i % j + 1 ≤ j := Nat.mod_lt _ (Nat.pos_of_mul_pos_left (show 0 < c * j by omega))
    have := Nat.mul_le_mul_right c h2
    simp only [List.mem_range]
    rw [Nat.add_mul] at this; omega

end Refine.Yedoma
