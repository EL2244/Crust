import Selection.Proof.Sdith.Eval
/-! Hidden paths in a heap with `L` leaves. -/
namespace Selection.Sdith
open Faest Seeds

/-- `u` is `v` or lies below it. -/
def Desc (v u : Nat) : Prop := ∃ j, u / 2 ^ j = v

theorem Desc.refl (v : Nat) : Desc v v := ⟨0, by simp⟩

theorem Desc.le {v u : Nat} (h : Desc v u) : v ≤ u := by
  obtain ⟨j, rfl⟩ := h; exact Nat.div_le_self _ _

theorem div_pow_succ (u j : Nat) : u / 2 ^ (j + 1) = u / 2 ^ j / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem Desc.parent {v c u : Nat} (h : Desc c u) (hc : c / 2 = v) : Desc v u := by
  obtain ⟨j, rfl⟩ := h; exact ⟨j + 1, by rw [div_pow_succ, hc]⟩

theorem Desc.cases {v u : Nat} (h : Desc v u) : u = v ∨ Desc (2 * v) u ∨ Desc (2 * v + 1) u := by
  obtain ⟨j, h⟩ := h
  cases j with
  | zero => exact .inl (by simpa using h)
  | succ j =>
    rw [div_pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with e | e
    · exact .inr (.inl ⟨j, by omega⟩)
    · exact .inr (.inr ⟨j, by omega⟩)

theorem div_pow_lt {u j k : Nat} (h : j < k) : u / 2 ^ k ≤ u / 2 ^ j / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [← div_pow_succ]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)

theorem Desc.disjoint {v u : Nat} (hv : 0 < v) (h : Desc (2 * v) u) (h' : Desc (2 * v + 1) u) : False := by
  obtain ⟨j, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  rcases Nat.lt_trichotomy j k with e | e | e
  · have := div_pow_lt (u := u) e; omega
  · subst e; omega
  · have := div_pow_lt (u := u) e; omega

theorem Desc.root {u : Nat} (h : 0 < u) : Desc 1 u := ⟨u.log2, by
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h)
  have h2 := Nat.lt_log2_self (n := u)
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at h2; omega)⟩

theorem desc_iff {v u : Nat} (hv : 0 < v) : u >>> (u.log2 - v.log2) = v ↔ Desc v u := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨j, h⟩ => ?_⟩
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hv)
  have h2 := Nat.lt_log2_self (n := v)
  have hp := Nat.two_pow_pos j
  have h3 : v * 2 ^ j ≤ u := h ▸ Nat.div_mul_le_self _ _
  have h4 : u < (v + 1) * 2 ^ j := (Nat.div_lt_iff_lt_mul hp).1 (by omega)
  have h5 : 2 ^ (v.log2 + j) ≤ u := by
    rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h3
  have h6 : u < 2 ^ (v.log2 + j + 1) := by
    rw [show v.log2 + j + 1 = v.log2 + 1 + j by omega, Nat.pow_add]
    exact Nat.lt_of_lt_of_le h4 (Nat.mul_le_mul_right _ h2)
  have hu : u ≠ 0 := by have := Nat.two_pow_pos (v.log2 + j); omega
  have h7 := (Nat.log2_lt hu).2 h6
  have h8 := (Nat.le_log2 hu).2 h5
  rw [show u.log2 - v.log2 = j by omega, h]

def names : Paths → List Nat
  | .opened v | .leaf v => [v]
  | .node v l r => v :: (names l ++ names r)
  | .free l r => names l ++ names r

theorem cover_sublist (t : Paths) : t.cover.Sublist (names t) := by
  induction t with
  | opened | leaf => simp [Paths.cover, names]
  | node v l r il ir => exact (il.append ir).cons _
  | free l r il ir => exact il.append ir

theorem leaves_sublist (t : Paths) : t.leaves.Sublist (names t) := by
  induction t with
  | opened | leaf => simp [Paths.leaves, names]
  | node v l r il ir => exact (il.append ir).cons _
  | free l r il ir => exact il.append ir

theorem inner_sublist (t : Paths) : t.inner.Sublist (names t) := by
  induction t with
  | opened | leaf => simp [Paths.inner, names]
  | node v l r il ir => exact (il.append ir).cons_cons _
  | free l r il ir => exact il.append ir

variable {L : Nat} {hid : Nat → Bool} {S : List Nat}

theorem names_desc (v : Nat) (hv : v < 2 * L) : ∀ u ∈ names (hiddenBelow L hid v), Desc v u ∧ u < 2 * L := by
  fun_induction hiddenBelow L hid v with
  | case1 v | case3 v => simpa [names] using ⟨.refl v, hv⟩
  | case2 v _ h il ir =>
    simp only [names, List.mem_cons, List.mem_append]
    rintro u (rfl | hu | hu)
    · exact ⟨.refl _, hv⟩
    · exact (il (by omega) u hu).imp_left (·.parent (by omega))
    · exact (ir (by omega) u hu).imp_left (·.parent (by omega))

theorem names_nodup (v : Nat) (hv : v < 2 * L) : (names (hiddenBelow L hid v)).Nodup := by
  fun_induction hiddenBelow L hid v with
  | case1 v | case3 v => simp [names]
  | case2 v _ h il ir =>
    have a := names_desc (hid := hid) (2 * v) (L := L) (by omega)
    have b := names_desc (hid := hid) (2 * v + 1) (L := L) (by omega)
    refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨il (by omega), ir (by omega), ?_⟩⟩
    · rcases List.mem_append.1 hm with hm | hm
      · have := (a _ hm).1.le; omega
      · have := (b _ hm).1.le; omega
    · rintro x hx _ hy rfl
      exact (a _ hx).1.disjoint h.1 (b _ hy).1

theorem inner_lt (v : Nat) : ∀ u ∈ (hiddenBelow L hid v).inner, 0 < u ∧ u < L := by
  fun_induction hiddenBelow L hid v with
  | case1 v | case3 v => simp [Paths.inner]
  | case2 v _ h il ir =>
    simp only [Paths.inner, List.mem_cons, List.mem_append]
    rintro u (rfl | hu | hu)
    · exact h
    · exact il u hu
    · exact ir u hu

theorem cover_open (v : Nat) : ∀ u ∈ (hiddenBelow L hid v).cover, hid u = false := by
  fun_induction hiddenBelow L hid v with
  | case1 v h => simpa [Paths.cover] using h
  | case3 v => simp [Paths.cover]
  | case2 v _ h il ir => exact fun u hu => (List.mem_append.1 hu).elim (il u) (ir u)

theorem depth_le (v D : Nat) (h : L ≤ v * 2 ^ D) : (hiddenBelow L hid v).depth ≤ D := by
  fun_induction hiddenBelow L hid v generalizing D with
  | case1 v | case3 v => simp [Paths.depth]
  | case2 v _ hv il ir =>
    cases D with
    | zero => omega
    | succ D =>
      rw [Nat.pow_succ] at h
      have := il D (by grind)
      have := ir D (by grind)
      simp only [Paths.depth]; omega

/-- `hid` marks the leaves in `S` and their ancestors. -/
structure Marks (L : Nat) (hid : Nat → Bool) (S : List Nat) : Prop where
  range : ∀ u ∈ S, L ≤ u ∧ u < 2 * L
  iff : ∀ v, 0 < v → (hid v ↔ ∃ u ∈ S, Desc v u)

theorem Desc.eq_of_leaf {v u : Nat} (h : Desc v u) (hv : L ≤ v) (hu : u < 2 * L) : u = v := by
  rcases h.cases with e | e | e
  · exact e
  · have := e.le; omega
  · have := e.le; omega

theorem Marks.mem_leaves (M : Marks L hid S) (v : Nat) (h0 : 0 < v) (u : Nat) :
    u ∈ (hiddenBelow L hid v).leaves ↔ u ∈ S ∧ Desc v u := by
  fun_induction hiddenBelow L hid v with
  | case1 v h =>
    simp only [Paths.leaves, List.not_mem_nil, false_iff]
    exact fun ⟨a, b⟩ => by simp [(M.iff v h0).2 ⟨u, a, b⟩] at h
  | case2 v _ h il ir =>
    simp only [Paths.leaves, List.mem_append, il (by omega), ir (by omega)]
    refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, b.parent (by omega)⟩
    · rcases b.cases with e | e | e
      · have := M.range u a; omega
      · exact .inl ⟨a, e⟩
      · exact .inr ⟨a, e⟩
  | case3 v h h' =>
    obtain ⟨x, hx, hd⟩ := (M.iff v h0).1 (by simpa using h)
    have := hd.eq_of_leaf (L := L) (by omega) (M.range x hx).2
    subst this
    simp only [Paths.leaves, List.mem_singleton]
    exact ⟨fun e => by rw [e]; exact ⟨hx, .refl _⟩, fun ⟨a, b⟩ => b.eq_of_leaf (L := L) (by omega) (M.range u a).2⟩

theorem Marks.level_le (M : Marks L hid S) (v : Nat) (h0 : 0 < v) (j : Nat) :
    ((hiddenBelow L hid v).level j).length ≤ (hiddenBelow L hid v).leaves.length := by
  have key := M.mem_leaves v h0
  fun_induction hiddenBelow L hid v generalizing j with
  | case1 v | case3 v => cases j <;> simp [Paths.level]
  | case2 v hh h il ir =>
    cases j with
    | zero =>
      obtain ⟨x, hx⟩ := (M.iff v h0).1 (by simpa using hh)
      exact List.length_pos_of_mem ((key x).2 hx)
    | succ j =>
      have := il (by omega) j (M.mem_leaves _ (by omega))
      have := ir (by omega) j (M.mem_leaves _ (by omega))
      simp only [Paths.level, Paths.leaves, List.length_append]; omega

theorem Marks.covered (M : Marks L hid S) (v : Nat) (h0 : 0 < v) {u : Nat} (h1 : L ≤ u) (h2 : u < 2 * L) (hS : u ∉ S)
    (hd : Desc v u) : ∃ c ∈ (hiddenBelow L hid v).cover, Desc c u := by
  fun_induction hiddenBelow L hid v with
  | case1 v h => exact ⟨v, by simp [Paths.cover], hd⟩
  | case2 v _ h il ir =>
    rcases hd.cases with e | e | e
    · omega
    · obtain ⟨c, hc, hd⟩ := il (by omega) e; exact ⟨c, List.mem_append_left _ hc, hd⟩
    · obtain ⟨c, hc, hd⟩ := ir (by omega) e; exact ⟨c, List.mem_append_right _ hc, hd⟩
  | case3 v h h' =>
    obtain ⟨x, hx, hd'⟩ := (M.iff v h0).1 (by simpa using h)
    have e1 := hd'.eq_of_leaf (L := L) (by omega) (M.range x hx).2
    have e2 := hd.eq_of_leaf (L := L) (by omega) h2
    exact absurd (e2 ▸ e1 ▸ hx) hS

end Selection.Sdith
