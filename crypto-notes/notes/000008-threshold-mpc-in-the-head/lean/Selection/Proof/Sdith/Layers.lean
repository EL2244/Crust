import Selection.Proof.Sdith.Tree
import Selection.Spec.Sdith.Compact
/-! Layers of the tree and their hidden nodes. -/
namespace Selection.Sdith
open Faest Seeds
variable {P : Params} {L : Nat} {hid : Nat → Bool}

theorem edge_zero (P : Params) : P.edge 0 = P.leaves := by simp [Params.edge]
theorem edge_depth (P : Params) : P.edge P.depth = 1 := by cases P <;> decide
theorem edge_succ (P : Params) (h : Nat) : P.edge (h + 1) = (P.edge h + 1) / 2 := by
  have := Nat.two_pow_pos h
  rw [Params.edge, Params.edge, div_pow_succ, ← Nat.add_div_right _ this, Nat.pow_succ]
  congr 2; omega
theorem edge_pos (P : Params) (h : Nat) : 0 < P.edge h := by
  induction h with
  | zero => have := one_lt_leaves P; rw [edge_zero]; omega
  | succ h ih => rw [edge_succ]; omega
theorem edge_anti (P : Params) {h h' : Nat} (e : h ≤ h') : P.edge h' ≤ P.edge h := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step h' _ ih => have := edge_pos P h'; rw [edge_succ]; omega

theorem inLayer_iff {h v : Nat} : P.inLayer h v ↔ P.edge h ≤ v ∧ v < P.edge (h - 1) := by simp [Params.inLayer]

theorem inLayer_unique {h h' v : Nat} (a : P.inLayer h v) (b : P.inLayer h' v) : h = h' := by
  rw [inLayer_iff] at a b
  rcases Nat.lt_trichotomy h h' with e | e | e
  · have := edge_anti P (show h ≤ h' - 1 by omega); omega
  · exact e
  · have := edge_anti P (show h' ≤ h - 1 by omega); omega

theorem inLayer_range {h v : Nat} (a : P.inLayer h v) : 0 < v ∧ v < P.leaves := by
  rw [inLayer_iff] at a
  have := edge_pos P h
  have := edge_anti P (Nat.zero_le (h - 1))
  rw [edge_zero] at this; omega

theorem exists_layer {v : Nat} (hv : v < P.leaves) (D : Nat) (h : P.edge D ≤ v) : ∃ j, 1 ≤ j ∧ j ≤ D ∧ P.inLayer j v := by
  induction D with
  | zero => rw [edge_zero] at h; omega
  | succ D ih =>
    by_cases e : P.edge D ≤ v
    · obtain ⟨j, a, b, c⟩ := ih e; exact ⟨j, a, by omega, c⟩
    · exact ⟨D + 1, by omega, Nat.le_refl _, inLayer_iff.2 ⟨h, by simpa using e⟩⟩

def heightOf (P : Params) (v : Nat) : Nat := (P.heights.find? (P.inLayer · v)).getD 0

theorem heightOf_spec {v : Nat} (h0 : 0 < v) (hv : v < P.leaves) :
    heightOf P v ∈ P.heights ∧ P.inLayer (heightOf P v) v := by
  obtain ⟨j, a, b, c⟩ := exists_layer hv P.depth (by rw [edge_depth]; omega)
  have : j ∈ P.heights := by simp [Params.heights]; omega
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, this, c⟩ : (P.heights.find? (P.inLayer · v)).isSome)
  rw [heightOf, hx]
  exact ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩

theorem Desc.trans {a b c : Nat} (h : Desc a b) (h' : Desc b c) : Desc a c := by
  obtain ⟨j, rfl⟩ := h; obtain ⟨k, rfl⟩ := h'
  exact ⟨k + j, by rw [Nat.pow_add, Nat.div_div_eq_div_mul]⟩

theorem Desc.half {a b : Nat} (h : Desc a b) (hne : b ≠ a) : Desc a (b / 2) := by
  obtain ⟨j, rfl⟩ := h
  cases j with
  | zero => simp at hne
  | succ j => exact ⟨j, by rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]⟩

theorem Desc.gap {a b u : Nat} (h : Desc a u) (h' : Desc b u) (e : a < b) : 2 * a ≤ b := by
  obtain ⟨j, rfl⟩ := h; obtain ⟨k, rfl⟩ := h'
  rcases Nat.lt_or_ge k j with c | c
  · have := div_pow_lt (u := u) c; omega
  · have := Nat.div_le_div_left (a := u) (Nat.pow_le_pow_right (by decide : 0 < 2) c) (Nat.two_pow_pos _); omega

theorem inner_hidden (v : Nat) : ∀ u ∈ (hiddenBelow L hid v).inner, hid u = true := by
  fun_induction hiddenBelow L hid v with
  | case1 v | case3 v => simp [Paths.inner]
  | case2 v h _ il ir =>
    simp only [Paths.inner, List.mem_cons, List.mem_append]
    rintro u (rfl | hu | hu)
    · simpa using h
    · exact il u hu
    · exact ir u hu

theorem cover_parent (v : Nat) : ∀ c ∈ (hiddenBelow L hid v).cover, c = v ∨ c / 2 ∈ (hiddenBelow L hid v).inner := by
  fun_induction hiddenBelow L hid v with
  | case1 v | case3 v => simp [Paths.cover]
  | case2 v _ _ il ir =>
    simp only [Paths.cover, Paths.inner, List.mem_cons, List.mem_append]
    rintro c (hc | hc)
    · rcases il c hc with e | e
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inl e))
    · rcases ir c hc with e | e
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inr e))

/-- A node is hidden and listed, or lies below an opened node. -/
theorem node_cases (v : Nat) (h0 : 0 < v) {u : Nat} (hu : u < L) (hd : Desc v u) :
    u ∈ (hiddenBelow L hid v).inner ∨ ∃ c ∈ (hiddenBelow L hid v).cover, Desc c u := by
  fun_induction hiddenBelow L hid v with
  | case1 v h => exact .inr ⟨v, by simp [Paths.cover], hd⟩
  | case2 v _ h il ir =>
    simp only [Paths.cover, Paths.inner, List.mem_cons, List.mem_append]
    rcases hd.cases with e | e | e
    · exact .inl (.inl e)
    · exact (il (by omega) e).imp (fun x => .inr (.inl x)) fun ⟨c, a, b⟩ => ⟨c, .inl a, b⟩
    · exact (ir (by omega) e).imp (fun x => .inr (.inr x)) fun ⟨c, a, b⟩ => ⟨c, .inr a, b⟩
  | case3 v h h' => have := hd.le; omega

variable (i : Indices P)

theorem hidden_up {a b : Nat} (h0 : 0 < a) (h : Desc a b) (hb : hiddenIn i b = true) : hiddenIn i a = true := by
  obtain ⟨u, hu, hd⟩ := ((marks i).iff b (Nat.lt_of_lt_of_le h0 h.le)).1 hb
  exact ((marks i).iff a h0).2 ⟨u, hu, h.trans hd⟩

theorem parent_inner {c : Nat} (h : c ∈ i.cover) : c / 2 ∈ i.paths.inner :=
  (cover_parent 1 c h).resolve_left (by have := cover_range i h; omega)

theorem open_below {c u : Nat} (hc : c ∈ i.cover) (hd : Desc c u) : hiddenIn i u = false := by
  cases h : hiddenIn i u
  · rfl
  · have := hidden_up i (by have := cover_range i hc; omega) hd h
    rw [cover_open (hid := hiddenIn i) 1 c hc] at this; cases this

theorem open_not_listed {u : Nat} (h : hiddenIn i u = false) : u ∉ i.paths.inner ∧ u ∉ i.leaves := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [inner_hidden (hid := hiddenIn i) 1 u e] at h; cases h
  · have := (marks i).range u e
    have := one_lt_leaves P
    rw [((marks i).iff u (by omega)).2 ⟨u, e, .refl _⟩] at h; cases h

theorem cover_antichain {c c' : Nat} (hc : c ∈ i.cover) (hc' : c' ∈ i.cover) (hd : Desc c' c) : c = c' :=
  Classical.byContradiction fun hne => (open_not_listed i (open_below i hc' (hd.half hne))).1 (parent_inner i hc)

theorem length_le_of_owner {R : Nat → Nat → Prop} (S l : List Nat) (hl : l.Nodup) (h : ∀ a ∈ l, ∃ u ∈ S, R a u)
    (hu : ∀ a ∈ l, ∀ b ∈ l, ∀ u, R a u → R b u → a = b) : l.length ≤ S.length := by
  classical
  let g (a : Nat) : Nat := if e : a ∈ l then (h a e).choose else 0
  have hg {a} (e : a ∈ l) : g a ∈ S ∧ R a (g a) := by simp only [g, dite_eq_left e]; exact (h a e).choose_spec
  rw [← List.length_map g]
  refine List.Nodup.length_le_of_subset (List.pairwise_map.2 (hl.imp_of_mem fun {a b} ha hb hne e => ?_)) ?_
  · exact hne (hu a ha b hb _ (hg ha).2 (e ▸ (hg hb).2))
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (hg ha).1

def rank (P : Params) (h : Nat) : Nat := min (P.size h) P.tau

theorem hidden_count (h : Nat) : (i.paths.inner.filter (P.inLayer h)).length ≤ rank P h := by
  have hn := (nodup_inner i).filter (P.inLayer h)
  refine Nat.le_min.2 ⟨?_, ?_⟩
  · rw [← List.length_range' (s := P.edge h) (n := P.size h) (step := 1)]
    refine List.Nodup.length_le_of_subset hn fun v hv => ?_
    have := inLayer_iff.1 (List.mem_filter.1 hv).2
    rw [List.mem_range'_1, Params.size]; omega
  · rw [← length_leaves i]
    refine length_le_of_owner (R := Desc) _ _ hn (fun a ha => ?_) fun a ha b hb u h1 h2 => ?_
    · have := (List.mem_filter.1 ha).1
      exact ((marks i).iff a (inner_range i this).1).1 (inner_hidden 1 a this)
    · have x := inLayer_iff.1 (List.mem_filter.1 ha).2
      have y := inLayer_iff.1 (List.mem_filter.1 hb).2
      cases h with
      | zero => simp at x; omega
      | succ h =>
        rw [edge_succ, Nat.add_sub_cancel] at x y
        rcases Nat.lt_trichotomy a b with e | e | e
        · have := h1.gap h2 e; omega
        · exact e
        · have := h2.gap h1 e; omega

end Selection.Sdith
