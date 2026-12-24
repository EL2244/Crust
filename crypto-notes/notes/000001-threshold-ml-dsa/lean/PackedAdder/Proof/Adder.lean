import PackedAdder.Statement
import Mathlib.Tactic

/-! # Trees of adders: proofs of condition (O) and of the sums -/

namespace PackedAdder

open Finset
open scoped symmDiff

namespace Wire

variable {I G : Type} [DecidableEq I] [DecidableEq G] {m : ℕ}

@[simp] theorem add_inputs (w w' : Wire I G m) : (w + w').inputs = w.inputs ∆ w'.inputs := rfl
@[simp] theorem add_gates (w w' : Wire I G m) : (w + w').gates = w.gates ∆ w'.gates := rfl
@[simp] theorem add_pub (w w' : Wire I G m) : (w + w').pub = w.pub + w'.pub := rfl

theorem gates_add {w w' : Wire I G m} {l : G} (h : l ∈ (w + w').gates) :
    l ∈ w.gates ∨ l ∈ w'.gates := by
  rw [add_gates, mem_symmDiff] at h
  tauto

theorem inputs_add {w w' : Wire I G m} {a : I} (h : a ∈ (w + w').inputs) :
    a ∈ w.inputs ∨ a ∈ w'.inputs := by
  rw [add_inputs, mem_symmDiff] at h
  tauto

theorem gates_add_left {w w' : Wire I G m} {l : G} (h : l ∈ w.gates) (h' : l ∉ w'.gates) :
    l ∈ (w + w').gates := by
  rw [add_gates, mem_symmDiff]
  tauto

theorem gates_add_right {w w' : Wire I G m} {l : G} (h : l ∉ w.gates) (h' : l ∈ w'.gates) :
    l ∈ (w + w').gates := by
  rw [add_gates, mem_symmDiff]
  tauto

theorem sum_symmDiff_two {α : Type} [DecidableEq α] (s t : Finset α) (x : α → ZMod 2) :
    ∑ a ∈ s ∆ t, x a = ∑ a ∈ s, x a + ∑ a ∈ t, x a := by
  have hd : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have h1 := sum_inter_add_sum_sdiff s t x
  have h2 := sum_inter_add_sum_sdiff t s x
  have h3 : ∀ y : ZMod 2, y + y = 0 := by decide
  rw [symmDiff_def, sup_eq_union, sum_union hd, ← h1, ← h2, inter_comm t s]
  linear_combination -(h3 (∑ a ∈ s ∩ t, x a))

theorem value_add (w w' : Wire I G m) (x : I → ZMod 2) (g : G → ZMod 2) (o : Fin m → ZMod 2) :
    (w + w').value x g o = w.value x g o + w'.value x g o := by
  simp only [value, add_inputs, add_gates, add_pub, sum_symmDiff_two, Pi.add_apply]
  ring

omit [DecidableEq I] [DecidableEq G] in
theorem mem_owners {S : Type} [DecidableEq S] {owner : I → S} {group : G → Finset S}
    {w : Wire I G m} {s : S} :
    s ∈ w.owners owner group ↔ (∃ a ∈ w.inputs, owner a = s) ∨ ∃ l ∈ w.gates, s ∈ group l := by
  simp [owners]

end Wire

namespace Program

variable {S I G : Type} [DecidableEq S] {m : ℕ} (p : Program S I G m)

theorem mem_owners {w : Wire I G m} {s : S} :
    s ∈ p.owners w ↔ (∃ a ∈ w.inputs, p.owner a = s) ∨ ∃ l ∈ w.gates, s ∈ p.group l :=
  Wire.mem_owners

theorem group_subset_owners {w : Wire I G m} {l : G} (h : l ∈ w.gates) : p.group l ⊆ p.owners w :=
  fun _ hs => p.mem_owners.2 (Or.inr ⟨l, h, hs⟩)

theorem left_subset (l : G) : p.owners (p.left l) ⊆ p.group l :=
  subset_union_left.trans (p.holds l)

theorem right_subset (l : G) : p.owners (p.right l) ⊆ p.group l :=
  subset_union_right.trans (p.holds l)

/-- A gate's group holds the group of each gate that it reads. -/
theorem Reads.group_subset {l' l : G} (h : p.Reads l' l) : p.group l ⊆ p.group l' := by
  have step : ∀ a b : G, (b ∈ (p.left a).gates ∨ b ∈ (p.right a).gates) → p.group b ⊆ p.group a := by
    rintro a b (h | h)
    · exact (p.group_subset_owners h).trans (p.left_subset a)
    · exact (p.group_subset_owners h).trans (p.right_subset a)
  induction h with
  | single h => exact step _ _ h
  | tail _ h ih => exact (step _ _ h).trans ih

end Program

section Adder

variable {S I G : Type} [DecidableEq S] [DecidableEq I] [DecidableEq G] {m : ℕ}

theorem carry_succ (gate : ℕ → G) (short : ℕ → Option (Fin m)) (i : ℕ) :
    (carry gate short (i + 1) : Wire I G m) = base gate short i + .ofGate (gate i) := rfl

theorem carry_gates {gate : ℕ → G} {short : ℕ → Option (Fin m)} {i : ℕ} {l : G}
    (h : l ∈ (carry gate short i : Wire I G m).gates) : ∃ j < i, gate j = l := by
  induction i with
  | zero => simp [carry, Wire.ofInputs] at h
  | succ i ih =>
    rcases Wire.gates_add h with h | h
    · cases hs : short i with
      | none =>
        rw [hs] at h
        obtain ⟨j, hj, e⟩ := ih h
        exact ⟨j, by omega, e⟩
      | some k =>
        rw [hs] at h
        simp [Wire.bar] at h
    · exact ⟨i, by omega, (by simpa [Wire.ofGate] using h : l = gate i).symm⟩

theorem base_gates {gate : ℕ → G} {short : ℕ → Option (Fin m)} {i : ℕ} {l : G}
    (h : l ∈ (base gate short i : Wire I G m).gates) : ∃ j < i, gate j = l := by
  unfold base at h
  cases hs : short i with
  | none =>
    rw [hs] at h
    exact carry_gates h
  | some k =>
    rw [hs] at h
    simp [Wire.bar] at h

theorem carry_inputs (gate : ℕ → G) (short : ℕ → Option (Fin m)) (i : ℕ) :
    (carry gate short i : Wire I G m).inputs = ∅ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases hs : short i with
    | none => simp [carry, hs, ih, Wire.ofGate]
    | some k => simp [carry, hs, Wire.bar, Wire.ofGate]

theorem base_inputs (gate : ℕ → G) (short : ℕ → Option (Fin m)) (i : ℕ) :
    (base gate short i : Wire I G m).inputs = ∅ := by
  unfold base
  cases short i with
  | none => exact carry_inputs gate short i
  | some k => rfl

namespace AdderTree

/-- The gate `g` stands at place `i` of some node of the tree. -/
def At : AdderTree S I G → G → ℕ → Prop
  | leaf _ _, _, _ => False
  | node gate l r, g, i => gate i = g ∨ l.At g i ∨ r.At g i

omit [DecidableEq S] in
theorem sum_gates {t : AdderTree S I G} {short : ℕ → Option (Fin m)} {i : ℕ} {g : G}
    (h : g ∈ (t.sum short i).gates) : ∃ j < i, t.At g j := by
  induction t generalizing short with
  | leaf s bit => simp [sum, Wire.ofInputs] at h
  | node gate l r ihl ihr =>
    rcases Wire.gates_add h with h | h
    · rcases Wire.gates_add h with h | h
      · obtain ⟨j, hj, e⟩ := ihl h
        exact ⟨j, hj, Or.inr (Or.inl e)⟩
      · obtain ⟨j, hj, e⟩ := ihr h
        exact ⟨j, hj, Or.inr (Or.inr e)⟩
    · obtain ⟨j, hj, e⟩ := carry_gates h
      exact ⟨j, hj, Or.inl e⟩

omit [DecidableEq S] in
theorem sum_inputs_sub {t : AdderTree S I G} {short : ℕ → Option (Fin m)} {i : ℕ} {a : I}
    (h : a ∈ (t.sum short i).inputs) : a ∈ t.bits i := by
  induction t generalizing short with
  | leaf s bit => simpa [sum, Wire.ofInputs, bits] using h
  | node gate l r ihl ihr =>
    rcases Wire.inputs_add h with h | h
    · rcases Wire.inputs_add h with h | h
      · exact List.mem_append_left _ (ihl h)
      · exact List.mem_append_right _ (ihr h)
    · simp [carry_inputs] at h

omit [DecidableEq S] in
theorem sum_inputs {t : AdderTree S I G} {short : ℕ → Option (Fin m)} {i : ℕ} (hn : (t.bits i).Nodup)
    {a : I} (h : a ∈ t.bits i) : a ∈ (t.sum short i).inputs := by
  induction t generalizing short with
  | leaf s bit => simpa [sum, Wire.ofInputs, bits] using h
  | node gate l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append.1 hn
    simp only [sum, Wire.add_inputs, carry_inputs, mem_symmDiff, notMem_empty, not_false_eq_true,
      and_true, false_and, or_false]
    rcases List.mem_append.1 h with h | h
    · exact Or.inl ⟨ihl hl h, fun h' => hd a h a (sum_inputs_sub h') rfl⟩
    · exact Or.inr ⟨ihr hr h, fun h' => hd a (sum_inputs_sub h') a h rfl⟩

omit [DecidableEq S] [DecidableEq I] [DecidableEq G] in
theorem At.mem_gates {t : AdderTree S I G} {n j : ℕ} {g : G} (h : t.At g j) (hj : j + 1 < n) :
    g ∈ t.gates n := by
  induction t with
  | leaf s bit => exact h.elim
  | node gate l r ihl ihr =>
    simp only [gates, List.mem_append, List.mem_map, List.mem_range]
    rcases h with h | h | h
    · exact Or.inl ⟨j, by omega, h⟩
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

omit [DecidableEq S] [DecidableEq I] [DecidableEq G] in
/-- What distinct names of gates give at a node. -/
theorem apart_node {gate : ℕ → G} {l r : AdderTree S I G} {n : ℕ} (hn : ((node gate l r).gates n).Nodup) :
    (l.gates n).Nodup ∧ (r.gates n).Nodup ∧
      (∀ i j, i + 1 < n → j + 1 < n → gate i = gate j → i = j) ∧
      (∀ i j, i + 1 < n → j + 1 < n → ¬ l.At (gate i) j) ∧
      (∀ i j, i + 1 < n → j + 1 < n → ¬ r.At (gate i) j) ∧
      (∀ g i j, i + 1 < n → j + 1 < n → l.At g i → ¬ r.At g j) := by
  obtain ⟨h0, hlr, hd⟩ := List.nodup_append.1 hn
  obtain ⟨hl, hr, hd'⟩ := List.nodup_append.1 hlr
  have hm : ∀ i, i + 1 < n → gate i ∈ (List.range (n - 1)).map gate := fun i hi =>
    List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩
  refine ⟨hl, hr, fun i j hi hj e => ?_, fun i j hi hj h => ?_, fun i j hi hj h => ?_,
    fun g i j hi hj h h' => ?_⟩
  · exact List.inj_on_of_nodup_map h0 (List.mem_range.2 (by omega)) (List.mem_range.2 (by omega)) e
  · exact hd _ (hm i hi) _ (List.mem_append_left _ (h.mem_gates hj)) rfl
  · exact hd _ (hm i hi) _ (List.mem_append_right _ (h.mem_gates hj)) rfl
  · exact hd' _ (h.mem_gates hi) _ (h'.mem_gates hj) rfl

omit [DecidableEq S] [DecidableEq I] [DecidableEq G] in
theorem At.unique {t : AdderTree S I G} {n i j : ℕ} {g : G} (hn : (t.gates n).Nodup) (h : t.At g i)
    (h' : t.At g j) (hi : i + 1 < n) (hj : j + 1 < n) : i = j := by
  induction t with
  | leaf s bit => exact h.elim
  | node gate l r ihl ihr =>
    obtain ⟨hl, hr, h1, h2, h3, h4⟩ := apart_node hn
    rcases h with h | h | h <;> rcases h' with h' | h' | h'
    · exact h1 i j hi hj (h.trans h'.symm)
    · exact absurd (h ▸ h') (h2 i j hi hj)
    · exact absurd (h ▸ h') (h3 i j hi hj)
    · exact absurd (h' ▸ h) (h2 j i hj hi)
    · exact ihl hl h h'
    · exact absurd h' (h4 g i j hi hj h)
    · exact absurd (h' ▸ h) (h3 j i hj hi)
    · exact absurd h (h4 g j i hj hi h')
    · exact ihr hr h h'

variable {p : Program S I G m} {n : ℕ}

/-- The operands of a gate hold gates of lower places alone. -/
theorem Wired.step {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short) {g g' : G}
    {j : ℕ} (h : t.At g j) (hj : j + 1 < n)
    (hr : g' ∈ (p.left g).gates ∨ g' ∈ (p.right g).gates) : ∃ j' < j, t.At g' j' := by
  induction t generalizing short with
  | leaf s bit => exact h.elim
  | node gate l r ihl ihr =>
    obtain ⟨wl, wr, wg⟩ := hw
    rcases h with h | h | h
    · subst h
      obtain ⟨e1, e2, -⟩ := wg j hj
      rw [e1, e2] at hr
      rcases hr with hr | hr <;> rcases Wire.gates_add hr with hr | hr
      · obtain ⟨j', hj', e⟩ := sum_gates hr
        exact ⟨j', hj', Or.inr (Or.inl e)⟩
      · obtain ⟨j', hj', e⟩ := base_gates hr
        exact ⟨j', hj', Or.inl e⟩
      · obtain ⟨j', hj', e⟩ := sum_gates hr
        exact ⟨j', hj', Or.inr (Or.inr e)⟩
      · obtain ⟨j', hj', e⟩ := base_gates hr
        exact ⟨j', hj', Or.inl e⟩
    · obtain ⟨j', hj', e⟩ := ihl wl h
      exact ⟨j', hj', Or.inr (Or.inl e)⟩
    · obtain ⟨j', hj', e⟩ := ihr wr h
      exact ⟨j', hj', Or.inr (Or.inr e)⟩

/-- A gate reads gates of its tree at lower places alone. -/
theorem Wired.reads {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short) {g g' : G}
    {j : ℕ} (h : t.At g j) (hj : j + 1 < n) (hr : p.Reads g g') : ∃ j' < j, t.At g' j' := by
  induction hr with
  | single hr => exact hw.step h hj hr
  | tail _ hr ih =>
    obtain ⟨j', hj', e⟩ := ih
    obtain ⟨j'', hj'', e'⟩ := hw.step e (by omega) hr
    exact ⟨j'', by omega, e'⟩

theorem Wired.group_subset {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short)
    {g : G} {j : ℕ} (h : t.At g j) (hj : j + 1 < n) : p.group g ⊆ t.signers := by
  induction t generalizing short with
  | leaf s bit => exact h.elim
  | node gate l r ihl ihr =>
    obtain ⟨wl, wr, wg⟩ := hw
    rcases h with h | h | h
    · subst h
      exact (wg j hj).2.2.subset
    · exact (ihl wl h).trans subset_union_left
    · exact (ihr wr h).trans subset_union_right

theorem Wired.owner_mem {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short)
    {i : ℕ} (hi : i < n) {a : I} (h : a ∈ t.bits i) : p.owner a ∈ t.signers := by
  induction t generalizing short with
  | leaf s bit =>
    obtain rfl : a = bit i := by simpa [bits] using h
    exact mem_singleton.2 (hw i hi)
  | node gate l r ihl ihr =>
    rcases List.mem_append.1 h with h | h
    · exact mem_union_left _ (ihl hw.1 h)
    · exact mem_union_right _ (ihr hw.2.1 h)

theorem Wired.exists_bit {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short)
    {i : ℕ} (hi : i < n) {s : S} (h : s ∈ t.signers) : ∃ a ∈ t.bits i, p.owner a = s := by
  induction t generalizing short with
  | leaf s' bit =>
    obtain rfl : s = s' := mem_singleton.1 h
    exact ⟨bit i, by simp [bits], hw i hi⟩
  | node gate l r ihl ihr =>
    rcases mem_union.1 h with h | h
    · obtain ⟨a, ha, e⟩ := ihl hw.1 h
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · obtain ⟨a, ha, e⟩ := ihr hw.2.1 h
      exact ⟨a, List.mem_append_right _ ha, e⟩

/-- Each signer below a half owns the operand that holds the sum bit of this half. -/
theorem Wired.owns_operand {t : AdderTree S I G} (hw : t.Wired p n full) {i : ℕ} (hi : i < n)
    (hb : (t.bits i).Nodup) (gate : ℕ → G) (short : ℕ → Option (Fin m)) :
    t.signers ⊆ p.owners (t.sum full i + base gate short i) := by
  intro s hs
  obtain ⟨a, ha, e⟩ := hw.exists_bit hi hs
  refine p.mem_owners.2 (Or.inl ⟨a, ?_, e⟩)
  rw [Wire.add_inputs, base_inputs, mem_symmDiff]
  exact Or.inl ⟨sum_inputs hb ha, notMem_empty a⟩

/-- The gate of the lowest node that holds `W`, at the place below the output. -/
theorem Wired.lowest {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short)
    {j : ℕ} (hj : j + 1 < n) (hb : (t.bits j).Nodup) (hn : (t.gates n).Nodup) {H W : Finset S}
    (hH : W ⊆ H) (hW : W ⊆ t.signers) (h2 : 2 ≤ W.card) :
    ∃ g, t.At g j ∧ g ∈ (t.sum short (j + 1)).gates ∧ W ⊆ p.group g ∧
      ∀ a ∈ W, ∀ b ∈ W, (p.graph g H).Reachable a b := by
  induction t generalizing short with
  | leaf s bit =>
    have := card_le_card hW
    simp only [signers, card_singleton] at this
    omega
  | node gate l r ihl ihr =>
    obtain ⟨wl, wr, wg⟩ := hw
    obtain ⟨bl, br, -⟩ := List.nodup_append.1 hb
    obtain ⟨hl, hr, h1, h2', h3, h4⟩ := apart_node hn
    by_cases cl : W ⊆ l.signers
    · obtain ⟨g, ha, hg, hrest⟩ := ihl wl bl hl cl
      refine ⟨g, Or.inr (Or.inl ha), ?_, hrest⟩
      refine Wire.gates_add_left (Wire.gates_add_left hg fun h => ?_) fun h => ?_
      · obtain ⟨j', hj', e⟩ := sum_gates h
        exact h4 g j j' hj (by omega) ha e
      · obtain ⟨j', hj', e⟩ := carry_gates h
        exact h2' j' j (by omega) hj (e ▸ ha)
    by_cases cr : W ⊆ r.signers
    · obtain ⟨g, ha, hg, hrest⟩ := ihr wr br hr cr
      refine ⟨g, Or.inr (Or.inr ha), ?_, hrest⟩
      refine Wire.gates_add_left (Wire.gates_add_right (fun h => ?_) hg) fun h => ?_
      · obtain ⟨j', hj', e⟩ := sum_gates h
        exact h4 g j' j (by omega) hj e ha
      · obtain ⟨j', hj', e⟩ := carry_gates h
        exact h3 j' j (by omega) hj (e ▸ ha)
    obtain ⟨e1, e2, e3⟩ := wg j hj
    refine ⟨gate j, Or.inl rfl, ?_, e3 ▸ hW, ?_⟩
    · refine Wire.gates_add_right (fun h => ?_) ?_
      · rcases Wire.gates_add h with h | h
        · obtain ⟨j', hj', e⟩ := sum_gates h
          exact h2' j j' hj (by omega) e
        · obtain ⟨j', hj', e⟩ := sum_gates h
          exact h3 j j' hj (by omega) e
      · rw [carry_succ]
        refine Wire.gates_add_right (fun h => ?_) (by simp [Wire.ofGate])
        obtain ⟨j', hj', e⟩ := base_gates h
        have := h1 j' j (by omega) hj e
        omega
    · obtain ⟨u, huW, hul⟩ := not_subset.1 cl
      obtain ⟨v, hvW, hvr⟩ := not_subset.1 cr
      have hur : u ∈ r.signers := (mem_union.1 (hW huW)).resolve_left hul
      have hvl : v ∈ l.signers := (mem_union.1 (hW hvW)).resolve_right hvr
      have edge : ∀ a ∈ W, ∀ b ∈ W, a ∈ l.signers → b ∈ r.signers → a ≠ b →
          (p.graph (gate j) H).Adj a b := by
        intro a ha b hb' hal hbr hne
        refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨mem_inter.2 ⟨?_, hH ha⟩,
          mem_inter.2 ⟨?_, hH hb'⟩⟩⟩
        · rw [e1]
          exact wl.owns_operand (by omega) bl gate short hal
        · rw [e2]
          exact wr.owns_operand (by omega) br gate short hbr
      have toU : ∀ a ∈ W, (p.graph (gate j) H).Reachable a u := by
        intro a ha
        rcases mem_union.1 (hW ha) with h | h
        · exact (edge a ha u huW h hur fun e => hul (e ▸ h)).reachable
        · exact (edge v hvW a ha hvl h fun e => hvr (e ▸ h)).reachable.symm.trans
            (edge v hvW u huW hvl hur fun e => hul (e ▸ hvl)).reachable
      exact fun a ha b hb' => (toU a ha).trans (toU b hb').symm

end AdderTree

end Adder

theorem treesMeetO : TreesMeetO := by
  intro S I G T _ _ _ m p f hw ha ho hu H k h2
  have gatesOf : ∀ k τ i, f.place k = some (τ, i) →
      1 ≤ i ∧ i < f.width τ ∧ (p.out k).gates = ((f.tree τ).sum (f.short τ) i).gates ∧
        p.owners (p.out k) ⊆ (f.tree τ).signers := by
    intro k τ i hk
    have := ho k
    rw [hk] at this
    obtain ⟨h1, hi, s, hs, e⟩ := this
    have eg : (p.out k).gates = ((f.tree τ).sum (f.short τ) i).gates := by
      rw [e]
      simp [Wire.ofInputs]
    refine ⟨h1, hi, eg, fun a h => ?_⟩
    rcases p.mem_owners.1 h with ⟨b, hb, rfl⟩ | ⟨l, hl, hal⟩
    · rw [e] at hb
      rcases Wire.inputs_add hb with hb | hb
      · exact (hw τ).1.owner_mem hi (AdderTree.sum_inputs_sub hb)
      · exact hs b hb
    · rw [eg] at hl
      obtain ⟨j, hj, hat⟩ := AdderTree.sum_gates hl
      exact (hw τ).1.group_subset hat (by omega) hal
  have single : ∀ k, f.place k = none → (p.owners (p.out k)).card ≤ 1 := by
    intro k hk
    have := ho k
    rwa [hk] at this
  cases hk : f.place k with
  | none =>
    have := single k hk
    have := card_le_card (inter_subset_left (s₁ := p.owners (p.out k)) (s₂ := H))
    omega
  | some τi =>
    obtain ⟨τ, i⟩ := τi
    obtain ⟨h1, hi, eg, hown⟩ := gatesOf k τ i hk
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨g, hat, hg, hin, hjoin⟩ := (hw τ).1.lowest hi (ha.1 τ j (by omega)) (ha.2.1 τ)
      (H := H) (W := p.owners (p.out k) ∩ H) inter_subset_right (inter_subset_left.trans hown) h2
    refine ⟨g, eg ▸ hg, hin, hjoin, fun l' hl' _ hr => ?_, fun k' hk' l' hl' => ?_⟩
    · rw [eg] at hl'
      obtain ⟨j', hj', hat'⟩ := AdderTree.sum_gates hl'
      obtain ⟨j'', hj'', hat''⟩ := (hw τ).1.reads hat' (by omega) hr
      have := hat.unique (ha.2.1 τ) hat'' hi (by omega)
      omega
    · suffices h : ¬ (l' = g ∨ p.Reads l' g) from ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      intro h
      cases hp : f.place k' with
      | none =>
        have hsub : p.group g ⊆ p.group l' := by
          rcases h with rfl | h
          · exact Subset.rfl
          · exact h.group_subset
        have := card_le_card (hin.trans (hsub.trans (p.group_subset_owners hl')))
        have := single k' hp
        omega
      | some τi' =>
        obtain ⟨τ', i'⟩ := τi'
        obtain ⟨-, hi', eg', -⟩ := gatesOf k' τ' i' hp
        rw [eg'] at hl'
        obtain ⟨j', hj', hat'⟩ := AdderTree.sum_gates hl'
        obtain ⟨j'', hj'', hat''⟩ : ∃ j'' ≤ j', (f.tree τ').At g j'' := by
          rcases h with rfl | h
          · exact ⟨j', le_rfl, hat'⟩
          · obtain ⟨j'', hj'', e⟩ := (hw τ').1.reads hat' (by omega) h
            exact ⟨j'', hj''.le, e⟩
        by_cases e : τ' = τ
        · subst e
          have := hu k' k τ' i' (j + 1) hk' hp hk
          have := hat.unique (ha.2.1 τ') hat'' hi (by omega)
          omega
        · exact ha.2.2 τ' τ e (hat''.mem_gates (by omega)) (hat.mem_gates hi)

theorem oneSigner : OneSigner := by
  intro S I G _ m p h k h2
  have := card_le_card (inter_subset_right (s₁ := p.owners (p.out k)) (s₂ := {h}))
  rw [card_singleton] at this
  omega

theorem sameComponents : SameComponents := by
  rintro S I G _ m p H l ⟨i, hi⟩ j
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨hi, .refl _⟩
    | @tail a b _ hab ih =>
      obtain ⟨ha, hr⟩ := ih
      obtain ⟨hne, hab⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
      have hb : b ∈ p.group l ∩ H := by
        rcases hab with ⟨-, h⟩ | ⟨h, -⟩
        · exact inter_subset_inter_right (p.right_subset l) h
        · exact inter_subset_inter_right (p.left_subset l) h
      refine ⟨hb, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
      simp only [mem_subtype]
      exact hab.imp (fun h => ⟨(mem_inter.1 h.1).1, (mem_inter.1 h.2).1⟩)
        fun h => ⟨(mem_inter.1 h.1).1, (mem_inter.1 h.2).1⟩
  · rintro ⟨hj, h⟩
    refine h.map (G' := p.graph l H) ⟨Subtype.val, fun {a b} hab => ?_⟩
    obtain ⟨hne, hab⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (Subtype.ext h), ?_⟩
    have ha := (mem_inter.1 a.2).2
    have hb := (mem_inter.1 b.2).2
    exact hab.imp (fun h => ⟨mem_inter.2 ⟨mem_subtype.1 h.1, ha⟩, mem_inter.2 ⟨mem_subtype.1 h.2, hb⟩⟩)
      fun h => ⟨mem_inter.2 ⟨mem_subtype.1 h.1, hb⟩, mem_inter.2 ⟨mem_subtype.1 h.2, ha⟩⟩

theorem oneComponent : OneComponent := by
  intro S I G _ m p H k l hs hne
  have e : p.group l ∩ H = p.owners (p.out k) ∩ H :=
    Subset.antisymm (inter_subset_inter_right (p.group_subset_owners hs.summand))
      (subset_inter hs.within inter_subset_right)
  refine ⟨e, ?_⟩
  obtain ⟨a, ha⟩ := hne
  have : Nonempty {x // x ∈ p.group l ∩ H} := ⟨⟨a, e ▸ ha⟩⟩
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
  obtain ⟨_, h⟩ := (sameComponents S I G m p H l ⟨i, hi⟩ j).1 (hs.joined i (e ▸ hi) j (e ▸ hj))
  exact h

/-! ## The sums -/

/-- The carry into place `i` of the sum of two numbers. -/
def carryOf (X Y i : ℕ) : ℕ := (X % 2 ^ i + Y % 2 ^ i) / 2 ^ i

theorem add_div_pow (X Y i : ℕ) : (X + Y) / 2 ^ i = X / 2 ^ i + Y / 2 ^ i + carryOf X Y i := by
  have hp : 0 < 2 ^ i := by positivity
  have e : X + Y = (X % 2 ^ i + Y % 2 ^ i) + 2 ^ i * (X / 2 ^ i + Y / 2 ^ i) := by
    have := Nat.mod_add_div X (2 ^ i)
    have := Nat.mod_add_div Y (2 ^ i)
    rw [mul_add]
    omega
  rw [e, Nat.add_mul_div_left _ _ hp, carryOf, add_comm]

theorem carryOf_le (X Y i : ℕ) : carryOf X Y i ≤ 1 := by
  have hp : 0 < 2 ^ i := by positivity
  have := Nat.mod_lt X hp
  have := Nat.mod_lt Y hp
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp).2 (by omega))

theorem carryOf_succ (X Y i : ℕ) :
    carryOf X Y (i + 1) = (carryOf X Y i + (X / 2 ^ i % 2 + Y / 2 ^ i % 2)) / 2 := by
  have hp : 0 < 2 ^ i := by positivity
  unfold carryOf
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ, ← Nat.div_div_eq_div_mul,
    ← Nat.add_mul_div_left _ _ hp]
  congr 2
  ring

/-- Both forms of the carry give the carry of the integers. -/
theorem carryOf_cast (X Y i : ℕ) (β : ZMod 2)
    (hβ : β = carryOf X Y i ∨
      β = ((X / 2 ^ i : ℕ) : ZMod 2) + ((Y / 2 ^ i : ℕ) : ZMod 2) + carryOf X Y i + 1) :
    β + (((X / 2 ^ i : ℕ) : ZMod 2) + β) * (((Y / 2 ^ i : ℕ) : ZMod 2) + β)
      = carryOf X Y (i + 1) := by
  rw [carryOf_succ, ← ZMod.natCast_mod (X / 2 ^ i) 2, ← ZMod.natCast_mod (Y / 2 ^ i) 2] at *
  have hc := carryOf_le X Y i
  have hx : X / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hy : Y / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize carryOf X Y i = c at *
  generalize X / 2 ^ i % 2 = u at *
  generalize Y / 2 ^ i % 2 = v at *
  rcases hβ with rfl | rfl <;> interval_cases c <;> interval_cases u <;> interval_cases v <;> decide

theorem digits_lt (d : ℕ → ZMod 2) (n : ℕ) : ∑ i ∈ range n, (d i).val * 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (d n).val * 2 ^ n ≤ 1 * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (ZMod.val_lt (d n)))
    rw [sum_range_succ, pow_succ]
    omega

theorem digits_bit (d : ℕ → ZMod 2) {n i : ℕ} (hi : i < n) :
    (((∑ j ∈ range n, (d j).val * 2 ^ j) / 2 ^ i : ℕ) : ZMod 2) = d i := by
  have hp : 0 < 2 ^ i := by positivity
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · obtain ⟨e, rfl⟩ : ∃ e, n = i + (e + 1) := ⟨n - i - 1, by omega⟩
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [show (d (i + (e + 1))).val * 2 ^ (i + (e + 1))
          = 2 ^ i * ((d (i + (e + 1))).val * 2 ^ e * 2) by ring,
        Nat.add_mul_div_left _ _ hp, Nat.cast_add, ih h]
      simp [h2]
    · rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (digits_lt d i), zero_add,
        ZMod.natCast_zmod_val]

theorem AdderTree.Wired.adds {S I G : Type} [DecidableEq S] [DecidableEq I] [DecidableEq G] {m n : ℕ}
    {p : Program S I G m} {x : I → ZMod 2} {g : G → ZMod 2} {o : Fin m → ZMod 2} (hr : p.Run x g o)
    {t : AdderTree S I G} {short : ℕ → Option (Fin m)} (hw : t.Wired p n short)
    (hs : ∀ i k, short i = some k → o k = (t.sum short i).value x g o) {i : ℕ} (hi : i < n) :
    (t.sum short i).value x g o = ((t.total n x / 2 ^ i : ℕ) : ZMod 2) := by
  induction t generalizing short i with
  | leaf s bit =>
    rw [AdderTree.total, digits_bit (fun j => x (bit j)) hi]
    simp [AdderTree.sum, Wire.value, Wire.ofInputs]
  | node gate l r ihl ihr =>
    obtain ⟨wl, wr, wg⟩ := hw
    have hl : ∀ j < n, (l.sum full j).value x g o = ((l.total n x / 2 ^ j : ℕ) : ZMod 2) :=
      fun j hj => ihl wl (fun _ _ h => by cases h) hj
    have hr' : ∀ j < n, (r.sum full j).value x g o = ((r.total n x / 2 ^ j : ℕ) : ZMod 2) :=
      fun j hj => ihr wr (fun _ _ h => by cases h) hj
    have hc : ∀ j < n, (carry gate short j : Wire I G m).value x g o
        = carryOf (l.total n x) (r.total n x) j := by
      intro j hj
      induction j with
      | zero => simp [carry, Wire.value, Wire.ofInputs, carryOf, Nat.mod_one]
      | succ j ih =>
        obtain ⟨e1, e2, -⟩ := wg j hj
        have hg : (Wire.ofGate (gate j) : Wire I G m).value x g o = g (gate j) := by
          simp [Wire.value, Wire.ofGate]
        rw [carry_succ, Wire.value_add, hg, hr.gate, e1, e2, Wire.value_add, Wire.value_add,
          hl j (by omega), hr' j (by omega)]
        refine carryOf_cast _ _ _ _ ?_
        unfold base
        cases hj' : short j with
        | none => exact Or.inl (ih (by omega))
        | some k =>
          right
          have := hs j k hj'
          rw [AdderTree.sum, Wire.value_add, Wire.value_add, hl j (by omega), hr' j (by omega),
            ih (by omega)] at this
          simp [Wire.value, Wire.bar, this]
    rw [AdderTree.sum, Wire.value_add, Wire.value_add, hl i hi, hr' i hi, hc i hi, AdderTree.total,
      add_div_pow, Nat.cast_add, Nat.cast_add]

theorem adds : Adds := by
  intro S I G T _ _ _ m p f hw x g o hr τ i hi
  exact (hw τ).1.adds hr (fun i k h => by rw [hr.out k, (hw τ).2 i k h]) hi

end PackedAdder
