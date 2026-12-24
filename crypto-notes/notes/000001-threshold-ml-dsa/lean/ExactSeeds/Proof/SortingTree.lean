import ExactSeeds.Proof.SortingForms
/-! # The tree of counts: prefixes, the total and the offsets -/
namespace ExactSeeds.Proof.Sorter
open Finset ExactSeeds.Sorter
open scoped BigOperators

section Prefixes
variable {cap : ℕ → ℕ} {child : ℕ → Row} {S N : ℕ → ℕ}
theorem prefixes_good (h0 : S 0 = 0) (hS : ∀ k, S (k + 1) = S k + N k) (k : ℕ) (hc : ∀ i < k, child i = only (N i))
    (hcap : ∀ i < k, S (i + 1) ≤ cap i) : prefixes cap child k = only (S k) := by
  induction k with
  | zero => rw [h0]; exact unit_eq
  | succ k ih =>
    rw [prefixes, ih (fun i hi => hc i (by omega)) fun i hi => hcap i (by omega), hc k (by omega), conv_only, ← hS,
      if_pos (hcap k (by omega))]
theorem prefixes_bad (h0 : S 0 = 0) (hS : ∀ k, S (k + 1) = S k + N k) {G : ℕ → Prop} (hc : ∀ i, G i → child i = only (N i))
    (hb : ∀ i, ¬ G i → child i = 0) (k : ℕ) (h : ¬ ∀ i < k, G i ∧ S (i + 1) ≤ cap i) : prefixes cap child k = 0 := by
  induction k with
  | zero => exact absurd (fun i hi => by omega) h
  | succ k ih =>
    rw [prefixes]
    by_cases hk : ∀ i < k, G i ∧ S (i + 1) ≤ cap i
    · by_cases hG : G k
      · rw [prefixes_good h0 hS k (fun i hi => hc i (hk i hi).1) fun i hi => (hk i hi).2, hc k hG, conv_only, ← hS, if_neg]
        intro hle
        refine h fun i hi => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [hk i hi, ⟨hG, hle⟩]
      · rw [hb k hG, conv_zero_right]
    · rw [ih hk, conv_zero_left]
end Prefixes

/-- The number of flags among `len` places from `a` on. -/
def span (φ : Row) (a len : ℕ) : ℕ := ones (fun t => φ (a + t)) len
theorem span_zero (φ : Row) (a : ℕ) : span φ a 0 = 0 := ones_zero _
theorem span_add (φ : Row) (a x y : ℕ) : span φ a (x + y) = span φ a x + span φ (a + x) y := by
  simp only [span, ones_add, add_assoc]
theorem ones_span (φ : Row) (a x : ℕ) : ones φ (a + x) = ones φ a + span φ a x := ones_add φ a x
theorem span_mono (φ : Row) (a : ℕ) {x y : ℕ} (h : x ≤ y) : span φ a x ≤ span φ a y := ones_mono _ h
theorem blocks_nil : blocks [] = 1 := rfl
theorem blocks_cons (m c : ℕ) (L : List (ℕ × ℕ)) : blocks ((m, c) :: L) = m * blocks L := rfl

section Node
variable (block : ℕ) (φ : Row)
/-- No cap is passed at node `u` or under it. -/
def Good : List (ℕ × ℕ) → ℕ → Prop
  | [], u => span φ (8 * u) 8 ≤ block
  | (m, c) :: L, u => (∀ k < m, Good L (m * u + k)) ∧ span φ (8 * blocks L * (m * u)) (8 * blocks L * m) ≤ c
/-- The counts of the blocks. -/
def leaves (b : ℕ) : Row := count block fun t => φ (8 * b + t)
variable {block φ}

theorem span_step (B a k : ℕ) : span φ (B * a) (B * (k + 1)) = span φ (B * a) (B * k) + span φ (B * (a + k)) B := by
  rw [mul_add, mul_one, span_add, mul_add]
theorem node_spec (L : List (ℕ × ℕ)) (u : ℕ) :
    (Good block φ L u → node (leaves block φ) L u = only (span φ (8 * blocks L * u) (8 * blocks L))) ∧
    (¬ Good block φ L u → node (leaves block φ) L u = 0) := by
  induction L generalizing u with
  | nil =>
    simp only [Good, node, leaves, count_eq, blocks_nil, mul_one]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    have h0 : span φ (8 * blocks L * (m * u)) (8 * blocks L * 0) = 0 := span_zero _ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [node, prefixes_good (S := fun k => span φ (8 * blocks L * (m * u)) (8 * blocks L * k)) h0
        (fun k => span_step _ _ k) m (fun i hi => (ih _).1 (h.1 i hi))
        fun i hi => (span_mono _ _ (Nat.mul_le_mul_left _ hi)).trans h.2, blocks_cons]
      congr 2 <;> ring
    · refine prefixes_bad (S := fun k => span φ (8 * blocks L * (m * u)) (8 * blocks L * k)) h0
        (fun k => span_step _ _ k) (fun i => (ih _).1) (fun i => (ih _).2) m fun hall => h ⟨fun k hk => (hall k hk).1, ?_⟩
      rcases m with _ | m
      · simp [span_zero]
      · exact (hall m (by omega)).2
theorem prefix_good {m c : ℕ} {L : List (ℕ × ℕ)} {u k : ℕ} (h : Good block φ ((m, c) :: L) u) (hk : k ≤ m) :
    prefixes (fun _ => c) (fun k => node (leaves block φ) L (m * u + k)) k =
      only (span φ (8 * blocks L * (m * u)) (8 * blocks L * k)) :=
  prefixes_good (S := fun k => span φ (8 * blocks L * (m * u)) (8 * blocks L * k)) (span_zero _ _)
    (fun k => span_step _ _ k) k (fun i hi => (node_spec L _).1 (h.1 i (by omega)))
    fun i hi => (span_mono _ _ (Nat.mul_le_mul_left _ (by omega))).trans h.2
/-- Each block under a node that passes no cap passes none. -/
theorem Good.leaf {L : List (ℕ × ℕ)} {b : ℕ} (hp : 0 < blocks L) (h : Good block φ L (b / blocks L)) :
    span φ (8 * b) 8 ≤ block := by
  induction L with
  | nil => simpa [blocks_nil, Good] using h
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    rw [blocks_cons] at hp h
    have hm : 0 < m := Nat.pos_of_mul_pos_right hp
    refine ih (Nat.pos_of_mul_pos_left hp) ?_
    have := h.1 (b / blocks L % m) (Nat.mod_lt _ hm)
    rwa [mul_comm m (blocks L), ← Nat.div_div_eq_div_mul, Nat.div_add_mod] at this

/-- The row of `N`, or zero above the cap. -/
def cut (cap N : ℕ) : Row := if N ≤ cap then only N else 0
theorem conv_cut (cap a b : ℕ) : conv cap (cut cap a) (only b) = cut cap (a + b) := by
  unfold cut
  by_cases h : a ≤ cap
  · rw [if_pos h, conv_only]
  · rw [if_neg h, if_neg (by omega), conv_zero_left]
theorem offset_good (cap b : ℕ) (L : List (ℕ × ℕ)) (hp : 0 < blocks L) (h : Good block φ L (b / blocks L)) :
    offset (leaves block φ) cap b L (cut cap (ones φ (8 * blocks L * (b / blocks L)))) = cut cap (ones φ (8 * b)) := by
  induction L with
  | nil => simp [offset, blocks_nil]
  | cons x L ih =>
    obtain ⟨m, c⟩ := x
    have hu : b / blocks ((m, c) :: L) = b / blocks L / m := by
      rw [blocks_cons, mul_comm, Nat.div_div_eq_div_mul]
    rw [hu] at h ⊢
    rw [blocks_cons] at hp
    have hm : 0 < m := Nat.pos_of_mul_pos_right hp
    have hv := Nat.div_add_mod (b / blocks L) m
    have hG := h.1 (b / blocks L % m) (Nat.mod_lt _ hm)
    rw [hv] at hG
    rw [offset, ← ih (Nat.pos_of_mul_pos_left hp) hG]
    congr 1
    have hw : 8 * blocks ((m, c) :: L) * (b / blocks L / m) = 8 * blocks L * (m * (b / blocks L / m)) := by
      rw [blocks_cons]; ring
    rw [hw]
    split_ifs with h0
    · rw [h0, add_zero] at hv; rw [hv]
    · rw [prefix_good h (Nat.mod_lt _ hm).le, conv_cut, ← ones_span, ← mul_add, hv]
end Node

section Root
variable (T : Layout) (φ : Row)
/-- No cap is passed. -/
def Fine : Prop := ∀ k < T.starts.length + 1,
  Good T.block φ T.inner k ∧ ones φ (8 * blocks T.inner * (k + 1)) ≤ T.late k
variable {T φ}
theorem ones_step (B k : ℕ) : ones φ (B * (k + 1)) = ones φ (B * k) + span φ (B * k) B := by
  rw [mul_add, mul_one, ones_span]
theorem size_eq : 8 * blocks T.inner * (T.starts.length + 1) = 8 * T.size := by rw [Layout.size]; ring
theorem late_last : T.late T.starts.length = T.slots := by simp [Layout.late]
theorem root_good (h : Fine T φ) {k : ℕ} (hk : k ≤ T.starts.length + 1) :
    T.root φ k = only (ones φ (8 * blocks T.inner * k)) :=
  prefixes_good (S := fun k => ones φ (8 * blocks T.inner * k)) (ones_zero _) (fun k => ones_step _ k) k
    (fun i hi => (node_spec _ _).1 (h i (by omega)).1) fun i hi => (h i (by omega)).2
theorem total_good (h : Fine T φ) : T.total φ = only (ones φ (8 * T.size)) := by
  rw [Layout.total, root_good h le_rfl, size_eq]
theorem Fine.le_slots (h : Fine T φ) : ones φ (8 * T.size) ≤ T.slots := by
  have := (h T.starts.length (by omega)).2
  rwa [size_eq, late_last] at this
theorem total_bad (h : ¬ Fine T φ) : T.total φ = 0 :=
  prefixes_bad (S := fun k => ones φ (8 * blocks T.inner * k)) (ones_zero _) (fun k => ones_step _ k)
    (fun _ => (node_spec _ _).1) (fun _ => (node_spec _ _).2) _ h
theorem ok_good (h : Fine T φ) : T.ok φ = 1 := by rw [Layout.ok, total_good h, upto_only, if_pos h.le_slots]
theorem ok_bad (h : ¬ Fine T φ) : T.ok φ = 0 := by rw [Layout.ok, total_bad h, upto_zero]
theorem ok_iff : T.ok φ = 1 ↔ Fine T φ :=
  ⟨fun h => by_contra fun hn => one_ne (h.symm.trans (ok_bad hn)), ok_good⟩
theorem child_lt {b : ℕ} (hb : b < T.size) : 0 < blocks T.inner ∧ b / blocks T.inner < T.starts.length + 1 := by
  have hp : 0 < blocks T.inner := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le b) hb)
  exact ⟨hp, (Nat.div_lt_iff_lt_mul hp).2 hb⟩
theorem leaf_good (h : Fine T φ) {b : ℕ} (hb : b < T.size) :
    span φ (8 * b) 8 ≤ T.block ∧ T.leaf φ b = only (span φ (8 * b) 8) := by
  have := (h _ (child_lt hb).2).1.leaf (child_lt hb).1
  exact ⟨this, by rw [Layout.leaf, count_eq]; exact if_pos this⟩
/-- The offsets are true on the entries that slots read. -/
theorem before_good (h : Fine T φ) {b : ℕ} (hb : b ≤ T.size) {i : ℕ} (hi : i < T.slots) :
    T.before φ b i = only (ones φ (8 * b)) i := by
  rcases hb.lt_or_eq with hb | rfl
  · obtain ⟨hp, hk⟩ := child_lt hb
    have hstart : (if b / blocks T.inner = 0 then unit else
        conv (min (T.slots - 1) (T.late (b / blocks T.inner))) unit (T.root φ (b / blocks T.inner))) =
        cut (min (T.slots - 1) (T.late (b / blocks T.inner))) (ones φ (8 * blocks T.inner * (b / blocks T.inner))) := by
      split_ifs with h0
      · rw [h0, mul_zero, ones_zero, cut, if_pos (Nat.zero_le _), unit_eq]
      · rw [root_good h hk.le, unit_eq, conv_only, zero_add, cut]
    have hlate : ones φ (8 * b) ≤ T.late (b / blocks T.inner) := by
      refine (ones_mono φ ?_).trans (h _ hk).2
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ b hp).le
    simp only [Layout.before, if_pos hb, hstart]
    rw [show T.leaf φ = leaves T.block φ from rfl, offset_good _ _ _ hp (h _ hk).1, cut]
    split_ifs with hc
    · rfl
    · have : ones φ (8 * b) ≠ i := by omega
      simp [only, this]
  · simp [Layout.before, total_good h]
end Root
end ExactSeeds.Proof.Sorter
