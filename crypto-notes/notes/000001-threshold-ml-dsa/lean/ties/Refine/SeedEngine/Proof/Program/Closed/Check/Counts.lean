import Refine.SeedEngine.Proof.Program.Closed.Base
/-! # The counts of blocks and of products -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

/-- The count of blocks lies from 2 to 8, and it is enough for left levels if eight blocks are. -/
theorem cutIn_spec {n : ℕ} (h : 1 < n) (left : ℕ) : 2 ≤ cutIn n left ∧ cutIn n left ≤ min 8 n ∧ (cutIn n left = min 8 n ∨ n ≤ cutIn n left ^ left) := by
  unfold cutIn
  cases e : (List.range' 2 (min 8 n - 2)).find? fun b => n ≤ b ^ left with
  | none => exact ⟨by simp; omega, le_rfl, .inl rfl⟩
  | some b =>
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    exact ⟨m.1, by show b ≤ _; omega, .inr (by simpa using List.find?_some e)⟩
theorem cutIn_zero {n : ℕ} (h : 1 < n) : cutIn n 0 = min 8 n := (cutIn_spec h 0).2.2.resolve_right (by simp; omega)
theorem cuts_le (k left n : ℕ) : (cuts k left n).length ≤ k := by
  induction k generalizing left n with
  | zero => simp [cuts]
  | succ k ih => rw [cuts]; split <;> simp [ih]
theorem blocksIn_le (P : Plan) (small whole : Ring) (pack levels : ℕ) : (blocksIn P small whole pack levels).length ≤ 66 := by
  simp only [blocksIn]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> first | omega | (have := cuts_le 64; exact Nat.succ_le_succ (by
    first | exact Nat.succ_le_succ (this _ _) | exact (this _ _).trans (by omega)))
theorem cuts_mem {k left n b : ℕ} (h : b ∈ cuts k left n) : 2 ≤ b ∧ b ≤ 8 := by
  induction k generalizing left n with
  | zero => simp [cuts] at h
  | succ k ih =>
    rw [cuts] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · have := cutIn_spec ‹_› left; omega
      · exact ih h
    · simp at h
theorem blocksIn_mem {P : Plan} {small whole : Ring} {pack levels b : ℕ} (h : b ∈ blocksIn P small whole pack levels) : 2 ≤ b ∧ b ≤ 8 := by
  simp only [blocksIn] at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil] at h
  all_goals first
    | (rcases h with rfl | rfl | h <;> first | omega | exact cuts_mem h)
    | (rcases h with rfl | h <;> first | omega | exact cuts_mem h)
theorem upto_le_iff {a b x : ℕ} (hb : 0 < b) : upto a b ≤ x ↔ a ≤ b * x := by
  unfold upto
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, Nat.mul_comm]; omega
theorem cuts_fewer {k left n : ℕ} (h : n ≤ 2 ^ k) : Check.Fewer n (cuts k left n) := by
  induction k generalizing left n with
  | zero => exact h
  | succ k ih =>
    rw [cuts]
    split
    · have s := cutIn_spec ‹_› left
      refine ⟨‹_›, s.1, s.2.1, ih ((upto_le_iff (by omega)).2 (h.trans ?_))⟩
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ s.1
    · show n ≤ 1
      omega
theorem cuts_later {k n : ℕ} (h : n ≤ 2 ^ k) : Check.Later n (cuts k 0 n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [cuts]
    split
    · have s := cutIn_spec ‹_› 0
      refine ⟨‹_›, cutIn_zero ‹_›, ih ((upto_le_iff (by omega)).2 (h.trans ?_))⟩
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ s.1
    · show n ≤ 1
      omega
/-- Eight blocks a level need as many levels as 8 has powers under n, and then the least counts need no more. -/
theorem le_pow_cuts {k n : ℕ} (h : n ≤ 2 ^ k) : n ≤ 8 ^ (cuts k 0 n).length := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [cuts]
    split
    · have s := cutIn_spec ‹_› 0
      have := (upto_le_iff (by omega)).1 (ih (n := upto n (cutIn n 0)) ((upto_le_iff (by omega)).2 (h.trans (by
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ s.1))))
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      exact this.trans (Nat.mul_le_mul_right _ (by omega))
    · simp; omega
theorem cuts_levels {k left n : ℕ} (h : n ≤ 8 ^ left) : (cuts k left n).length ≤ left := by
  induction k generalizing left n with
  | zero => simp [cuts]
  | succ k ih =>
    rw [cuts]
    split
    · rename_i a
      have s := cutIn_spec a left
      obtain ⟨l, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by rcases left with _ | l <;> simp at h ⊢; omega⟩
      refine Nat.succ_le_succ (ih ((upto_le_iff (by omega)).2 ?_))
      simp only [Nat.add_sub_cancel]
      rcases s.2.2 with e | e
      · rw [e]
        rcases Nat.le_total n 8 with q | q
        · rw [min_eq_right q]; exact Nat.le_mul_of_pos_right _ (by positivity)
        · rw [min_eq_left q, ← Nat.pow_succ']; exact h
      · rw [Nat.pow_succ'] at e
        exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    · simp
theorem upto_le (a : ℕ) {b : ℕ} (hb : 0 < b) : upto a b ≤ a := by
  unfold upto
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.zero_add, Nat.le_zero]; exact Nat.div_eq_of_lt (by omega)
  · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).2 ?_)
    have : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
    rw [Nat.succ_mul]; omega
theorem upto_one (a : ℕ) : upto a 1 = a := by simp [upto]

theorem filter_sums {α : Type} (l : List α) (p p' : α → Bool) (g : α → ℕ) (h : ∀ x, p x → ¬ p' x) :
    ((l.filter p).map g).sum + ((l.filter p').map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases e : p x <;> cases e' : p' x <;> simp_all <;> omega
theorem range_lines (P : Plan) (g : Line → ℕ) : ((List.range P.lines.val.length).map fun i => g (line P i)).sum = (P.lines.val.map g).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [Proof.line_eq]
theorem mem_linesIn' {P : Plan} {a : Ring} {i : ℕ} : i ∈ linesIn P a ↔ i < P.lines.val.length ∧
    ((line P i).ring = a ∨ Binary (line P i).ring ∧ Binary a) := by simp [linesIn]
theorem mem_linesIn {P : Plan} {a : Ring} {i : ℕ} (ha : ¬ Binary a := by simp [Binary]) :
    i ∈ linesIn P a ↔ i < P.lines.val.length ∧ (line P i).ring = a := by simp [linesIn, ha]
theorem lines_sum (P : Plan) {a b : Ring} (hab : a ≠ b) (hb : ¬ Binary b) (g : Line → ℕ) :
    ((linesIn P a ++ linesIn P b).map fun i => g (line P i)).sum ≤ (P.lines.val.map g).sum := by
  rw [List.map_append, List.sum_append, ← range_lines]
  refine filter_sums _ _ _ _ fun x h h' => ?_
  have e := (of_decide_eq_true h').resolve_right fun q => hb q.2
  exact (of_decide_eq_true h).elim (fun q => hab (q.symm.trans e)) fun q => hb (e ▸ q.1)
theorem linesIn_le (P : Plan) (a : Ring) : (linesIn P a).length ≤ P.lines.val.length := (List.length_filter_le ..).trans (by simp)
theorem productsIn_le (h : Sound c n) (a : Ring) {pack : ℕ} (hp : 0 < pack) : productsIn c.plan a pack ≤ n := by
  refine le_trans ?_ h.sums.2.2.1
  rw [← range_lines]
  refine le_trans ?_ (List.Sublist.sum_le_sum (List.Sublist.map _ (show (linesIn c.plan a).Sublist _ from List.filter_sublist)) fun _ _ => Nat.zero_le _)
  refine List.sum_le_sum fun i _ => Nat.mul_le_mul ((upto_le _ hp).trans (Nat.le_succ _)) (Nat.le_succ _)
theorem star_le (P : Plan) (f : Form) : f.star.elim 0 (fun a => (node P a.1.val).count.val) ≤ starCount P f ∧
    f.star.elim 0 (fun a => (node P a.2.val).count.val) ≤ starCount P f := by
  unfold starCount starWires; cases f.star <;> simp
theorem starsIn_le (h : Sound c n) (a : Ring) : starsIn c.plan a ≤ n := by
  refine le_trans ?_ h.stars
  rw [← range_lines]
  refine le_trans ?_ (List.Sublist.sum_le_sum (List.Sublist.map _ (show (linesIn c.plan a).Sublist _ from List.filter_sublist)) fun _ _ => Nat.zero_le _)
  exact List.sum_le_sum fun i _ => (star_le _ _).2.trans (Nat.le_add_left ..)
/-- The number of entries after the first levels. -/
theorem rest_le (h : Sound c n) (small whole : Ring) {pack : ℕ} (hp : 0 < pack ∧ pack ≤ 256) {a b : ℕ} (ha : a ≤ productsIn c.plan small pack)
    (hb : b ≤ productsIn c.plan whole 1 + starsIn c.plan small + 1) : pack * a + b ≤ 2 ^ 64 := by
  have := productsIn_le h small hp.1
  have := productsIn_le h whole Nat.one_pos
  have := starsIn_le h small
  have := h.small
  have : pack * a ≤ 256 * n := Nat.mul_le_mul hp.2 (by omega)
  omega
theorem counts_le (h : Sound c n) (small whole : Ring) {pack : ℕ} (hp : 0 < pack) :
    (if small = .Large then 0 else productsIn c.plan small pack) ≤ n ∧
    (productsIn c.plan whole 1 + starsIn c.plan small + if small = .Large then productsIn c.plan small pack else 0) ≤ 3 * n := by
  have := productsIn_le h small hp
  have := productsIn_le h whole Nat.one_pos
  have := starsIn_le h small
  split <;> omega
theorem rest_le' (h : Sound c n) {pack : ℕ} (hp : pack ≤ 256) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ 3 * n + 1) : pack * a + b ≤ 2 ^ 64 := by
  have := h.small
  have : pack * a ≤ 256 * n := Nat.mul_le_mul hp ha
  omega
/-- The ring over 2^n needs no more levels than with eight blocks a level. -/
theorem blocksIn_levels (h : Sound c n) {small : Ring} {whole : Ring} (hs : whole ≠ .K) {pack levels : ℕ} (hp : 0 < pack ∧ pack ≤ 256)
    (hl : (blocksIn c.plan small whole pack 0).length ≤ levels) : (blocksIn c.plan small whole pack levels).length ≤ levels := by
  have ns : ¬ Splits c.plan small whole pack := fun a => hs a.2.1
  simp only [blocksIn, if_neg ns] at hl ⊢
  obtain ⟨g1, g2⟩ := counts_le h small whole hp.1
  generalize (if small = .Large then 0 else productsIn c.plan small pack) = g at *
  generalize (productsIn c.plan whole 1 + starsIn c.plan small + if small = .Large then productsIn c.plan small pack else 0) = w at *
  split <;> rename_i x
  · rw [if_pos x] at hl
    simp only [List.length_cons] at hl ⊢
    have hb : 0 < if g = 0 ∧ w < 8 then w + 1 else 8 := by split <;> omega
    have := cuts_levels (k := 64) ((le_pow_cuts (rest_le' h hp.2 ((upto_le _ hb).trans g1) ((upto_le _ hb).trans (by omega)))).trans
      (Nat.pow_le_pow_right (by norm_num) (show _ ≤ levels - 1 from Nat.le_sub_one_of_lt hl)))
    omega
  · simp
theorem nats_words {l : List ℕ} (h1 : l.length < 2 ^ 32) (h2 : ∀ x ∈ l, x < 2 ^ 32) : nats (vec (l.map word)).val = l := by
  rw [vec_val (by simpa using h1)]
  simp only [nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => word_val (h2 x hx)

end Refine.SeedEngine.Batch.Build
