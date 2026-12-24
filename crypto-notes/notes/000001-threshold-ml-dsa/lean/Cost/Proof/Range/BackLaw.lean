import RangeKeys.Proof.DrawBack
/-! # The draw back by counts -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Back
open Classical Common RangeKeys ShortLived ShortLived.Draw Finset Function
open RangeKeys.Sampler (Block Blocks thr coef weights shapeOf signed_iff unif_subtype)
open scoped ENNReal
variable {α β : Type} {k n : ℕ}

/-- The numbers of 16 bytes that give the base value `i - 143` are `lo + st t` for `t < wt`. -/
def row (i : ℕ) : ℕ × ℕ × ℕ := if i = 143 then (2 ^ 128 - 2 * thr 1, 2 * thr 1, 1) else if 143 < i then (thr (i - 143) - thr (i - 142), 2 * thr (i - 142), 2)
  else (thr (143 - i) - thr (144 - i), 2 * thr (144 - i) + 1, 2)
abbrev wt (i : ℕ) : ℕ := (row i).1
abbrev spelt (i t : ℕ) : ℕ := (row i).2.1 + (row i).2.2 * t
def idx (u : Block) : ℕ := (signed (num u) + 143).toNat
theorem thr_facts : thr 1 ≤ 2 ^ 127 ∧ ∀ j < 143, thr (j + 2) ≤ thr (j + 1) ∧ thr (j + 1) ≤ thr 1 := by decide +kernel
theorem num_lt (u : Block) : num u < 2 ^ 128 := by
  have := (finFunctionFinEquiv u).isLt; rwa [finFunctionFinEquiv_apply] at this
theorem idx_eq (u : Block) : (idx u : ℤ) = signed (num u) + 143 ∧ idx u < 287 := by
  have : Draw.size (num u / 2) ≤ 143 := (List.length_filter_le ..).trans (by simp)
  unfold idx signed; split_ifs <;> omega
theorem idx_iff (u : Block) {i : ℕ} (h : i < 287) : idx u = i ↔ ∃ t < wt i, num u = spelt i t := by
  have a := (idx_eq u).1; have l := num_lt u; have f := thr_facts
  have e : idx u = i ↔ signed (num u) = (i : ℤ) - 143 := by omega
  rw [e, signed_iff]
  simp only [wt, spelt, row]
  split_ifs with h₁ h₂ <;> dsimp only
  · subst h₁; refine ⟨fun x => ⟨num u - 2 * thr 1, ?_⟩, fun ⟨t, _, _⟩ => .inl ⟨by simp, by omega⟩⟩
    have : thr 1 ≤ num u / 2 := by simpa using x
    omega
  · rw [show ((i : ℤ) - 143).toNat = i - 143 by omega, show i - 143 + 1 = i - 142 by omega]
    exact ⟨fun x => ⟨num u / 2 - thr (i - 142), by omega⟩, fun ⟨t, _, _⟩ => .inr (.inl (by omega))⟩
  · rw [show (-((i : ℤ) - 143)).toNat = 143 - i by omega, show 143 - i + 1 = 144 - i by omega]
    exact ⟨fun x => ⟨num u / 2 - thr (144 - i), by omega⟩, fun ⟨t, _, _⟩ => .inr (.inr (by omega))⟩
theorem row_facts : (∑ i ∈ range 287, wt i) = 2 ^ 128 ∧ ∀ i < 287, 0 < (row i).2.2 ∧ (row i).2.2 ≤ 2 ∧ spelt i (wt i - 1) < 2 ^ 128 ∧ wt i < 2 ^ 128 := by decide +kernel
theorem spelt_lt {i t : ℕ} (h : i < 287) (ht : t < wt i) : spelt i t < 2 ^ 128 :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt (row_facts.2 i h).2.2.1
attribute [irreducible] row
def block (x : ℕ) : Block := finFunctionFinEquiv.symm ⟨x % 256 ^ 16, Nat.mod_lt _ (by decide)⟩
theorem num_eq (u : Block) : num u = (finFunctionFinEquiv u).val := (finFunctionFinEquiv_apply u).symm
theorem num_block {x : ℕ} (h : x < 2 ^ 128) : num (block x) = x := by rw [num_eq, block, Equiv.apply_symm_apply]; exact Nat.mod_eq_of_lt h
theorem eq_block {x : ℕ} (h : x < 2 ^ 128) (u : Block) : u = block x ↔ num u = x :=
  ⟨fun e => e ▸ num_block h, fun e => finFunctionFinEquiv.injective (Fin.ext (by rw [← num_eq, ← num_eq, num_block h, e]))⟩

/-! ## Counts and draws -/
def part (c : ℕ → ℕ) (a s i : ℕ) : ℕ := if a * i ≤ s then wt i * c (s - a * i) else 0
def cnt : (k : ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, s => if s = 0 then 1 else 0 | k + 1, w, s => ∑ i ∈ range 287, part (cnt k (Fin.tail w)) (w 0) s i
def tot (w : Fin k → ℕ) (f : Fin k → Block) : ℕ := ∑ j, w j * idx (f j)
def pick (f : ℕ → ℕ) (n u : ℕ) : ℕ := ∑ i ∈ range n, if ∑ j ∈ range (i + 1), f j ≤ u then 1 else 0
def below (n : ℕ) : PMF ℕ := (unif (Fin (n - 1 + 1))).map Fin.val
def draw : (k : ℕ) → (Fin k → ℕ) → ℕ → PMF (Fin k → Block)
  | 0, _, _ => .pure Fin.elim0
  | k + 1, w, s => (below (cnt (k + 1) w s)).bind fun u => let i := pick (part (cnt k (Fin.tail w)) (w 0) s) 287 u
    (below (wt i)).bind fun t => (draw k (Fin.tail w) (s - w 0 * i)).map (Fin.cons (block (spelt i t)))
theorem cnt_le : ∀ (k : ℕ) (w : Fin k → ℕ) s, cnt k w s ≤ 2 ^ (128 * k)
  | 0, _, s => by rw [cnt]; split_ifs <;> simp
  | k + 1, w, s => (sum_le_sum (g := fun i => wt i * 2 ^ (128 * k)) fun i _ => by
      unfold part; split_ifs; exacts [Nat.mul_le_mul_left _ (cnt_le k _ _), Nat.zero_le _]).trans (by rw [← sum_mul, row_facts.1, ← pow_add]; exact le_of_eq (by ring_nf))
theorem cnt_far : ∀ (k : ℕ) (w : Fin k → ℕ) s, 286 * ∑ j, w j < s → cnt k w s = 0
  | 0, _, s, h => if_neg (by omega)
  | k + 1, w, s, h => sum_eq_zero fun i hi => by
      rw [Fin.sum_univ_succ] at h
      have := Nat.mul_le_mul_left (w 0) (show i ≤ 286 by have := mem_range.1 hi; omega)
      unfold part; split_ifs
      exacts [by rw [cnt_far k _ _ (by change 286 * ∑ j, w (Fin.succ j) < _; omega), mul_zero], rfl]
theorem wt_pos (u : Block) : 0 < wt (idx u) := let ⟨_, h, _⟩ := (idx_iff u (idx_eq u).2).1 rfl; Nat.pos_of_ne_zero (by omega)
theorem tot_succ (w : Fin (k + 1) → ℕ) (f : Fin (k + 1) → Block) : tot w f = w 0 * idx (f 0) + tot (Fin.tail w) (Fin.tail f) := Fin.sum_univ_succ _
theorem cnt_pos : ∀ (k : ℕ) (w : Fin k → ℕ) f, cnt k w (tot w f) ≠ 0
  | 0, _, _ => by simp [cnt, tot]
  | k + 1, w, f => fun e => by
      have := sum_eq_zero_iff.1 e (idx (f 0)) (mem_range.2 (idx_eq _).2)
      rw [part, tot_succ, if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left] at this
      exact mul_ne_zero (wt_pos _).ne' (cnt_pos k _ _) this
theorem pick_eq {f : ℕ → ℕ} {u i : ℕ} (hi : i < n) (h : ∑ j ∈ range i, f j ≤ u) (h' : u < ∑ j ∈ range (i + 1), f j) : pick f n u = i := by
  have m {a b : ℕ} (e : a ≤ b) : ∑ j ∈ range a, f j ≤ ∑ j ∈ range b, f j := sum_le_sum_of_subset (range_subset_range.2 e)
  rw [pick, ← card_filter, show {a ∈ range n | ∑ j ∈ range (a + 1), f j ≤ u} = range i from ?_, card_range]
  ext a
  simp only [mem_filter, mem_range]
  exact ⟨fun ⟨_, x⟩ => by_contra fun y => by have := m (show i + 1 ≤ a + 1 by omega); omega, fun x => ⟨by omega, (m x).trans h⟩⟩
theorem pick_iff {f : ℕ → ℕ} {u : ℕ} : ∀ {n}, u < ∑ j ∈ range n, f j → ∃ i < n, ∑ j ∈ range i, f j ≤ u ∧ u < ∑ j ∈ range (i + 1), f j
  | 0, h => by simp at h
  | n + 1, h => if e : u < ∑ j ∈ range n, f j then let ⟨i, a, b⟩ := pick_iff e; ⟨i, by omega, b⟩ else ⟨n, by omega, not_lt.1 e, h⟩
theorem pick_spec {f : ℕ → ℕ} {u : ℕ} (h : u < ∑ j ∈ range n, f j) : pick f n u < n ∧ f (pick f n u) ≠ 0 := by
  obtain ⟨i, a, b, c⟩ := pick_iff h
  rw [pick_eq a b c]; rw [sum_range_succ] at c; omega
theorem pick_count (f : ℕ → ℕ) {i : ℕ} (hi : i < n) : #{u ∈ range (∑ j ∈ range n, f j) | pick f n u = i} = f i := by
  have m : ∑ j ∈ range (i + 1), f j ≤ ∑ j ∈ range n, f j := sum_le_sum_of_subset (range_subset_range.2 hi)
  rw [show {u ∈ range (∑ j ∈ range n, f j) | pick f n u = i} = Ico (∑ j ∈ range i, f j) (∑ j ∈ range (i + 1), f j) from ?_, Nat.card_Ico, sum_range_succ, Nat.add_sub_cancel_left]
  ext u
  simp only [mem_filter, mem_range, mem_Ico]
  exact ⟨fun ⟨x, y⟩ => by obtain ⟨j, a, b, c⟩ := pick_iff x; rw [pick_eq a b c] at y; exact y ▸ ⟨b, c⟩, fun ⟨x, y⟩ => ⟨by omega, pick_eq hi x y⟩⟩
theorem cnt_succ (w : Fin (k + 1) → ℕ) (s : ℕ) : cnt (k + 1) w s = ∑ i ∈ range 287, part (cnt k (Fin.tail w)) (w 0) s i := rfl
attribute [irreducible] pick
theorem mean_below (h : n ≠ 0) (g : ℕ → ℝ≥0∞) : mean (below n) g = (∑ u ∈ range n, g u) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [below, mean_map, mean_unif, Fintype.card_fin]; exact congrArg (· / _) (Fin.sum_univ_eq_sum_range g _)
theorem below_lt (h : n ≠ 0) {u : ℕ} (e : u ∈ (below n).support) : u < n := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e; have := x.isLt; omega
theorem bind_at (p : PMF α) (f : α → PMF β) (y : β) : p.bind f y = mean p fun a => f a y := PMF.bind_apply ..
theorem count_ite (s : Finset ℕ) (p : ℕ → Prop) {_ : DecidablePred p} (c : ℝ≥0∞) : (∑ u ∈ s, if p u then c else 0) = #{u ∈ s | p u} * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
attribute [irreducible] idx block
theorem map_cons (q : PMF (Fin k → Block)) (u : Block) (f : Fin (k + 1) → Block) :
    q.map (Fin.cons u : _ → Fin (k + 1) → Block) f = if f 0 = u then q (Fin.tail f) else 0 := by
  rw [PMF.map_apply]
  split_ifs with e
  · exact (tsum_eq_single (Fin.tail f) fun g hg => if_neg fun x : f = Fin.cons u g => hg (by rw [x]; rfl)).trans (if_pos (by rw [← e, Fin.cons_self_tail]))
  · exact ENNReal.tsum_eq_zero.2 fun g => if_neg fun x : f = Fin.cons u g => e (by rw [x]; rfl)
theorem one_block {j : ℕ} (a : j < 287) (h : wt j ≠ 0) (u : Block) (c : ℝ≥0∞) :
    mean (below (wt j)) (fun t => if u = block (spelt j t) then c else 0) = if j = idx u then (wt j : ℝ≥0∞)⁻¹ * c else 0 := by
  rw [mean_below h, count_ite]
  split_ifs with e
  · obtain ⟨t, ht, et⟩ := (idx_iff u a).1 e.symm
    rw [show {t ∈ range (wt j) | u = block (spelt j t)} = {t} from ?_, card_singleton, Nat.cast_one, one_mul, div_eq_mul_inv, mul_comm]
    ext t'
    simp only [mem_filter, mem_range, mem_singleton]
    refine ⟨fun ⟨x, y⟩ => ?_, fun x => x ▸ ⟨ht, (eq_block (spelt_lt a ht) _).2 et⟩⟩
    have := (eq_block (spelt_lt a x) _).1 y
    exact Nat.eq_of_mul_eq_mul_left (row_facts.2 j a).1 (by simp only [spelt] at *; omega)
  · rw [filter_eq_empty_iff.2 fun t ht x => e ((idx_iff _ a).2 ⟨t, mem_range.1 ht, (eq_block (spelt_lt a (mem_range.1 ht)) _).1 x⟩).symm]; simp
theorem level {c : ℕ → ℕ} {d : ℕ → PMF (Fin k → Block)} {a s N m : ℕ} (f : Fin (k + 1) → Block) (hN : N = ∑ i ∈ range 287, part c a s i) (h : N ≠ 0) (hm : c m ≠ 0)
    (ih : ∀ s, c s ≠ 0 → d s (Fin.tail f) = if m = s then (c s : ℝ≥0∞)⁻¹ else 0) :
    ((below N).bind fun u => (below (wt (pick (part c a s) 287 u))).bind fun t => (d (s - a * pick (part c a s) 287 u)).map
      (Fin.cons (block (spelt (pick (part c a s) 287 u) t)) : _ → Fin (k + 1) → Block)) f = if a * idx (f 0) + m = s then (N : ℝ≥0∞)⁻¹ else 0 := by
  have w0 : (wt (idx (f 0)) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (wt_pos _).ne'
  have lt := (idx_eq (f 0)).2
  have step (u : ℕ) (hu : u ∈ range N) : ((below (wt (pick (part c a s) 287 u))).bind fun t => (d (s - a * pick (part c a s) 287 u)).map
      (Fin.cons (block (spelt (pick (part c a s) 287 u) t)) : _ → Fin (k + 1) → Block)) f = if pick (part c a s) 287 u = idx (f 0) then
        (wt (idx (f 0)) : ℝ≥0∞)⁻¹ * (if m = s - a * idx (f 0) then (c (s - a * idx (f 0)) : ℝ≥0∞)⁻¹ else 0) else 0 := by
    obtain ⟨x, b⟩ := pick_spec (f := part c a s) (n := 287) (u := u) (hN ▸ mem_range.1 hu)
    generalize pick (part c a s) 287 u = j at *
    have b' : wt j * c (s - a * j) ≠ 0 := by unfold part at b; split_ifs at b; exacts [b, absurd rfl b]
    rw [bind_at, funext fun t => map_cons _ _ f, ih _ (right_ne_zero_of_mul b'), one_block x (left_ne_zero_of_mul b')]
    by_cases e : j = idx (f 0)
    · subst e; rw [if_pos rfl]
    · rw [if_neg e, if_neg e]
  rw [bind_at, mean_below h, sum_congr rfl step, count_ite, hN, pick_count _ lt, ← hN]
  generalize idx (f 0) = i at *
  unfold part
  by_cases e : a * i + m = s
  · have e' : m = s - a * i := by omega
    have c0 : (c (s - a * i) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (e' ▸ hm)
    rw [if_pos (by omega), if_pos e', if_pos e, Nat.cast_mul, mul_mul_mul_comm, ENNReal.mul_inv_cancel w0 (ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel c0 (ENNReal.natCast_ne_top _), one_mul, one_div]
  · rw [if_neg e]; split_ifs
    · omega
    all_goals simp
theorem draw_succ (w : Fin (k + 1) → ℕ) (s : ℕ) : draw (k + 1) w s = (below (cnt (k + 1) w s)).bind fun u =>
    (below (wt (pick (part (cnt k (Fin.tail w)) (w 0) s) 287 u))).bind fun t => (draw k (Fin.tail w) (s - w 0 * pick (part (cnt k (Fin.tail w)) (w 0) s) 287 u)).map
      (Fin.cons (block (spelt (pick (part (cnt k (Fin.tail w)) (w 0) s) 287 u) t))) := rfl
theorem cnt_zero (w : Fin 0 → ℕ) (s : ℕ) : cnt 0 w s = if s = 0 then 1 else 0 := rfl
attribute [irreducible] cnt
theorem draw_apply (k : ℕ) : ∀ (w : Fin k → ℕ) (s : ℕ), cnt k w s ≠ 0 → ∀ f, draw k w s f = if tot w f = s then (cnt k w s : ℝ≥0∞)⁻¹ else 0 := by
  induction k with
  | zero =>
    intro w s h f
    obtain rfl : s = 0 := by_contra fun e => h ((cnt_zero w s).trans (if_neg e))
    simp [draw, tot, cnt_zero, Subsingleton.elim f Fin.elim0]
  | succ k ih =>
    intro w s h f
    rw [tot_succ, draw_succ]
    exact level f (cnt_succ w s) h (cnt_pos k _ _) fun s e => ih _ s e _
/-- A law that is constant on a set and 0 off it. -/
theorem flat [Fintype α] [Nonempty α] {p : PMF α} {T : α → Prop} {c : ℝ≥0∞} (h : ∀ x, p x = if T x then c else 0) : p = given (unif α) T := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  have t : T x := by_contra fun e => hx ((h x).trans (if_neg e))
  have ne : Nonempty {b // T b} := ⟨⟨x, t⟩⟩
  rw [← @unif_subtype α _ _ T T (fun _ => .rfl) inferInstance ne]
  have one : (Fintype.card {b // T b} : ℝ≥0∞) * c = 1 := by
    rw [← p.tsum_coe, tsum_fintype, sum_congr rfl fun x _ => h x, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
  ext y
  rw [h, PMF.map_apply]
  split_ifs with e
  · rw [tsum_eq_single ⟨y, e⟩ fun b ne => if_neg fun z => ne (Subtype.ext z.symm), if_pos rfl, PMF.uniformOfFintype_apply]
    exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans one)
  · exact (ENNReal.tsum_eq_zero.2 fun b : {b // T b} => if_neg fun z : y = b.1 => e (z ▸ b.2)).symm

theorem pair_apply (p : PMF α) (p' : PMF β) (x : α × β) : (p.bind fun a => p'.map (a, ·)) x = p x.1 * p' x.2 := by
  obtain ⟨x, y⟩ := x
  rw [PMF.bind_apply, tsum_eq_single x fun x' hx => by simp [PMF.map_apply, hx.symm], PMF.map_apply, tsum_eq_single y fun y' hy => by simp [hy.symm], if_pos rfl]

/-! ## A vector -/
/-- The place of a value in the tables. Values below the range get a place above it. -/
def spot (o : ℕ) (v : ℤ) : ℕ := if v < 0 then if v.natAbs ≤ o then o - v.natAbs else 2 ^ 23 else o + v.natAbs
abbrev off (w : Fin k → ℕ) : ℕ := 143 * ∑ j, w j
theorem coef_iff (ws : List ℕ) (h : ∑ j, weights k ws j ≤ 1500) (f : Fin k → Block) (v : ℤ) : coef ws f = v ↔ tot (weights k ws) f = spot (off (weights k ws)) v := by
  have a : (tot (weights k ws) f : ℤ) = coef ws f + off (weights k ws) := by
    simp only [tot, coef, off, weights, Nat.cast_sum, Nat.cast_mul, (idx_eq _).1, mul_add, sum_add_distrib, mul_sum, mul_comm, Nat.cast_ofNat]
  have b : tot (weights k ws) f ≤ 286 * ∑ j, weights k ws j := by
    rw [mul_sum]; exact sum_le_sum fun j _ => by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by have := (idx_eq (f j)).2; omega)
  simp only [spot, off] at *; split_ifs <;> omega
def Reached (ws ws' : List ℕ) (x : Pair) : Prop := (∀ i, cnt 5 (weights 5 ws) (spot (off (weights 5 ws)) (x.1 i)) ≠ 0) ∧
  ∀ i, cnt 4 (weights 4 ws') (spot (off (weights 4 ws')) (x.2 i)) ≠ 0
def back (ws ws' : List ℕ) (x : Pair) : PMF Blocks := (each _ fun i => draw 5 (weights 5 ws) (spot (off (weights 5 ws)) (x.1 i))).bind fun a =>
  (each _ fun i => draw 4 (weights 4 ws') (spot (off (weights 4 ws')) (x.2 i))).map (a, ·)
theorem giving (ws ws' : List ℕ) (h : ∑ j, weights 5 ws j ≤ 1500) (h' : ∑ j, weights 4 ws' j ≤ 1500) (x : Pair) (p : Blocks → Prop)
    (e : ∀ b, p b ↔ shapeOf ws ws' b = x ∨ ∀ b', shapeOf ws ws' b' ≠ x) {_ : Fintype {b // p b}} {_ : Nonempty {b // p b}} :
    (unif {b // p b}).map Subtype.val = if Reached ws ws' x then back ws ws' x else unif Blocks := by
  have sh (b : Blocks) : shapeOf ws ws' b = x ↔ (∀ i, tot (weights 5 ws) (b.1 i) = spot (off (weights 5 ws)) (x.1 i)) ∧
      ∀ i, tot (weights 4 ws') (b.2 i) = spot (off (weights 4 ws')) (x.2 i) := by
    simp only [← coef_iff ws h, ← coef_iff ws' h', shapeOf, Prod.ext_iff, funext_iff]
  split_ifs with r
  · obtain ⟨T, hT⟩ : ∃ T : Blocks → Prop, ∀ b, T b ↔ shapeOf ws ws' b = x := ⟨_, fun _ => .rfl⟩
    have law (b : Blocks) : back ws ws' x b = if T b then (∏ i, (cnt 5 (weights 5 ws) (spot (off (weights 5 ws)) (x.1 i)) : ℝ≥0∞)⁻¹) *
        ∏ i, (cnt 4 (weights 4 ws') (spot (off (weights 4 ws')) (x.2 i)) : ℝ≥0∞)⁻¹ else 0 := by
      rw [back, pair_apply, each_apply, each_apply, prod_congr rfl fun i _ => draw_apply _ _ _ (r.1 i) _, prod_congr rfl fun i _ => draw_apply _ _ _ (r.2 i) _]
      by_cases z : T b
      · obtain ⟨z₁, z₂⟩ := (sh b).1 ((hT b).1 z)
        rw [if_pos z, prod_congr rfl fun i _ => if_pos (z₁ i), prod_congr rfl fun i _ => if_pos (z₂ i)]
      · rw [if_neg z]
        rcases not_and_or.1 (mt (sh b).2 (mt (hT b).2 z)) with u | u <;> obtain ⟨i, u⟩ := not_forall.1 u
        exacts [mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (if_neg u)) _, mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (if_neg u))]
    obtain ⟨b, hb⟩ := (back ws ws' x).support_nonempty
    have t : T b := by_contra fun z => hb ((law b).trans (if_neg z))
    exact (unif_subtype T _ fun c => (e c).trans ((or_iff_left fun no => no b ((hT b).1 t)).trans (hT c).symm)).trans (flat law).symm
  · have no (b : Blocks) : shapeOf ws ws' b ≠ x := fun z => r ⟨fun i => ((sh b).1 z).1 i ▸ cnt_pos _ _ _, fun i => ((sh b).1 z).2 i ▸ cnt_pos _ _ _⟩
    exact (unif_subtype (fun _ => True) _ fun c => iff_true_intro ((e c).2 (.inr no))).trans
      (flat (c := (Fintype.card Blocks : ℝ≥0∞)⁻¹) fun b => (PMF.uniformOfFintype_apply b).trans (if_pos trivial).symm).symm
end Cost.Range.Back
