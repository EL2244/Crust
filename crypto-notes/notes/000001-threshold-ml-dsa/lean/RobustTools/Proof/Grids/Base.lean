import RobustTools.Statement.Grids
import RobustTools.Proof.FormsBase
/-! What the steps of a account on grids read of the transcript, and the error of the first claim. -/
noncomputable section
namespace RobustTools.Grids.Form
open Finset Function Classical Common
open RobustTools.Checks (said coin depth Used Stops talk)
open RobustTools.Proof.Form (said_congr coin_congr)
open SeedEngine (Triple)

section OneRing
variable {η K : Type} [CommRing K] (x : Sheet η K)

theorem sum_rows (ω : ℕ → K) (right : List (η → K)) (v : η) (l : List (Row η K × ℕ)) :
    (l.map fun y => ω y.2 * y.1.eval right v).sum =
      ∑ k ∈ range right.length, (l.map fun y => ω y.2 * y.1.left k v).sum * (right.map (· v)).getD k 0 + (l.map fun y => ω y.2 * y.1.rest v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, Row.eval, add_mul, mul_add, sum_add_distrib, mul_sum, mul_assoc]
    abel

/-- The error of the first claim is the weighted sum of the rows. -/
theorem start_error (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) {n : ℕ} (h : x.right.length ≤ n) :
    (x.start ω v x₀).error n = (x.rows.zipIdx.map fun y => ω y.2 * y.1.eval x.right v).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, n = x.right.length + m := ⟨n - x.right.length, by omega⟩
  rw [sum_rows]
  simp only [Triple.error, Fintype.sum_unique, SeedEngine.inner, sum_range_add, Sheet.start, sub_neg_eq_add]
  congr 1
  rw [sum_eq_zero (s := range m) fun k _ => by rw [List.getD_eq_default _ _ (by simp), mul_zero], add_zero]
  exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)]
/-- A statement with no product has no row or no right factor. -/
theorem plain_iff : x.shape.Plain ↔ x.rows = [] ∨ x.right = [] := by
  rw [Claim.Plain, Claim.products, List.flatMap_eq_nil_iff]
  have all : (∀ y ∈ x.shape.all, y.1.prods.map (y.2, ·) = []) ↔
      ∀ q ∈ x.shape.inner.mapIdx (fun i q => q.less i) ++ x.shape.rows, q.prods = [] :=
    ⟨fun k q hq => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact List.map_eq_nil_iff.1 (k (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))),
    fun k y hy => by rw [k _ (List.fst_mem_of_mem_zipIdx hy), List.map_nil]⟩
  rw [all]
  refine ⟨fun k => ?_, fun k q hq => ?_⟩
  · cases e : x.rows with
    | nil => exact .inl rfl
    | cons q l =>
      have := k _ (List.mem_append_right _ (List.mem_map_of_mem (a := q) (e ▸ List.mem_cons_self)))
      exact .inr (List.mapIdx_eq_nil_iff.1 this)
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hq
      simp [Sheet.shape, Quad.less]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      rcases k with k | k
      · simp [k] at hr
      · simp [k]
/-- With no product the rows are their rests. -/
theorem plain_error (p : x.shape.Plain) (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) :
    (x.start ω v x₀).error 0 = (x.rows.zipIdx.map fun y => ω y.2 * y.1.eval x.right v).sum := by
  rw [RobustTools.Proof.Form.error_zero]
  rcases (plain_iff x).1 p with k | k <;> simp [Sheet.start, Row.eval, k]
theorem cut_error (d : Triple Unit K) (n : ℕ) : (cut d n).error n = d.error n := by
  simp only [Triple.error, SeedEngine.inner, cut]
  exact sum_congr rfl fun _ _ => congrArg (· - _) (sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk), if_pos (mem_range.1 hk)])
theorem error_more (d : Triple Unit K) {n m : ℕ} (h : n ≤ m) (z : ∀ k, n ≤ k → d.X () k = 0) : d.error m = d.error n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Triple.error, Fintype.sum_unique, SeedEngine.inner, sum_range_add]
  rw [sum_eq_zero (s := range m) fun k _ => by rw [z _ (Nat.le_add_right ..), zero_mul], add_zero]
theorem size_le {l : ℕ} (h : 1 ≤ x.blocks.getD l 0) : x.size l ≤ x.blocks.getD l 0 * x.size (l + 1) := by
  have := Nat.div_add_mod (x.size l + x.blocks.getD l 0 - 1) (x.blocks.getD l 0)
  have := Nat.mod_lt (x.size l + x.blocks.getD l 0 - 1) h
  rw [Sheet.size]
  omega
theorem size_mem (h : ∀ b ∈ x.blocks, 1 ≤ b) (p : x.right.length < x.blocks.prod) {l : ℕ} (hl : l ≤ x.blocks.length) :
    1 ≤ x.size l ∧ x.size l ≤ (x.blocks.drop l).prod := by
  induction l with
  | zero => exact ⟨Nat.succ_pos _, p⟩
  | succ l ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have pos : 1 ≤ x.blocks.getD l 0 := List.getD_eq_getElem _ _ hl ▸ h _ (List.getElem_mem hl)
    rw [RobustTools.Proof.Form.drop_prod _ hl] at b
    rw [Sheet.size]
    exact ⟨(Nat.le_div_iff_mul_le pos).2 (by omega), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.succ_mul, mul_comm]; omega))⟩
end OneRing

variable {G : Checks} {S : Statement G} {t t' : G.Talk} {c : G.Rg}

theorem weight_congr (h : t[0]? = t'[0]?) : weight t c = weight t' c := funext fun _ => by rw [weight, weight, h]

theorem le_depth (S : Statement G) (c : G.Rg) : (shape S c).blocks.length ≤ depth (shape S) := RobustTools.Proof.Form.le_depth (shape S) c

/-- The claim after `n` levels reads the first `n + 1` parts. -/
theorem folded_congr (h : G.Held c) {n : ℕ} (e : ∀ i ≤ n, t[i]? = t'[i]?) : folded S t c h n = folded S t' c h n := by
  induction n with
  | zero => rw [folded, folded, weight_congr (e 0 le_rfl), said_congr (e 0 le_rfl)]
  | succ n ih => rw [folded, folded, ih fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

theorem folded_append (h : G.Held c) {n : ℕ} (hn : n < t.length) (l : G.Talk) : folded S (t ++ l) c h n = folded S t c h n :=
  folded_congr h fun _ hi => List.getElem?_append_left (by omega)

theorem folded_take (h : G.Held c) {n k : ℕ} (hn : n < k) : folded S (t.take k) c h n = folded S t c h n :=
  folded_congr h fun i hi => by rw [List.getElem?_take, if_pos (by omega)]

theorem delta_congr (h : G.Held c) (e : ∀ i ≤ depth (shape S) + 1, t[i]? = t'[i]?) : delta S t c h = delta S t' c h := by
  have := le_depth S c
  rw [delta, delta, folded_congr h fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

/-- What a valid statement meets, in the terms of the steps. -/
theorem valid_at (v : Valid S) (c : G.Rg) : (S c).rows.length ≤ G.cap ∧ if (shape S c).Plain then (shape S c).blocks = [] else
    (∀ b ∈ (shape S c).blocks, 1 ≤ b ∧ b ≤ 8) ∧ (S c).right.length < (shape S c).blocks.prod := v c

theorem blocks_ok (v : Valid S) (c : G.Rg) {n : ℕ} (hn : n < (shape S c).blocks.length) :
    ¬ (shape S c).Plain ∧ 1 ≤ (shape S c).blocks.getD n 0 ∧ (shape S c).blocks.getD n 0 ≤ 8 := by
  have := (valid_at v c).2
  split_ifs at this with p
  · simp [this] at hn
  · exact ⟨p, List.getD_eq_getElem _ _ hn ▸ this.1 _ (List.getElem_mem hn)⟩

/-- The length on which the error is read. -/
def len (S : Statement G) (c : G.Rg) (n : ℕ) : ℕ := if (shape S c).Plain then 0 else ((S c).size n)

/-- If there is a product, the first length holds all products and `x₀`. -/
theorem count_lt (p : ¬ (shape S c).Plain) : (S c).right.length < len S c 0 := by
  rw [len, if_neg p]; exact Nat.lt_succ_self _

/-- One entry is left after the last level. -/
theorem len_last (v : Valid S) (p : ¬ (shape S c).Plain) : len S c (shape S c).blocks.length = 1 := by
  have k := (if_neg p).mp (valid_at v c).2
  have := size_mem (S c) (fun b hb => (k.1 b hb).1) k.2 le_rfl
  rw [List.drop_length, List.prod_nil] at this
  rw [len, if_neg p]; exact le_antisymm this.2 this.1

theorem folded_zero (h : G.Held c) (n k : ℕ) (hk : (S c).size n ≤ k) : (folded S t c h n).X () k = 0 := by
  cases n with
  | zero => have : (S c).right.length + 1 ≤ k := hk; simp only [folded, Sheet.start]; rw [if_neg (by omega), if_neg (by omega)]
  | succ n => exact if_neg (not_lt.2 hk)

theorem first_error (h : G.Held c) : (folded S t c h 0).error (len S c 0) =
    ((S c).rows.zipIdx.map fun y => weight t c y.2 * y.1.eval (S c).right ((shape S c).wires h (said t c 0))).sum := by
  by_cases p : (shape S c).Plain
  · rw [len, if_pos p]; exact plain_error (S c) p ..
  · exact start_error (S c) _ _ _ (count_lt p).le

end RobustTools.Grids.Form
