import RobustTables.Proof.Joined.Plan
import RobustTools.Proof.FormsBase
/-! What the steps of a joined account read of the transcript, and the error of the first claim. -/
noncomputable section
namespace RobustTables.Groups.Form
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Proof.Form (said_congr coin_congr weight_congr)
open SeedEngine (Triple)

section OneRing
variable {η K : Type} [CommRing K] (x : Grouped η K)

/-- All rows, those of inputs first. -/
def full : List (Row (η × (ℕ → K)) K) := x.inner.mapIdx (fun i q => ⟨q.toQuad.less i, fun g => q.other g ∘ Prod.fst⟩) ++ x.rows
theorem spread_all : x.spread.all = (full x).zipIdx.map (Prod.map (·.spread (x.shared.map (· ∘ Prod.fst))) id) := by
  rw [Claim.all, ← List.zipIdx_map, full, List.map_append]
  congr 2
  refine List.ext_getElem (by simp [Grouped.spread]) fun i _ _ => ?_
  simp only [Grouped.spread, List.getElem_mapIdx, List.getElem_map, Quad.less, Row.spread, List.map_append]
  congr 2
  exact List.ext_getElem (by simp) fun k _ _ => by simp [comp_def]
theorem own_all : x.own.all = (full x).zipIdx.map (Prod.map (·.toQuad) id) := by
  rw [Claim.all, ← List.zipIdx_map, full, List.map_append]
  congr 2
  exact List.ext_getElem (by simp [Grouped.own]) fun i _ _ => by simp [Grouped.own]
theorem others_eq (g : ℕ) : (x.others g).zipIdx = (full x).zipIdx.map (Prod.map (·.other g) id) := by
  rw [← List.zipIdx_map, full, List.map_append, Grouped.others]
  congr 2
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem eval_spread (r : Row η K) (sh : List (η → K)) (v : η) :
    (r.spread sh).eval v = ∑ k ∈ range sh.length, r.other k v * (sh.map (· v)).getD k 0 + r.toQuad.eval v := by
  simp only [Quad.eval, Row.spread, List.map_append, List.sum_append, add_assoc]
  congr 1
  rw [← RobustTools.Proof.Form.sum_getD _ (n := sh.length) (by simp)]
  exact sum_congr rfl fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (mem_range.1 hk)]
theorem sum_rows (ω : ℕ → K) (sh : List (η → K)) (v : η) (l : List (Row η K × ℕ)) :
    (l.map fun y => ω y.2 * (y.1.spread sh).eval v).sum =
      ∑ k ∈ range sh.length, (l.map fun y => ω y.2 * y.1.other k v).sum * (sh.map (· v)).getD k 0 + (l.map fun y => ω y.2 * y.1.toQuad.eval v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, eval_spread, add_mul, mul_add, sum_add_distrib, mul_sum, mul_assoc]
    abel

/-- The error of the first claim is the weighted sum of the rows. -/
theorem start_error (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) {n : ℕ} (h : x.count ≤ n) :
    (x.start ω v x₀).error n = (x.spread.all.map fun y => ω y.2 * y.1.eval v).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, n = x.shared.length + m := ⟨n - x.shared.length, by unfold Grouped.count at h; omega⟩
  have own := RobustTools.Proof.Form.start_error x.own ω v x₀ (n := m) (by unfold Grouped.count at h; omega)
  rw [own_all, List.map_map] at own
  rw [spread_all, List.map_map]
  refine Eq.trans ?_ (sum_rows ω (x.shared.map (· ∘ Prod.fst)) v (full x).zipIdx).symm
  refine Eq.trans ?_ (congrArg _ own)
  simp only [Triple.error, Fintype.sum_unique, SeedEngine.inner, sum_range_add, Grouped.start, List.length_map, add_sub_assoc]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    simp only [if_pos (mem_range.1 hk), others_eq, List.map_map]
    rfl
  · simp only [add_lt_iff_neg_left, Nat.not_lt_zero, if_false, Nat.add_sub_cancel_left]
/-- With no product the rows are their rests. -/
theorem plain_error (p : x.spread.Plain) (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) :
    (x.start ω v x₀).error 0 = (x.spread.all.map fun y => ω y.2 * y.1.eval v).sum := by
  rw [← RobustTools.Proof.Form.start_error x.spread ω v x₀ (n := 0) (by rw [show x.spread.products = [] from p]; rfl),
    RobustTools.Proof.Form.error_zero, RobustTools.Proof.Form.error_zero]
  simp only [Grouped.start, Claim.start, own_all, spread_all, List.map_map]
  rfl
end OneRing

variable {G : Checks} {S : Statement G} {t t' : G.Talk} {c : G.Rg}

theorem le_depth (S : Statement G) (c : G.Rg) : (spread S c).blocks.length ≤ depth (spread S) := RobustTools.Proof.Form.le_depth (spread S) c

/-- The claim after `n` levels reads the first `n + 1` parts. -/
theorem folded_congr (h : G.Held c) {n : ℕ} (e : ∀ i ≤ n, t[i]? = t'[i]?) : folded S t c h n = folded S t' c h n := by
  induction n with
  | zero => rw [folded, folded, weight_congr (e 0 le_rfl), said_congr (e 0 le_rfl)]
  | succ n ih => rw [folded, folded, ih fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

theorem folded_append (h : G.Held c) {n : ℕ} (hn : n < t.length) (l : G.Talk) : folded S (t ++ l) c h n = folded S t c h n :=
  folded_congr h fun _ hi => List.getElem?_append_left (by omega)

theorem folded_take (h : G.Held c) {n k : ℕ} (hn : n < k) : folded S (t.take k) c h n = folded S t c h n :=
  folded_congr h fun i hi => by rw [List.getElem?_take, if_pos (by omega)]

theorem delta_congr (h : G.Held c) (e : ∀ i ≤ depth (spread S) + 1, t[i]? = t'[i]?) : delta S t c h = delta S t' c h := by
  have := le_depth S c
  rw [delta, delta, folded_congr h fun i hi => e i (by omega), said_congr (e _ le_rfl), coin_congr (e _ le_rfl)]

/-- What a valid statement meets, in the terms of the steps. -/
theorem valid_at (v : Valid S) (c : G.Rg) : (spread S c).all.length ≤ G.cap ∧ if (spread S c).Plain then (spread S c).blocks = [] else
    (∀ b ∈ (spread S c).blocks, 1 ≤ b ∧ b ≤ 8) ∧ (S c).count < (spread S c).blocks.prod := v c

theorem blocks_ok (v : Valid S) (c : G.Rg) {n : ℕ} (hn : n < (spread S c).blocks.length) :
    ¬ (spread S c).Plain ∧ 1 ≤ (spread S c).blocks.getD n 0 ∧ (spread S c).blocks.getD n 0 ≤ 8 := by
  have := (valid_at v c).2
  split_ifs at this with p
  · simp [this] at hn
  · exact ⟨p, List.getD_eq_getElem _ _ hn ▸ this.1 _ (List.getElem_mem hn)⟩

/-- The length on which the error is read. -/
def len (S : Statement G) (c : G.Rg) (n : ℕ) : ℕ := if (spread S c).Plain then 0 else ((spread S c).blocks.drop n).prod

/-- If there is a product, the first length holds all products and `x₀`. -/
theorem count_lt (v : Valid S) (p : ¬ (spread S c).Plain) : (S c).count < len S c 0 := by
  simpa only [len, if_neg p, List.drop_zero] using ((if_neg p).mp (valid_at v c).2).2

theorem first_error (v : Valid S) (h : G.Held c) : (folded S t c h 0).error (len S c 0) =
    ((spread S c).all.map fun y => omega t c y.2 * y.1.eval ((spread S c).wires h (said t c 0))).sum := by
  by_cases p : (spread S c).Plain
  · rw [len, if_pos p]; exact plain_error (S c) p ..
  · exact start_error (S c) _ _ _ (count_lt v p).le

end RobustTables.Groups.Form
