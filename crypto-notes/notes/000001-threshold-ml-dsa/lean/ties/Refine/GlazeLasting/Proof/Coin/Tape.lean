import Refine.GlazeLasting.Proof.Coin.Tape.Rounds
/-! # The tape of a coin -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow
open Glaze (F)
open MoulinUnaided (Word)

/-- The target of a product, and the cells of its two sums. -/
def Times.cells (x : Times) : ℕ × List ℕ × List ℕ := (x.target, x.sum.map (·.1), x.squares.map (·.1))
def andCells (x y t : ℕ) : ℕ × List ℕ × List ℕ := (t, [x, y], [x, y])
def alongCells (x first n t : ℕ) : ℕ × List ℕ × List ℕ := (t, x :: List.range' first n, x :: List.range' first n)
def chainedCells (tree : Bool) (r a len : ℕ) : List (ℕ × List ℕ × List ℕ) := (List.range' 1 (len - 1)).flatMap fun i =>
  if tree then (if i.testBit (r - 1) then [andCells (a + (i >>> (r - 1) <<< (r - 1)) - 1) (a + i) (a + i)] else [])
  else if i = r then [andCells (a + i - 1) (a + i) (a + i)] else []
def pointCells (d r : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  let on (a : ℕ) (l : List (ℕ × ℕ × ℕ)) := l.map fun x => andCells (a + x.2.1) (a + x.2.2) (a + x.1)
  if r = 1 then on 23 (pairList.take 3) ++ on 31 (pairList.take (if d = 6 then 3 else 6))
  else if r = 2 then on 23 [(7, 3, 4)] ++ on 31 (joinList.take (if d = 6 then 1 else 5))
  else if r = 3 then (List.range' 1 7).map fun I => alongCells (23 + I) 31 (2 ^ (d - 3)) (47 + I) else []
def productCells (n d : ℕ) (tree : Bool) (r : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  chainedCells tree r 0 (half n) ++ chainedCells tree r (half n) (n - half n) ++
    (if r = joinRound n tree then [alongCells (half n - 1) (half n) (n - half n) 47] else []) ++ pointCells d r
theorem along_cells (x first : ℕ) (c : List F) : (along x first c).map (·.1) = x :: List.range' first c.length := by
  unfold along
  rw [List.map_cons, List.map_map]
  exact congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp)
theorem chained_cells (tree r a len) : (chained tree r a len).map Times.cells = chainedCells tree r a len := by
  unfold chained chainedCells
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl
theorem points_cells (d r) : (points d r).map Times.cells = pointCells d r := by
  unfold points pointCells
  dsimp only
  split_ifs
  any_goals rfl
  rw [List.map_map]
  exact List.map_congr_left fun I _ => by simp [Times.cells, along_cells, alongCells, form, low, high, term]
theorem products_cells (n d tree far r) : (products n d tree far r).map Times.cells = productCells n d tree r := by
  unfold products productCells
  simp only [List.map_append, chained_cells, points_cells]
  split <;> simp [Times.cells, along_cells, alongCells, upper, term]
def Good (w : List (ℕ × List ℕ × List ℕ)) : Prop := (∀ x ∈ w, x.1 < 55 ∧ x.2.1.length ≤ 64 ∧ x.2.2.length ≤ 64 ∧ ∀ y ∈ x.2.1 ++ x.2.2, y < 55) ∧
  w.Pairwise fun x y => x.1 ∉ y.2.1 ++ y.2.2
instance (w) : Decidable (Good w) := by unfold Good; infer_instance
theorem cells_all : ∀ n < 24, 4 ≤ n → ∀ d ∈ [6, 7], ∀ tree, ∀ r < 13, Good (productCells n d tree r) := by decide +kernel
theorem round_cells {L : Layout} (h : L.Fits) (far : ℕ) {w} (hw : w ∈ rounds L.chain L.index L.tree far) :
    ∃ r < 13, w.map Times.cells = productCells L.chain L.index L.tree r := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  have := h.rounds_le; rw [L.rounds_eq] at this
  exact ⟨r, by have := List.mem_range'_1.1 hr; omega, products_cells ..⟩

/-- All cells that the products and E name lie below 55. -/
theorem cells_lt {L : Layout} (h : L.Fits) (far : ℕ) :
    (∀ w ∈ rounds L.chain L.index L.tree far, ∀ x ∈ w, x.target < 55 ∧ x.sum.length ≤ 64 ∧ x.squares.length ≤ 64 ∧ ∀ y ∈ x.sum ++ x.squares, y.1 < 55) ∧
      ∀ y ∈ ending L.chain L.index, y.1 < 55 := by
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h
  refine ⟨fun w hw x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr, e⟩ := round_cells h far hw
    obtain ⟨a, b, c, f⟩ := (cells_all _ (by omega) c1 _ (by simpa using d) L.tree r hr).1 x.cells (e ▸ List.mem_map_of_mem hx)
    exact ⟨a, by simpa [Times.cells] using b, by simpa [Times.cells] using c, fun y hy => f y.1 (by
      rw [Times.cells, ← List.map_append]; exact List.mem_map_of_mem hy)⟩
  · have := form_length d 0 1
    simp only [ending, List.mem_append, List.mem_map, List.mem_range, List.mem_range'_1] at hy
    rcases hy with (hy | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have := List.mem_map_of_mem (f := (·.1)) hy
      rw [along_cells, List.mem_cons, List.mem_range'_1] at this
      unfold term high at this; omega
    · unfold half at hi; omega
    · unfold term; omega
theorem apart : Apart := fun L far h w hw => by
  obtain ⟨r, hr, e⟩ := round_cells h far hw
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h
  have := (cells_all _ (by omega) c1 _ (by simpa using d) L.tree r hr).2
  rw [← e, List.pairwise_map] at this
  exact this.imp fun {x y} n s hs q => n (by rw [Times.cells, Times.cells, ← List.map_append, ← q]; exact List.mem_map_of_mem hs)

theorem tape_new {l L} (h : LayoutIs l L) (far : U64) (hf : far.val < 2 ^ 63) : program.Tape.new l far ⦃ t => TapeIs t L far.val ⦄ := by
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h.fits
  have ec := h.chain; have ei := h.index
  have := form_length d 0 1
  unfold program.Tape.new
  step with forms_of_spec l.index (ei ▸ d) as ⟨v, hv⟩
  have := hv.1
  step as ⟨a, ha⟩; step as ⟨v1, h1⟩; step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
  step with with_spec i i1 v1.deref (y := form L.index 0 1) (by simpa [h1, ha, ei, alloc.vec.Vec.deref] using (hv.2 0 (by omega)).1) (by omega) as ⟨e0, q0⟩
  step with half_val as ⟨i2, h2⟩
  have : i2.val ≤ 12 := by unfold half at h2; omega
  have l0 : (along i.val i1.val (form L.index 0 1)).length ≤ 17 := by simp [along]; omega
  refine spec_bind (Pₘ := fun r => TermsAre r.val (along i.val i1.val (form L.index 0 1) ++ (List.range' 0 (i2.val - 0)).flatMap fun j => [(j, ln2)])) ?_ fun e1 q1 => ?_
  · unfold program.Tape.new_loop0
    refine push_loop _ _ _ _ _ _ _ (by simp) q0 (by simp) (by omega) ?_ ?_
    · intro j it it' v u _ hj n hv hl
      simp only [program.Tape.new_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step with units_spec as ⟨x, hx⟩
      step with unit_word hx as ⟨f, wf⟩
      exact spec_bind (push_one hv hl (y := (j.val, ln2)) ⟨rfl, wf⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v n
      simp only [program.Tape.new_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  rw [flatMap_one, Nat.sub_zero, ← List.range_eq_range', hi, hi1, h2, ec] at q1
  refine spec_bind (Pₘ := fun r => TermsAre r.val (ending L.chain L.index)) ?_ fun e2 q2 => ?_
  · unfold program.Tape.new_loop1
    refine spec_mono (push_loop _ (fun I => [(term I, (1 : F))]) _ _ _ _ _ (by simp) q1 (by simp) (by simp [along]; unfold half; omega) ?_ ?_)
      fun r hr => by rw [flatMap_one] at hr; exact hr
    · intro j it it' v u _ hj n hv hl
      have hj : j.val < 8 := hj
      simp only [program.Tape.new_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩; step as ⟨y, hy⟩
      exact spec_bind (push_one hv hl (y := (term j.val, 1)) ⟨by rw [hy, hx]; rfl, word_one⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v n
      simp only [program.Tape.new_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  step with rounds_spec l.chain l.index l.tree far (by omega) (ei ▸ d) hf as ⟨rs, hr⟩
  step with sources_spec h as ⟨i3, h3⟩
  step with masks_spec h as ⟨i4, h4⟩
  exact ⟨ec, h3, h4, by rw [← ec, ← ei, ← h.tree]; exact hr, q2⟩

end Refine.GlazeLasting.Coin
