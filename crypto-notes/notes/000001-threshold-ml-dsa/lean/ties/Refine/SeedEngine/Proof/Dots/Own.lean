import Refine.SeedEngine.Proof.Dots.Uses
/-! # The dot as the check reads it -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

theorem sideLane_map {R S : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (x : List R) (v : View) (n i b o : ℕ) :
    sideLane (x.map f) v n i b o = f (sideLane x v n i b o) := by
  unfold sideLane
  rw [List.length_map]
  cases entryOf v (x.length / n) i b with
  | none => exact h.symm
  | some e => show (x.map f).getD _ 0 = f (x.getD _ 0); rw [← h, List.getD_map]
theorem laid_length {R : Type} [Zero R] (x : List R) (v : View) (count inner n : ℕ) : (laid x v count inner n).length = count * (inner * n) := by
  simp [laid, Nat.mul_assoc]
theorem laid_at {R : Type} [Zero R] (x : List R) (v : View) {count inner n i p : ℕ} (hi : i < count) (hp : p < inner * n) :
    (laid x v count inner n).getD (i * (inner * n) + p) 0 = sideLane x v n i (p / n) (p % n) := by
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
  have hb : p / n < inner := (Nat.div_lt_iff_lt_mul n0).2 hp
  have e : i * (inner * n) + p = (i * inner + p / n) * n + p % n := by
    have := Nat.div_add_mod p n
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (p / n)]; omega
  have lt : i * (inner * n) + p < count * inner * n := by rw [Nat.mul_assoc]; exact block_lt hi hp
  rw [laid, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, e, (split_div (Nat.mod_lt _ n0)).1,
    (split_div (Nat.mod_lt _ n0)).2, (split_div hb).1, (split_div hb).2]
theorem laid_all {R : Type} [Zero R] {p : R → Prop} (h0 : p 0) {x : List R} (h : ∀ a ∈ x, p a) (v : View) (count inner n : ℕ) :
    ∀ a ∈ laid x v count inner n, p a := by
  intro a ha
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
  unfold sideLane
  cases entryOf v (x.length / n) (t / n / inner) (t / n % inner) with
  | none => exact h0
  | some e =>
    show p (x.getD _ 0)
    by_cases c : e * n + t % n < x.length
    · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ (by omega)]; exact h0
theorem over_dot {R : Type} [CommRing R] (w : List R) (rows outer : ℕ) (f : ℕ → R) :
    dot (w.take (rows * outer)) ((List.range (rows * outer)).map f) =
      ∑ r ∈ range rows, ∑ o ∈ range outer, w.getD (r * outer + o) 0 * f (r * outer + o) := by
  rw [dot_getD _ _ (n := rows * outer) (by simp), SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun r hr => sum_congr rfl fun o ho => ?_
  have := block_lt (mem_range.1 hr) (mem_range.1 ho)
  rw [getD_take, if_pos this, getD_range_map, if_pos this]

/-- What the rules on a line give for the dot as read. -/
structure AsRead {S : Type} (g : ℕ) (has : Wire → List S → Prop) (d e : Dot) (x : ℕ → List S) : Prop where
  views : ViewOk e.left ∧ ViewOk e.right
  same : e.outer = d.outer ∧ e.inner = d.inner ∧ e.rows.val * e.cols.val = d.rows.val * d.cols.val
  sizes : Size e.rows ∧ Size e.cols ∧ e.cols.val ≤ g
  left : has e.left.wire (x e.left.wire.val) ∧ d.outer.val ∣ (x e.left.wire.val).length
  right : has e.right.wire (x e.right.wire.val) ∧ d.outer.val ∣ (x e.right.wire.val).length
open Classical in
theorem asRead_of {S : Type} {g : ℕ} {has : Wire → List S → Prop} {L d x} (h : Dotted g has L d x) : AsRead g has d (asRead d g) x := by
  have ok := h.sizes.1
  have l := h.sides d.left.wire (by simp)
  have r := h.sides d.right.wire (by simp)
  unfold asRead
  split <;> rename_i c
  · exact ⟨⟨ok.right, ok.left⟩, ⟨rfl, rfl, Nat.mul_comm _ _⟩, ⟨ok.sizes.2.2.1, ok.sizes.2.1, c.2⟩, r, l⟩
  · exact ⟨⟨ok.left, ok.right⟩, ⟨rfl, rfl, rfl⟩, ⟨ok.sizes.2.1, ok.sizes.2.2.1, h.sizes.2.1⟩, l, r⟩

/-- The side own reads the lanes of the line itself. -/
def ReadsOwn (d : Dot) (g : ℕ) (own : View) : Prop := ViewOk own ∧ ∀ r < (asRead d g).rows.val, ∀ c < (asRead d g).cols.val,
  ∃ e, entryOf own (d.rows.val * d.cols.val) c r = some e ∧ ∀ o, laneOf d g r c o = e * d.outer.val + o
theorem ReadsOwn.lane {R : Type} [Zero R] {d g own} (h : ReadsOwn d g own) (ho : 1 ≤ d.outer.val) {x : List R}
    (hx : x.length = d.rows.val * d.cols.val * d.outer.val) {r c : ℕ} (hr : r < (asRead d g).rows.val) (hc : c < (asRead d g).cols.val) (o : ℕ) :
    sideLane x own d.outer.val c r o = x.getD (laneOf d g r c o) 0 := by
  obtain ⟨e, he, hl⟩ := h.2 r hr c hc
  rw [sideLane, hx, Nat.mul_div_cancel _ ho, he, hl]; rfl
theorem ReadsOwn.lt {d g own count} (h : ReadsOwn d g own) (e : count = d.rows.val * d.cols.val * d.outer.val) {r c o : ℕ}
    (hr : r < (asRead d g).rows.val) (hc : c < (asRead d g).cols.val) (ho : o < d.outer.val) : laneOf d g r c o < count := by
  obtain ⟨n, hn, en⟩ := h.2 r hr c hc
  have : n < d.rows.val * d.cols.val := by
    unfold entryOf at hn
    dsimp only at hn
    split at hn
    · obtain rfl := Option.some.inj hn; omega
    · cases hn
  rw [en, e]; exact block_lt this ho
open Classical in
theorem checked_read (W : Words64) (d : Dot) (g : Usize) (h : d.cols.val ≤ 2 ^ 20) :
    Dot.checked d g ⦃ e own => e = asRead d g.val ∧ ReadsOwn d g.val own ⦄ := by
  refine spec_mono (checked_is W d g h) ?_
  rintro ⟨e, own⟩ ⟨-, h0, h1⟩
  show _ ∧ _
  have hc : |(d.cols.val : ℤ)| ≤ 2 ^ 20 := by rw [abs_of_nonneg (by omega)]; exact_mod_cast h
  unfold ReadsOwn asRead laneOf ViewOk entryOf
  split at h1 <;> rename_i c <;> obtain ⟨rfl, h2, h3⟩ := h1
  · simp only [if_pos c, h0, h2, h3]
    refine ⟨trivial, ⟨by norm_num, hc, by norm_num⟩, fun r hr c' hc' => ⟨_, ?_, fun _ => rfl⟩⟩
    have := block_lt (show c' < d.rows.val from hc') (show r < d.cols.val from hr)
    rw [if_pos (by constructor <;> [positivity; (push_cast; exact_mod_cast (by simpa using this))])]
    congr 1
    rw [zero_add, mul_one, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
  · simp only [if_neg c, h0, h2, h3]
    refine ⟨trivial, ⟨by norm_num, by norm_num, hc⟩, fun r hr c' hc' => ⟨_, ?_, fun _ => rfl⟩⟩
    have := block_lt hr hc'
    rw [if_pos (by constructor <;> [positivity; (rw [zero_add, mul_one, add_comm]; exact_mod_cast this)])]
    congr 1
    rw [zero_add, mul_one, add_comm, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

end Refine.SeedEngine.Batch.Check.Proof.Dots
