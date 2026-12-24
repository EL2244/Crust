import Refine.Freshet.Proof.Carry.Spares.Fill
import Refine.Freshet.Proof.Prepare.Lot.Sort
/-! # The step on the true state beside the step on the state with zeros -/
noncomputable section
namespace Refine.Freshet.Whole.Spares
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length cut_flatten)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Columns

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {l : Party Y} {g : Group} {d : Dealing.Deal Y.G}
  {N : Party Y → Notes Y} {p : Dealing.Process Y.G} {z x y : DealEchoed}
variable (l) in
/-- The rows with the points at the spares filled in. -/
def fill (out : Party Y → Option (DealOut Y.G)) (v : Party Y → Lot Y → Option (Pair × Op × Op)) (rows : List Vals)
    (part : Dealing.Holding Y.G → Vals) : List Vals :=
  List.ofFn fun i : Party Y => if rows[i.val]! = [] then [] else (out i).elim rows[i.val]! fun o => part (spareHolding l o (v i))
variable (l) in
def filled (out : Party Y → Option (DealOut Y.G)) (v : Party Y → Lot Y → Option (Pair × Op × Op)) (z : DealEchoed) : DealEchoed :=
  { z with held := { z.held with low := fill l out v z.held.low (lowOf · 0), high := fill l out v z.held.high (highOf · 0) } }
theorem party_of (hg : g.s = Y.s) {S : List ℕ} (h : g.s.Rising S) {i : ℕ} (hi : i ∈ S) : ∃ j : Party Y, i = j.val + 1 := by
  have := h.2 i hi
  exact ⟨⟨i - 1, by rw [← hg]; omega⟩, by dsimp only; omega⟩
variable (ok : Y.Ok) (hg : g.s = Y.s) (h : EchoedRel T a g κ l N p z x) (hx : x.Ok g) (hd : DealIs g y (N l).got d)
  (hy : y.counted = x.counted ∧ y.deal = x.deal)
include h hx in
theorem got_of {i : Party Y} (hi : i.val + 1 ∈ x.counted) : ∃ u, u ∈ (N l).got i := by
  cases e : (N l).got i with
  | some u => exact ⟨u, rfl⟩
  | none => exact absurd (h.held.none i e).2.1 (hx.2.2.2.2 _ hi)
include ok hg h hx hd hy
theorem fill_points {out : Party Y → Option (DealOut Y.G)} (h1 : ∀ i ∈ Y.C, out i = none)
    (h2 : ∀ i, ∀ e ∈ (N i).links l, out i = some (outOf T a.2 κ i)) {i : Party Y} (hi : i.val + 1 ∈ x.counted) :
    let z' := filled l out (spareVals T κ d) z
    (i ∈ Y.C → z'.held.high[i.val]! = x.held.high[i.val]!) ∧ ∀ b ∈ (sort Y.O g Y.shape x.deal (i.val + 1)).spare,
      cut z'.held.low[i.val]! (17 * b) 17 = cut x.held.low[i.val]! (17 * b) 17 ∧
      (b < Y.shape.keyLots → cut (z'.held.low[i.val]!.drop (Y.shape.openingsAt g)) (17 * b) 17 =
        cut (x.held.low[i.val]!.drop (Y.shape.openingsAt g)) (17 * b) 17) ∧
      cut z'.held.high[i.val]! (Y.s.width * b) Y.s.width = cut x.held.high[i.val]! (Y.s.width * b) Y.s.width := by
  obtain ⟨u, hu⟩ := got_of h hx hi
  obtain ⟨w, ms, -, e1, e2, -, -, -, e⟩ := h.held.some i u hu
  simp only [filled, fill, ofFn_get]
  by_cases c : i ∈ Y.C
  · rw [if_pos c] at e
    have same (r : Vals) : (if r = [] then [] else r) = r := by split <;> simp_all
    simp only [h1 i c, Option.elim_none, same, e.1, e.2, implies_true, and_self]
  · rw [if_neg c] at e
    obtain ⟨rfl, rfl, -, e3, e4, k, hk, -⟩ := e
    refine ⟨fun c' => absurd c' c, fun b hb => ?_⟩
    obtain ⟨lt, sp⟩ := spare_of_sort ok hg hd (hy.1 ▸ hi) (hy.2 ▸ hb)
    obtain ⟨s1, s2, s3⟩ := spare_points (T := T) (a := a) (κ := κ) (l := l) ok c sp
    rw [e1, e2, e3, e4, if_neg (by simp [Shape.low]), if_neg (by simp [Shape.high]), h2 i k hk, Option.elim_some, Option.elim_some]
    exact ⟨((cut_seed _ _ ⟨b, lt⟩).trans (congrArg _ s1)).trans (cut_seed _ _ ⟨b, lt⟩).symm,
      fun c => ((cut_op hg _ _ ⟨b, lt⟩ c).trans (congrArg _ (s2 c))).trans (cut_op hg _ _ ⟨b, lt⟩ c).symm,
      ((cut_packed _ _ ⟨b, lt⟩).trans (congrArg _ s3)).trans (cut_packed _ _ ⟨b, lt⟩).symm⟩
/-- The shares on the filled rows are the true shares. -/
theorem shares_filled {out : Party Y → Option (DealOut Y.G)} (h1 : ∀ i ∈ Y.C, out i = none)
    (h2 : ∀ i, ∀ e ∈ (N i).links l, out i = some (outOf T a.2 κ i)) :
    shares Y.O g (filled l out (spareVals T κ d) z) = shares Y.O g x := by
  refine shares_congr h.session.2 h.same.1 h.same.2 (fun i hi => mem_parties.2 (hx.2.2.1.2 i hi)) fun i hi => ?_
  obtain ⟨j, rfl⟩ := party_of hg hx.2.2.1 hi
  obtain ⟨n, f, t, e⟩ := shape_eq ok κ
  have ks := (sort_ok (O := Y.O) hx.1.2 (hg ▸ ok.size) x.deal (j.val + 1)).2.2.2.2.1
  have e : x.session.shape = _ := (congrArg Session.shape h.session.1).trans e
  rw [e] at ks ⊢
  intro sh spare b hb
  obtain ⟨s1, s2, s3⟩ := (fill_points ok hg h hx hd hy h1 h2 hi).2 b hb
  exact ⟨s1, fun c => s2 (ks b c), by rw [hg]; exact s3⟩
theorem base_mem (j : Party Y) : j ∈ d.base ↔ j.val + 1 ∈ x.counted.take g.s.t := by
  rw [hg]; exact mem_base (hg ▸ hx.2.2.1) (fun i => hy.1 ▸ (hd i).1) j
theorem column_of {u : DealEchoed} (hu : u.session = x.session) {r : Party Y → Fin Y.G.V → Fin 4 → F}
    (hr : ∀ b : Party Y, b.val + 1 ∈ x.counted → ∀ k < 36 * Y.G.V, (u.held.low[b.val]!)[Y.shape.locksAt g + k]! = (rowVals (r b))[k]!) (j : Party Y) :
    u.column g (x.counted.take g.s.t) (j.val + 1) = rowVals fun v c => ∑ b ∈ d.base, Locks.lag Y.G.x d.base b (Y.G.x j) * r b v c := by
  obtain ⟨n, f, t, e⟩ := shape_eq ok κ
  have e : u.session.shape = _ := (congrArg Session.shape (hu.trans h.session.1)).trans e
  rw [DealEchoed.column, e]
  exact blend_rowVals ok ((hx.2.2.1.1.imp Nat.ne_of_lt).sublist (List.take_sublist ..))
    (by rw [hg]; exact base_iff (hg ▸ hx.2.2.1) fun i => hy.1 ▸ (hd i).1)
    (fun b hb => hr b (List.mem_of_mem_take ((base_mem ok hg h hx hd hy b).1 hb))) j
/-- The true column is the model's column. -/
theorem column_true (j : Party Y) : x.column g (x.counted.take g.s.t) (j.val + 1) = rowVals (columnAt p d j) :=
  column_of ok hg h hx hd hy rfl (r := p.pt) (fun b hb k hk => by
    obtain ⟨u, hu⟩ := got_of h hx hb
    obtain ⟨w, ms, e0, e1, -⟩ := h.held.some b u hu
    rw [e1, lowOf_rows _ _ hg hk, show p.pt b = w.rows from funext₂ fun v c => by rw [Dealing.Process.pt, e0]; rfl]) j
/-- The column on zeros is the part of corrupt dealers. -/
theorem column_part (j : Party Y) : z.column g (x.counted.take g.s.t) (j.val + 1) =
    rowVals fun v c => ∑ b ∈ d.base.filter (· ∈ Y.C), Locks.lag Y.G.x d.base b (Y.G.x j) * p.pt b v c := by
  rw [column_of ok hg h hx hd hy h.session.2 (r := fun b => if b ∈ Y.C then p.pt b else 0) fun b hb k hk => ?_]
  · refine congrArg rowVals (funext₂ fun v c => ?_)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split <;> simp
  obtain ⟨u, hu⟩ := got_of h hx hb
  obtain ⟨w, ms, e0, e1, -, -, -, -, e⟩ := h.held.some b u hu
  by_cases c : b ∈ Y.C
  · rw [if_pos c] at e ⊢
    rw [e.1, e1, lowOf_rows _ _ hg hk, show p.pt b = w.rows from funext₂ fun v c => by rw [Dealing.Process.pt, e0]; rfl]
  · rw [if_neg c] at e ⊢
    rw [e.2.2.2.1, ← eq_rowVals ok (u := .replicate (36 * Y.G.V) 0) List.length_replicate fun v c => ?_]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    · refine Finset.sum_eq_zero fun k _ => ?_
      have : (List.replicate (36 * Y.G.V) (0 : Fq))[36 * v.val + 9 * c.val + k]! = 0 := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      rw [this]; simp
theorem base_true {b : Party Y} (hb : b ∈ d.base) (c : b ∉ Y.C) : p.pt b = (heldOf T κ b l).rows := by
  obtain ⟨u, hu⟩ := got_of h hx (List.mem_of_mem_take ((base_mem ok hg h hx hd hy b).1 hb))
  obtain ⟨w, ms, e0, -, -, -, -, -, e⟩ := h.held.some b u hu
  rw [if_neg c] at e
  exact funext₂ fun v c => by rw [Dealing.Process.pt, e0, e.1]; rfl
omit hx hd hy hg in
/-- The keys of two links of a party differ. -/
theorem out_inj {j j' : Party Y} (e : x.held.links.out[j'.val]! = x.held.links.out[j.val]!) : j' = j := by
  obtain ⟨k, -, a1, a2⟩ := h.held.out.2 j
  obtain ⟨k', -, b1, b2⟩ := h.held.out.2 j'
  rw [a2, b2, a1, b1] at e
  simp only [link, pair, List.append_assoc, List.append_cancel_left_eq] at e
  have e := congrArg number (List.append_inj e (by simp)).1
  have := ok.size.2; have := j.isLt; have := j'.isLt
  rw [number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact Fin.ext (by omega)

end Refine.Freshet.Whole.Spares
