import Refine.Freshet.Proof.Carry.Spares.Model
import Refine.Freshet.Proof.Carry.Spares.Oracle
import Refine.Freshet.Proof.Carry.Columns
import Refine.Freshet.Proof.Carry.Model.Fit
import Refine.Freshet.Proof.Bridge.Lots
import Freshet.Dealing.Proof.Packed
/-! # The points at the spares, filled in from the model's reply -/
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

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {l : Party Y} {g : Group} {d : Dealing.Deal Y.G}
theorem flat_length {n k : ℕ} (v : Fin n → Fin k → Fq) : (flat v).length = k * n := flatten_length _ fun _ => List.length_ofFn
theorem cut_append {α : Type} (u v : List α) {a n : ℕ} (h : a + n ≤ u.length) : cut (u ++ v) a n = cut u a n := by
  rw [cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem cut_flat {n k : ℕ} (v : Fin n → Fin k → Fq) (b : Fin n) : cut (flat v) (k * b.val) k = .ofFn (v b) :=
  cut_flatten _ (fun _ => List.length_ofFn) b
theorem room {n : ℕ} (k : ℕ) {b : ℕ} (h : b < n) : k * b + k ≤ k * n := Nat.mul_le_mul_left k h
theorem lots_eq (hg : g.s = Y.s) : Y.shape.lots g = Y.lots := by simp only [Setting.lots, Shape.lots, Shape.kept, hg, Setting.group]
theorem cut_seed (h : Dealing.Holding Y.G) (m : Masks Y) (b : Lot Y) : cut (lowOf h m) (17 * b.val) 17 = .ofFn (h.seed b) := by
  rw [lowOf, List.append_assoc, List.append_assoc, List.append_assoc, cut_append _ _ (by rw [flat_length]; exact room 17 b.isLt), cut_flat]
theorem cut_op (hg : g.s = Y.s) (h : Dealing.Holding Y.G) (m : Masks Y) (b : Lot Y) (hb : b.val < Y.shape.keyLots) :
    cut ((lowOf h m).drop (Y.shape.openingsAt g)) (17 * b.val) 17 = .ofFn (h.op b) := by
  have l2 : Y.shape.keyLots ≤ Y.lots := by unfold Setting.lots Shape.lots; omega
  have l3 : Y.shape.openingsAt g = (flat h.seed).length := by
    rw [flat_length, Shape.openingsAt, lots_eq hg]
  have := room 17 hb
  rw [lowOf, List.append_assoc, List.append_assoc, List.append_assoc, l3, List.drop_left,
    cut_append _ _ (by rw [List.length_take, flat_length]; exact le_min this (room 17 b.isLt)), ← cut_flat, cut, cut, List.drop_take,
    List.take_take, min_eq_left (by omega)]
theorem cut_packed (h : Dealing.Holding Y.G) (m : Masks Y) (b : Lot Y) :
    cut (highOf h m) (Y.s.width * b.val) Y.s.width = .ofFn (h.packed b) := by
  rw [show Y.s.width = Y.G.views.Gp * 256 from Nat.mul_comm .., highOf, cut_append _ _ (by rw [flat_length]; exact room _ b.isLt), cut_flat]
theorem through_congr {v : Op} {u u' : Party Y → Op} (h : ∀ c ∈ Y.C, u c = u' c) : through v u l = through v u' l := by
  unfold through
  dsimp only
  rw [List.map_congr_left fun c hc => by rw [h c ((Finset.mem_sort _).1 hc)]]
/-- At a spare the filled points are the true points. -/
theorem spare_points (ok : Y.Ok) {i : Party Y} (hi : i ∉ Y.C) {b : Lot Y} (hb : d.Spare i b) :
    let s := spareHolding l (outOf T a.2 κ i) (spareVals T κ d i); let h := heldOf T κ i l
    s.seed b = h.seed b ∧ (b.val < Y.shape.keyLots → s.op b = h.op b) ∧ s.packed b = h.packed b := by
  have held : ∀ c ∈ Y.C, ((outOf T a.2 κ i).held c).getD ⟨0, 0, 0, 0, 0, []⟩ = heldOf T κ i c := fun c hc => by
    simp only [outOf, if_pos hc, Option.getD_some]
  simp only [spareHolding, spareVals, if_pos (And.intro hi hb), Option.elim_some]
  refine ⟨?_, fun c => ?_, ?_⟩
  · rw [through_congr fun c hc => by rw [held c hc]]; exact through_poly ok ..
  · rw [through_congr (u' := fun c => Dealing.poly (G := Y.G) (drawOf T κ i b).2 ((coinsOf T κ i).opCoef b) c) fun c' hc => by
      rw [held c' hc]; exact if_pos c, through_poly ok]
    exact (if_pos c).symm
  · refine Eq.trans ?_ ((Dealing.packedFits Y.G (fit ok).1 _).1 _ l).symm
    exact congrArg (Views.shareOf (St := Y.G.views) _ · l) (funext fun c => congrArg (·.packed b) (held c.1 c.2))
/-- The spare lots of the code are spare lots of the model. -/
theorem spare_of_sort (ok : Y.Ok) (hg : g.s = Y.s) {y : DealEchoed} {got} (hd : DealIs g y got d) {i : Party Y} (hi : i.val + 1 ∈ y.counted)
    {b : ℕ} (hb : b ∈ (sort Y.O g Y.shape y.deal (i.val + 1)).spare) : ∃ h : b < Y.lots, d.Spare i ⟨b, h⟩ := by
  obtain ⟨p, l1, l2, -⟩ := Laying.sort_parts (O := Y.O) (g := g) (sh := Y.shape) y.deal (i.val + 1)
  obtain ⟨h1, -, h3, h4⟩ := hd i
  have nd := p.nodup_iff.2 List.nodup_range
  have keys : Y.shape.keys = Y.K := by
    have := ok.keys.2
    rw [Shape.keys, Setting.shape, Nat.add_sub_assoc this, Nat.mul_comm, Nat.mul_add_div this, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  refine ⟨lots_eq hg ▸ List.mem_range.1 (p.subset (by simp [hb])), h1.2 hi, fun k e => ?_, fun n hn e => ?_⟩
  · have e : b = _ := (congrArg Fin.val e).trans (h3 k)
    exact (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2 _ (Laying.pick_mem (by rw [l1, keys]; exact k.isLt)) _ hb e.symm
  · have hn' : n < Y.shape.kept g := by simpa only [Shape.kept, hg, Setting.group] using hn
    have e : b = (sort Y.O g Y.shape y.deal (i.val + 1)).kept.getD (min n Y.G.ny) Y.shape.keyLots := (congrArg Fin.val e).trans (h4 _)
    rw [min_eq_left hn.le, List.getD_eq_getElem _ _ (l2 ▸ hn')] at e
    exact (List.nodup_append.1 nd).2.2 _ (List.mem_append_right _ hb) _ (List.getElem_mem _) e
theorem shape_eq (ok : Y.Ok) (κ : Fin Y.U) : ∃ n f t, shapeOf (Y.sh κ) = { Y.shape with note := n, first := f, attempt := t } :=
  ⟨_, _, _, by rw [← (ok.shapes κ).2.1]⟩
/-- The shares depend on the points at the spares alone. -/
theorem shares_congr {O : Oracles} {x x' : DealEchoed} (h1 : x'.session = x.session) (h2 : x'.counted = x.counted) (h3 : x'.deal = x.deal)
    (hc : x.counted ⊆ g.s.parties)
    (h : ∀ i ∈ x.counted, let sh := x.session.shape; let spare := (sort O g sh x.deal i).spare; ∀ b ∈ spare,
      cut x'.held.low[i - 1]! (17 * b) 17 = cut x.held.low[i - 1]! (17 * b) 17 ∧
      (b ∈ spare.take (sh.keys * sh.spareKeys) →
        cut (x'.held.low[i - 1]!.drop (sh.openingsAt g)) (17 * b) 17 = cut (x.held.low[i - 1]!.drop (sh.openingsAt g)) (17 * b) 17) ∧
      cut x'.held.high[i - 1]! (g.s.width * b) g.s.width = cut x.held.high[i - 1]! (g.s.width * b) g.s.width) :
    shares O g x' = shares O g x := by
  simp only [shares, h1, h2, h3]
  congr 2 <;> refine List.flatMap_congr fun i hi => ?_ <;> rw [Laying.sortAll_get _ hc hi]
  · rw [seedsOf, seedsOf, seedsOf, seedsOf, List.flatMap_congr fun b hb => (h i hi b hb).1,
      List.flatMap_congr fun b hb => (h i hi b (List.mem_of_mem_take hb)).2.1 hb]
  · rw [gather, gather, List.flatMap_congr fun b hb => (h i hi b hb).2.2]

end Refine.Freshet.Whole.Spares
