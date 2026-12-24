import Refine.Freshet.Proof.Carry.Echo.Values
import Common.Tools.RingRot
/-! # The points of a party as the model's part and the reduction's part -/
noncomputable section
namespace Refine.Freshet.Whole.Echo
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length)
open Refine.RangeKeys.Bridge (ofFn_get flatten_get flatten_length cut_flatten flatMap_range)

/-- The values x are the sums of v and z. -/
def Adds (v z x : Vals) : Prop := v.length = z.length ∧ x = addVals v z
theorem Adds.append {v z x v' z' x' : Vals} (h : Adds v z x) (h' : Adds v' z' x') : Adds (v ++ v') (z ++ z') (x ++ x') :=
  ⟨by rw [List.length_append, List.length_append, h.1, h'.1], by rw [h.2, h'.2]; exact (List.zipWith_append h.1).symm⟩
theorem Adds.flatMap {α : Type} {L : List α} {v z x : α → Vals} (h : ∀ i ∈ L, Adds (v i) (z i) (x i)) :
    Adds (L.flatMap v) (L.flatMap z) (L.flatMap x) := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih => exact (h a List.mem_cons_self).append (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
theorem Adds.flatten {n : ℕ} {v z x : Fin n → Vals} (h : ∀ i, Adds (v i) (z i) (x i)) :
    Adds (List.ofFn v).flatten (List.ofFn z).flatten (List.ofFn x).flatten := by
  simp only [List.ofFn_eq_map, ← List.flatMap_def]
  exact .flatMap fun i _ => h i
theorem Adds.ofFn {n : ℕ} (a b : Fin n → Fq) : Adds (.ofFn a) (.ofFn b) (.ofFn (a + b)) :=
  ⟨by simp only [List.length_ofFn], List.ext_getElem (by simp only [addVals, List.length_zipWith, List.length_ofFn, min_self]) fun _ _ _ => by
    simp only [addVals, List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply]⟩
theorem Adds.plus {v z x : Vals} (h : Adds v z x) : plus (pack z) v = pack x := by
  rw [Whole.plus, h.1, Refine.RangeKeys.unpack_pack, h.2]; rfl
theorem rep_get (n k : ℕ) : (List.replicate n (0 : Fq))[k]! = 0 := by
  by_cases h : k < n
  · rw [getElem!_pos _ k (by simpa using h), List.getElem_replicate]
  · rw [getElem!_neg _ k (by simpa using h)]; rfl
theorem cut_ofFn {v : Vals} {a n : ℕ} (h : a + n ≤ v.length) {f : Fin n → Fq} (e : ∀ k : Fin n, v[a + k.val]! = f k) : cut v a n = .ofFn f :=
  have l : (cut v a n).length = n := by rw [cut_length]; omega
  list_ext! (l.trans List.length_ofFn.symm) fun k hk => by
    rw [l] at hk
    rw [cut_get _ _ _ _ hk, e ⟨k, hk⟩]; exact (ofFn_get f ⟨k, hk⟩).symm
theorem cut_taken {α : Type} [Inhabited α] {n m c : ℕ} (f : Fin n → List α) (hf : ∀ a, (f a).length = m) (hc : c ≤ n) (a : Fin n) (ha : a.val < c) :
    cut ((List.ofFn f).take c).flatten (m * a.val) m = f a := by
  have l : ((List.ofFn f).take c).flatten.length = m * c := by
    rw [← List.flatMap_id, flatMap_len (n := m) fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx); exact hf i,
      List.length_take, List.length_ofFn, min_eq_left hc]
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ] at this
  rw [← cut_flatten f hf a, ← List.take_append_drop c (List.ofFn f), List.flatten_append, List.take_append_drop, cut, cut,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y}
theorem flat_length {n k : ℕ} (v : Fin n → Fin k → Fq) : (flat v).length = k * n := flatten_length _ fun _ => List.length_ofFn
theorem lowOf_op (ok : Y.Ok) (h : Dealing.Holding Y.G) (m : Masks Y) (b : Lot Y) (hb : b.val < Y.shape.keyLots) (k : Fin 17) :
    (lowOf h m)[17 * Y.lots + 17 * b.val + k.val]! = h.op b k := by
  have := keyLots_lt ok; have := k.isLt
  have l1 : ∀ v : Lot Y → Fin 17 → Fq, (flat v).length = 17 * Y.lots := flat_length
  rw [lowOf, List.append_assoc, List.append_assoc, List.append_assoc, append_get!, l1, if_neg (by omega), append_get!,
    if_pos (by rw [List.length_take, l1]; omega), take_get! _ _ _ (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, flat,
    flatten_get _ (fun _ => List.length_ofFn) b k.isLt, ofFn_get]
theorem lowOf_master (ok : Y.Ok) (h : Dealing.Holding Y.G) (m : Masks Y) (k : Fin 17) :
    (lowOf h m)[17 * Y.lots + 17 * Y.shape.keyLots + k.val]! = h.master k := by
  have := keyLots_lt ok; have := k.isLt
  have l1 : ∀ v : Lot Y → Fin 17 → Fq, (flat v).length = 17 * Y.lots := flat_length
  have l2 : (flat h.seed ++ (flat h.op).take (17 * Y.shape.keyLots)).length = 17 * Y.lots + 17 * Y.shape.keyLots := by
    rw [List.length_append, List.length_take, l1, l1]; omega
  rw [lowOf, List.append_assoc, List.append_assoc, append_get!, l2, if_neg (by omega), append_get!,
    if_pos (by rw [List.length_ofFn]; omega), Nat.add_sub_cancel_left, ofFn_get]
theorem highOf_vec (h : Dealing.Holding Y.G) (m : Masks Y) (b : Lot Y) : vecAt (highOf h m) (Y.s.width * b.val) Y.G.views.Gp = h.packed b := by
  funext k
  have w : Y.G.views.Gp * 256 = Y.s.width := Oracle.width_eq
  have hk : k.val < Y.s.width := w ▸ k.isLt
  have l1 : (flat h.packed).length = Y.s.width * Y.lots := w ▸ flat_length _
  have := Nat.mul_le_mul_left Y.s.width (Nat.succ_le_of_lt b.isLt)
  rw [Nat.mul_succ] at this
  rw [vecAt, highOf, append_get!, if_pos (by rw [l1]; omega), flat, flatten_get _ (fun _ => List.length_ofFn.trans w) b hk]
  exact ofFn_get _ k
theorem rowVals_zero (ok : Y.Ok) : List.replicate (36 * Y.G.V) 0 = rowVals (Y := Y) 0 :=
  Columns.eq_rowVals ok (List.length_replicate ..) fun _ _ => by simp only [ofVals, rep_get, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero]; rfl

variable {N : Party Y → Notes Y} {p : Dealing.Process Y.G} {z x : Held} {i : Party Y}
variable (ok : Y.Ok) (hg : g.s = Y.s) (h : HeldRel T a g κ l N p z x) (hi : (N l).got i ≠ none)
include ok hg h hi
/-- Seventeen values of the low row from place c, which a holding gives as part. -/
theorem low_adds {c : ℕ} (hc : c + 17 ≤ Y.shape.low g) (part : Dealing.Holding Y.G → Op) (e : ∀ u m (k : Fin 17), (lowOf u m)[c + k.val]! = part u k) :
    Adds (.ofFn (if i ∈ Y.C then 0 else ((p.got i).map fun t => part t.2.2.1).getD 0)) (cut z.low[i.val]! c 17) (cut x.low[i.val]! c 17) := by
  obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨u, m, a1, a2, -, -, -, -, a7⟩ := h.some i y ey
  have ex : cut x.low[i.val]! c 17 = .ofFn (part u) := by rw [a2]; exact cut_ofFn (by rwa [lowOf_length ok hg]) (e u m)
  split_ifs at a7 ⊢
  · rw [a7.1, ex]; simpa only [zero_add] using Adds.ofFn 0 (part u)
  · rw [ex, a7.2.2.2.1, a1, cut_ofFn (f := 0) (by rwa [List.length_replicate]) fun _ => rep_get ..]
    simpa only [add_zero, Option.map_some, Option.getD_some] using Adds.ofFn (part u) 0
omit ok hg in
theorem high_adds (b : Lot Y) :
    vecAt x.high[i.val]! (Y.s.width * b.val) Y.G.views.Gp = p.packed i b + vecAt z.high[i.val]! (Y.s.width * b.val) Y.G.views.Gp := by
  obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨u, m, a1, -, a3, -, -, -, a7⟩ := h.some i y ey
  unfold Dealing.Process.packed
  split_ifs at a7 ⊢
  · rw [a7.2]; exact (zero_add _).symm
  · rw [a3, highOf_vec, a7.2.2.2.2.1, a1]
    exact (add_zero _).symm.trans (congrArg _ (funext fun _ => (rep_get ..).symm))
/-- The points of the rows. -/
theorem rows_parts : let c := Y.shape.locksAt g
    (∀ k < 36 * Y.G.V, (x.low[i.val]!)[c + k]! = (rowVals (p.pt i))[k]!) ∧ cut x.low[i.val]! c (36 * Y.G.V) = rowVals (p.pt i) ∧
    cut z.low[i.val]! c (36 * Y.G.V) = rowVals (if i ∈ Y.C then p.pt i else 0) ∧ (i ∉ Y.C → p.pt i = (heldOf T κ i l).rows ∧ ∃ e, e ∈ (N i).links l) := by
  intro c
  obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨u, m, a1, a2, -, -, -, -, a7⟩ := h.some i y ey
  have pt : p.pt i = u.rows := by funext v k; rw [Dealing.Process.pt, a1]; rfl
  have e1 : ∀ k < 36 * Y.G.V, (x.low[i.val]!)[c + k]! = (rowVals (p.pt i))[k]! := fun k hk => by rw [a2, pt]; exact Columns.lowOf_rows u m hg hk
  have le : c + 36 * Y.G.V ≤ Y.shape.low g := Nat.le_add_right _ 16
  have len {v : Vals} (hv : v.length = Y.shape.low g) : (cut v c (36 * Y.G.V)).length = 36 * Y.G.V := by rw [cut_length]; omega
  have lx := len (a2 ▸ lowOf_length ok hg u m : x.low[i.val]!.length = _)
  have e2 : cut x.low[i.val]! c (36 * Y.G.V) = rowVals (p.pt i) :=
    list_ext! (lx.trans (rowVals_length _).symm) fun k hk => by rw [cut_get _ _ _ _ (lx ▸ hk), e1 k (lx ▸ hk)]
  refine ⟨e1, e2, ?_, fun c => ?_⟩
  · split_ifs at a7 ⊢
    · rw [a7.1, e2]
    · have lz := len (List.length_replicate (a := (0 : Fq)))
      rw [a7.2.2.2.1, ← rowVals_zero ok]
      exact list_ext! (lz.trans List.length_replicate.symm) fun k hk => by rw [cut_get _ _ _ _ (lz ▸ hk), rep_get, rep_get]
  · rw [if_neg c] at a7
    exact ⟨a7.1 ▸ pt, a7.2.2.2.2.2.imp fun _ h => h.1⟩
omit hg in
theorem digest_part {y : Got Y} (ey : (N l).got i = some y) (b : Lot Y) (hb : b.val < Y.shape.keyLots) :
    cut x.digests[i.val]! (64 * b.val) 64 = .ofFn (y.2 b) := by
  obtain ⟨u, m, -, -, -, a4, -⟩ := h.some i y ey
  rw [a4]
  exact cut_taken _ (fun _ => List.length_ofFn) (keyLots_lt ok).le b hb

end Refine.Freshet.Whole.Echo
