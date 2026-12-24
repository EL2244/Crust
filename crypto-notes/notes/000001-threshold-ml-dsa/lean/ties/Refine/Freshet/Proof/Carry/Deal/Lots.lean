import Refine.Freshet.Proof.Carry.Deal.Points
import Refine.Freshet.Proof.Carry.Oracles
/-! # The lots of a dealer who reads the model's tables -/
noncomputable section
namespace Refine.Freshet.Whole.Deal
open Common Rust Spec Prepare Prepare.Sharing Classical Function
open Refine.Nilas (label first bodyBytes padBytes drawnVec used)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok lagrange_eval)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Oracle

section
variable {α : Type} {n m : ℕ} {f : ℕ → List α} {u : Fin n → List α}
theorem range_take (hm : m ≤ n) (h : ∀ b : Fin n, b.val < m → f b = u b) : (List.range m).flatMap f = ((List.ofFn u).take m).flatten := by
  rw [List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp; omega) fun k h1 _ => ?_)
  have : k < m := by simpa using h1
  simpa using h ⟨k, by omega⟩ this
theorem range_drop (h : ∀ b : Fin n, m ≤ b.val → f b = u b) : (List.range' m (n - m)).flatMap f = ((List.ofFn u).drop m).flatten := by
  rw [List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp) fun k h1 _ => ?_)
  have : k < n - m := by simpa using h1
  simpa using h ⟨m + k, by omega⟩ (Nat.le_add_right ..)
theorem take_flatten {c : ℕ} (hm : m ≤ n) (h : ∀ b, (u b).length = c) : (List.ofFn u).flatten.take (c * m) = ((List.ofFn u).take m).flatten := by
  rw [← List.take_sum_flatten, List.map_ofFn, show List.length ∘ u = fun _ => c from funext h, List.ofFn_const, List.take_replicate,
    List.sum_replicate, min_eq_left hm, smul_eq_mul, mul_comm]
end

variable [Lock] {Y : Setting} (T : Y.Table) (a : Rho × Mat) (κ : Fin Y.U) (l : Party Y)
/-- The 48 bytes that open a nonce lot. -/
def opening (b : Lot Y) : Bytes := cut (.ofFn (drawOf T κ l b).1) (Y.reads b) 48
/-- The oracles give the lots of the model, and list the openings as hide. -/
structure Lots (O : Oracles) (g : Group) (sh : Shape) (sid : Bytes) (hide : Lot Y → Fin 48 → Fin 256) : Prop where
  (lot : ∀ b : Lot Y, let o := outOf T a.2 κ l; let v := drawOf T κ l b
    Prepare.form O g sh sid (l + 1) b (seedBytes (.ofFn ((coinsOf T κ l).seed b).1)) =
      ⟨⟨Y.drawn b v.1, opening T κ l b, .ofFn v.2⟩, if b.val < Y.shape.keyLots then bodyBytes (o.bodies b).1 else padBytes (o.bodies b).2,
        if b.val < Y.shape.keyLots then .ofFn (o.cm b) else zeros 64⟩)
  (listed : ∀ b : Lot Y, listed O sid (l + 1) b (seedBytes (.ofFn (coinsOf T κ l).master.1)) (opening T κ l b) = .ofFn (hide b))
variable {T a κ l} {O : Oracles} {g : Group} {sh : Shape} {sid : Bytes} {hide : Lot Y → Fin 48 → Fin 256}

/-- The digests of the key lots, and the bodies and listed openings. -/
def digestsOf (o : DealOut Y.G) : Bytes := ((List.ofFn fun b => List.ofFn (o.cm b)).take Y.shape.keyLots).flatten
def backOf (o : DealOut Y.G) (hide : Lot Y → Fin 48 → Fin 256) : Bytes :=
  (List.ofFn fun b => if b.val < Y.shape.keyLots then bodyBytes (o.bodies b).1 else padBytes (o.bodies b).2).flatten ++
    ((List.ofFn fun b => List.ofFn (hide b)).drop Y.shape.keyLots).flatten
omit [Lock] in
theorem flat_len {n m : ℕ} (v : Fin n → Fin m → Fq) : (flat v).length = m * n := flatten_length _ fun _ => List.length_ofFn
/-- The rows at zero and at the slots are the model's. -/
theorem new_eq (hg : g.s = Y.s) (hs : Sizes Y g sh) (r : Lots T a κ l O g sh sid hide) : Dealing.new O g sh sid (l + 1) (freshOf T κ l) =
    ⟨[lowCoef T κ l 0], .ofFn fun u => highGiven T κ l (.inl u), digestsOf (outOf T a.2 κ l), backOf (outOf T a.2 κ l) hide⟩ := by
  have ks : Y.shape.keyLots ≤ Y.lots := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  generalize hA : flat (fun b => ((coinsOf T κ l).seed b).1) = A
  generalize hB : List.ofFn (coinsOf T κ l).master.1 ++ rowVals (fun v k => (coinsOf T κ l).rows v k 0) ++
    List.ofFn (fun r => ((coinsOf T κ l).maskF r).1) = B
  generalize hC : flat (fun u r => ((coinsOf T κ l).maskE r).1 u) = C
  have fr : freshOf T κ l = A ++ B ++ C := by rw [← hA, ← hB, ← hC]; simp only [freshOf, List.append_assoc]
  have lA : A.length = 17 * Y.lots := hA ▸ flat_len _
  have lB : B.length = sh.low g - sh.masterAt g := by
    rw [← hB, Shape.low, Shape.locksAt, hs.views]
    simp only [List.length_append, rowVals_length, List.length_ofFn]
    show 17 + 36 * Y.G.V + 16 = _
    omega
  have sd : ∀ b : Lot Y, cut (A ++ B ++ C) (17 * b.val) 17 = .ofFn ((coinsOf T κ l).seed b).1 := fun b => by
    have := b.isLt
    rw [List.append_assoc, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ← hA]
    exact cut_flatten _ (fun _ => List.length_ofFn) b
  have ms : cut (A ++ B ++ C) A.length 17 = .ofFn (coinsOf T κ l).master.1 := by
    rw [List.append_assoc, cut, List.drop_left, ← hB, List.append_assoc, List.append_assoc, List.take_left' List.length_ofFn]
  have lot := r.lot
  simp only [← sd] at lot
  simp only [Dealing.new, fr, hs.openingsAt, ← lA, ← lB, ms, hs.keyLots, hs.lots, hg]
  congr 1
  · rw [List.append_assoc A, List.take_left, ← List.append_assoc A, Refine.RangeKeys.Bridge.cut_append _ _ _ rfl rfl]
    refine congrArg (fun z => [z]) ((congrArg (A ++ · ++ B) (range_take (u := fun b => .ofFn (if b.val < Y.G.ks then (drawOf T κ l b).2 else 0))
      ks fun b hb => by rw [lot b]; exact congrArg List.ofFn (if_pos hb).symm)).trans ?_)
    rw [← take_flatten ks fun _ => List.length_ofFn, ← hA, ← hB]
    simp only [lowCoef, lowOf, List.append_assoc]
    rfl
  · refine List.ext_getElem (by simp) fun u h1 h2 => ?_
    have hu : u < Y.s.slots := by simpa using h2
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, highGiven, flatMap_range, ← List.length_append]
    congr 1
    · refine congrArg _ (congrArg _ (funext fun b : Lot Y => list_ext! (by rw [atSlot_length, List.length_ofFn]; exact mul_comm ..) fun k hk => ?_))
      have hk : k < Y.G.views.Gp * 256 := by rw [atSlot_length] at hk; exact hk.trans_eq (mul_comm ..)
      rw [ofFn_get _ ⟨k, hk⟩, lot b]
      exact atSlot_eq (St := Y.G.views) _ _ rfl rfl ⟨u, hu⟩ ⟨k, hk⟩
    · rw [cut, ← List.drop_drop, List.drop_left, ← hC]
      exact cut_flatten (fun u : Fin Y.s.slots => List.ofFn fun r => ((coinsOf T κ l).maskE r).1 u) (fun _ => List.length_ofFn) ⟨u, hu⟩
  · exact range_take ks fun b hb => by rw [lot b]; exact if_pos hb
  · rw [flatMap_range]
    exact congrArg₂ _ (congrArg _ (congrArg _ (funext fun b : Lot Y => by rw [lot b])))
      (range_drop (n := Y.lots) fun b _ => by rw [lot b, r.listed])

end Refine.Freshet.Whole.Deal
