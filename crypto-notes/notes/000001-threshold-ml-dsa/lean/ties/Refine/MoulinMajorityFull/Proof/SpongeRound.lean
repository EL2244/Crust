import Refine.MoulinMajorityFull.Proof.SpongeMath
import Rust.MoulinMajorityFullHash.Funs
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full_hash
open Refine.MoulinMajorityFull.Keccak.Spec hiding State leftEncode
export Refine.MoulinMajorityFull.Keccak.Spec (cell round pi)

def lit (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩
theorem lit_val {n : ℕ} (h : n < 2 ^ 32) : (lit n).val = n := by
  refine (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos ?_)))
  cases System.Platform.numBits_eq <;> simp [*]
theorem ofNat_lit (n : ℕ) (h) : Usize.ofNat n h = lit n :=
  UScalar.eq_of_val_eq (by rw [lit_val (by simp [UScalar.cMax, UScalar.rMax, U32.rMax] at h; omega)]; simp)
theorem eq_ok {α : Type} {r : Result α} {x : α} (h : r ⦃ y => y = x ⦄) : r = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists h; exact e
variable {a b : ℕ}
theorem lit_add (h : a + b < 2 ^ 32) : lit a + lit b = ok (lit (a + b)) := by
  have := lit_val (n := a) (by omega); have := lit_val (n := b) (by omega); have := lit_val h
  refine eq_ok ?_; step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by omega)
theorem lit_mul (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) : lit a * lit b = ok (lit (a * b)) := by
  have h : a * b < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' ha hb
  have e := lit_val (n := a) (by omega); have e' := lit_val (n := b) (by omega); have := lit_val (n := a * b) (by omega)
  have : (lit a).val * (lit b).val ≤ Usize.max := by rw [e, e']; scalar_tac
  refine eq_ok ?_; step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx, e, e']; omega)
theorem lit_mod (ha : a < 2 ^ 32) : lit a % lit 5 = ok (lit (a % 5)) := by
  have e := lit_val ha; have e' := lit_val (n := 5) (by omega); have := lit_val (n := a % 5) (by omega)
  refine eq_ok ?_; step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx, e, e']; omega)
variable {T : Type} [Inhabited T]
theorem slice_lit (s : Slice T) (h : a < s.val.length) (h' : a < 2 ^ 32) : s.index_usize (lit a) = ok s.val[a]! := by
  have := lit_val h'
  refine eq_ok ?_; step as ⟨x, hx⟩; rw [hx, getElem!_pos s.val a h]; congr 1
theorem array_lit {n : Usize} (s : Std.Array T n) (h : a < s.val.length) (h' : a < 2 ^ 32) :
    s.index_usize (lit a) = ok s.val[a]! := by
  have := lit_val h'
  have : (lit a).val < n.val := by simpa [this] using h
  refine eq_ok ?_; step as ⟨x, hx⟩; rw [hx, getElem!_pos s.val a h]; congr 1
omit [Inhabited T] in
theorem update_lit (s : Slice T) (x : T) (h : a < s.val.length) (h' : a < 2 ^ 32) : s.update (lit a) x = ok (s.set (lit a) x) := by
  have := lit_val h'
  refine eq_ok ?_; step as ⟨x, hx⟩; exact hx

def stateOf (S l : ℕ) (a : List U64) : State := Vector.ofFn fun i => (a[S * i.val + l]!).bv
theorem stateOf_one (a : List U64) : stateOf 1 0 a = lanes a := by simp [stateOf, lanes]
variable {S l : ℕ}
theorem place_lt {f : ℕ} (hl : l < S) (hf : f < 25) : S * f + l < 25 * S := by
  have := Nat.mul_le_mul_left S (show f + 1 ≤ 25 from hf); rw [Nat.mul_add_one] at this; omega
theorem lane_stateOf (a : List U64) {i : ℕ} (h : i < 25) : lane (stateOf S l a) i = (a[S * i + l]!).bv := by simp [lane, stateOf, h]
theorem place_inj {l' i j : ℕ} (hl : l < S) (hl' : l' < S) (h : S * i + l = S * j + l') : i = j ∧ l = l' := by
  have a := congrArg (· % S) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at a
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < S) (by omega), a⟩
theorem stateOf_set {n : List U64} (hl : l < S) (hn : n.length = 25 * S) (i : ℕ) (v : U64) :
    stateOf S l (n.set (S * i + l) v) = (stateOf S l n).setIfInBounds i v.bv := by
  refine lane_ext fun j hj => ?_
  rw [lane_set, lane_stateOf _ hj, lane_stateOf _ hj]
  by_cases h : i = j
  · subst h; rw [if_pos ⟨rfl, hj⟩, getElem!_pos _ _ (by simpa [hn] using place_lt hl hj)]; simp
  · rw [if_neg (fun x => h x.1)]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (mt (fun e => (place_inj hl hl e).1) h)]
theorem stateOf_other {n : List U64} {l' : ℕ} (hl : l < S) (hl' : l' < S) (h : l ≠ l') (i : ℕ) (v : U64) :
    stateOf S l' (n.set (S * i + l) v) = stateOf S l' n := by
  refine lane_ext fun j hj => ?_
  rw [lane_stateOf _ hj, lane_stateOf _ hj]
  simp [List.getElem!_eq_getElem?_getD, mt (fun e => (place_inj (i := i) (j := j) hl hl' e).2) h]

def moved (S l : ℕ) (a d : List U64) (y x : ℕ) : U64 := let f := (x + 3 * y) % 5 + 5 * x
  core.num.U64.rotate_left (a[S * f + l]! ^^^ d[f % 5]!) hash.TURNS.val[f]!
def mixed (S l : ℕ) (a d : List U64) (y x : ℕ) : U64 :=
  moved S l a d y x ^^^ (~~~moved S l a d y ((x + 1) % 5) &&& moved S l a d y ((x + 2) % 5))
def rowSet (S l : ℕ) (n : List U64) (y : ℕ) (m : ℕ → U64) : List U64 :=
  ((((n.set (S * (0 + 5 * y) + l) (m 0)).set (S * (1 + 5 * y) + l) (m 1)).set (S * (2 + 5 * y) + l) (m 2)).set
    (S * (3 + 5 * y) + l) (m 3)).set (S * (4 + 5 * y) + l) (m 4)
set_option maxRecDepth 4000 in
theorem row_spec (hS : S ≤ 4) (hl : l < S) (a next : Slice U64) (d : Std.Array U64 5#usize) (ha : a.val.length = 25 * S)
    (hn : next.val.length = 25 * S) {y : ℕ} (hy : y < 5) :
    hash.row (lit S) a d next (lit l) (lit y) ⦃ r => r.val = rowSet S l next.val y (mixed S l a.val d.val y) ⦄ := by
  have hd : d.val.length = 5 := Array.length_eq d
  have ht : hash.TURNS.val.length = 25 := Array.length_eq _
  unfold hash.row
  simp (disch := first | omega | exact (place_lt hl (by omega)).trans_le (by omega) | (simp only [Slice.set_val_eq, List.length_set, Array.make, Array.from_val, List.length_cons, List.length_nil]; first | omega | exact (place_lt hl (by omega)).trans_le (by omega))) only
    [ofNat_lit, lit_add, lit_mul, lit_mod, slice_lit, array_lit, update_lit, bind_tc_ok, Std.lift, Array.make, Array.from_val,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMod, spec_ok, Slice.set_val_eq, lit_val]
  simp only [rowSet, mixed, moved, Nat.reduceAdd, Nat.reduceMod]
@[simp] theorem rowSet_length (n y m) : (rowSet S l n y m).length = n.length := by simp [rowSet]
theorem rowSet_other {l' : ℕ} (hl : l < S) (hl' : l' < S) (h : l ≠ l') (n y m) : stateOf S l' (rowSet S l n y m) = stateOf S l' n := by
  simp only [rowSet, stateOf_other hl hl' h]
theorem rowSet_lane (hl : l < S) {n : List U64} (hn : n.length = 25 * S) (y m) {j : ℕ} (hj : j < 25) :
    lane (stateOf S l (rowSet S l n y m)) j = if j / 5 = y then (m (j % 5)).bv else lane (stateOf S l n) j := by
  simp (disch := simpa using hn) only [rowSet, stateOf_set hl, lane_set]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) : cell (cells f) x y = f (x % 5) (y % 5) := by
  rw [cell, lane_cells _ _ (by omega)]; congr 1 <;> omega
theorem turns_at : ∀ u < 5, ∀ x < 5, hash.TURNS.val[u + 5 * x]!.val = offset u x := by unfold hash.TURNS; decide +kernel
def Sums (A : State) (d : List U64) : Prop := ∀ x < 5, d[x]!.bv = parity A (x + 4) ^^^ (parity A (x + 1)).rotateLeft 1
theorem moved_bv {a d : List U64} (h : Sums (stateOf S l a) d) {x y : ℕ} (hx : x < 5) (hy : y < 5) :
    (moved S l a d y x).bv = cell (pi (rho (theta (stateOf S l a)))) x y := by
  have hu : (x + 3 * y) % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [pi, cell_cells, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, rho, cell_cells, Nat.mod_eq_of_lt hx, theta, cell_cells,
    Nat.mod_mod, Nat.mod_eq_of_lt hx, ← h _ hu, ← turns_at _ hu x hx, cell, Nat.mod_mod, Nat.mod_eq_of_lt hx,
    lane_stateOf _ (by omega), moved, show ((x + 3 * y) % 5 + 5 * x) % 5 = (x + 3 * y) % 5 by omega]
  rfl
theorem mixed_bv {a d : List U64} (h : Sums (stateOf S l a) d) {j : ℕ} (hj : j < 25) :
    (mixed S l a d (j / 5) (j % 5)).bv = lane (chi (pi (rho (theta (stateOf S l a))))) j := by
  have e (B : State) (x y) : cell B (x % 5) y = cell B x y := by rw [cell, Nat.mod_mod, cell]
  have hy : j / 5 < 5 := by omega
  rw [chi, lane_cells _ _ hj, ← moved_bv h (by omega) hy, ← e _ (j % 5 + 1), ← e _ (j % 5 + 2), ← moved_bv h (by omega) hy,
    ← moved_bv h (by omega) hy]
  rfl
def Turned (S l : ℕ) (next r : List U64) (A : State) : Prop :=
  r.length = 25 * S ∧ stateOf S l r = A ∧ ∀ l' < S, l ≠ l' → stateOf S l' r = stateOf S l' next
theorem rows_spec (hS : S ≤ 4) (hl : l < S) (a next : Slice U64) (d : Std.Array U64 5#usize) (c : U64) (ha : a.val.length = 25 * S)
    (hn : next.val.length = 25 * S) (h : Sums (stateOf S l a.val) d.val) : (do
      let n1 ← hash.row (lit S) a d next (lit l) (lit 0); let n2 ← hash.row (lit S) a d n1 (lit l) (lit 1)
      let n3 ← hash.row (lit S) a d n2 (lit l) (lit 2); let n4 ← hash.row (lit S) a d n3 (lit l) (lit 3)
      let n5 ← hash.row (lit S) a d n4 (lit l) (lit 4)
      let x ← n5.index_usize (lit l); n5.update (lit l) (x ^^^ c)) ⦃ r =>
    Turned S l next.val r.val (round (stateOf S l a.val) c.bv) ⦄ := by
  refine spec_bind (row_spec hS hl a next d ha hn (by decide)) fun n1 e1 => ?_
  have l1 : n1.val.length = 25 * S := by simp [e1, hn]
  refine spec_bind (row_spec hS hl a n1 d ha l1 (by decide)) fun n2 e2 => ?_
  have l2 : n2.val.length = 25 * S := by simp [e2, l1]
  refine spec_bind (row_spec hS hl a n2 d ha l2 (by decide)) fun n3 e3 => ?_
  have l3 : n3.val.length = 25 * S := by simp [e3, l2]
  refine spec_bind (row_spec hS hl a n3 d ha l3 (by decide)) fun n4 e4 => ?_
  have l4 : n4.val.length = 25 * S := by simp [e4, l3]
  refine spec_bind (row_spec hS hl a n4 d ha l4 (by decide)) fun n5 e5 => ?_
  have l5 : n5.val.length = 25 * S := by simp [e5, l4]
  have all : stateOf S l n5.val = chi (pi (rho (theta (stateOf S l a.val)))) := lane_ext fun j hj => by
    rw [← mixed_bv h hj, e5, rowSet_lane hl l4 _ _ hj, e4, rowSet_lane hl l3 _ _ hj, e3, rowSet_lane hl l2 _ _ hj, e2,
      rowSet_lane hl l1 _ _ hj, e1, rowSet_lane hl hn _ _ hj]
    split_ifs <;> first | omega | simp only [*]
  rw [slice_lit _ (by omega) (by omega), bind_tc_ok, update_lit _ _ (by omega) (by omega), spec_ok, Slice.set_val_eq,
    lit_val (by omega)]
  generalize hv : n5.val[l]! ^^^ c = v
  have e0 : n5.val.set l v = n5.val.set (S * 0 + l) v := by simp
  rw [e0]
  refine ⟨by simp [l5], ?_, fun l' hl' ne => ?_⟩
  · rw [stateOf_set hl l5]
    unfold round
    rw [← all]
    refine Vector.ext fun j _ => ?_
    have : U64.bv v = (stateOf S l n5.val)[0] ^^^ c.bv := by simp [stateOf, ← hv]
    rw [this]
    simp [iota, Vector.getElem_setIfInBounds, Vector.getElem_set]
  · simp only [stateOf_other hl hl' ne, e5, e4, e3, e2, e1, rowSet_other hl hl' ne]
theorem column_eq (hS : S ≤ 4) (hl : l < S) (a : Slice U64) (ha : a.val.length = 25 * S) {x : ℕ} (hx : x < 5) :
    ∃ v, hash.column (lit S) a (lit l) (lit x) = ok v ∧ v.bv = parity (stateOf S l a.val) x := by
  have := place_lt hl (show x + 20 < 25 by omega)
  rw [Nat.mul_add] at this
  unfold hash.column
  simp (disch := omega) only [ofNat_lit, lit_add, lit_mul, slice_lit, bind_tc_ok, Std.lift]
  refine ⟨_, rfl, ?_⟩
  simp (disch := omega) only [parity, cell, lane_stateOf, Nat.reduceMod, Nat.reduceMul, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mul_add,
    Nat.mul_comm S 5, Nat.mul_comm S 10, Nat.mul_comm S 15, Nat.mul_comm S 20, Nat.add_right_comm _ _ l]
  rfl
set_option maxRecDepth 4000 in
theorem turn_spec (hS : S ≤ 4) (hl : l < S) (a next : Slice U64) (c : U64) (ha : a.val.length = 25 * S) (hn : next.val.length = 25 * S) :
    hash.turn (lit S) a next (lit l) c ⦃ r => Turned S l next.val r.val (round (stateOf S l a.val) c.bv) ⦄ := by
  obtain ⟨c0, e0, p0⟩ := column_eq hS hl a ha (x := 0) (by decide)
  obtain ⟨c1, e1, p1⟩ := column_eq hS hl a ha (x := 1) (by decide)
  obtain ⟨c2, e2, p2⟩ := column_eq hS hl a ha (x := 2) (by decide)
  obtain ⟨c3, e3, p3⟩ := column_eq hS hl a ha (x := 3) (by decide)
  obtain ⟨c4, e4, p4⟩ := column_eq hS hl a ha (x := 4) (by decide)
  unfold hash.turn
  simp (disch := first | omega | (simp only [Array.make, Array.from_val, List.length_cons, List.length_nil]; omega)) only
    [ofNat_lit, e0, e1, e2, e3, e4, lit_add, lit_mod, array_lit, bind_tc_ok, Std.lift, Array.make, Array.from_val,
      List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceMod]
  with_reducible refine rows_spec hS hl a next _ c ha hn ?_
  intro x hx
  have p (x : ℕ) : parity (stateOf S l a.val) x = parity (stateOf S l a.val) (x % 5) := by simp only [parity, cell, Nat.mod_mod]
  rw [p, p (x + 1), Array.from_val]
  interval_cases x <;> simp only [Nat.reduceAdd, Nat.reduceMod, ← p0, ← p1, ← p2, ← p3, ← p4] <;> rfl
end Refine.MoulinMajorityFull.Keccak
