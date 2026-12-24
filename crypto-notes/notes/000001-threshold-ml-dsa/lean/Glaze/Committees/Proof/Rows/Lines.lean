import Glaze.Committees.Statement.Rows
import Glaze.Committees.Proof.Rows.Cells
import Glaze.Committees.Proof.Rows.Tables
import Ogive.Proof.Rows.Check
/-! # Each row with its table -/
namespace Glaze.Committees
open Ogive
open Ogive.Ints hiding lines tables check ratesOk
open Common.Smoothing (force force_eq)
set_option exponentiation.threshold 1000
def lines : List (Line × Table) := rows.zip tables
/-- The line in the form that the programs on tables read. -/
def Line.three (r : Line) : Three.Line := ⟨r.N, r.ρ, r.α, r.low, r.high, r.cut, r.top, 0⟩
def ratesOk (r : Line) (R A : ℕ) (one three : List ℕ) : Bool :=
  42 * wtOne R A one (r.top + 2 * A).toNat * (R ^ r.top.toNat * 768000 ^ 256) ≤
    10000 * 2 ^ 344 * ((2 ^ 64) ^ r.top.toNat * (768000 - 1 * r.ρ.level) ^ 256) &&
  42 * wtThree R A three * 768000 ^ 256 ≤ 10000 * 2 ^ 904 * (768000 - 3 * r.ρ.level) ^ 256
/-- The places that p marks have a mass above 2^-200. -/
def heavy (p : ℤ → Bool) (l : List ℕ) (k : ℤ) : Bool := 2 ^ 640 < dotN (fun j => if p (k + j) then 1 else 0) l 0 0
/-- A list as one integer, with 900 bits for an entry, and back. -/
def pack (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ s * pack s l
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, N => force (N % 2 ^ 900) fun x => force (N / 2 ^ 900) fun M => x :: unpack n M
def width (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max a (width a n + 1)
/-- Passes the convolution on, which one product gives. -/
def withConv (m l : List ℕ) (k : List ℕ → Bool) : Bool := decide (pack 0 m * pack 0 l < 2 ^ 900) &&
  force (width m.length l.length) fun n => force (pack 900 m * pack 900 l) fun N => forceL (unpack n N) k
theorem pack_addL (s x : ℕ) : ∀ m c, pack s (addL x m c) = x * pack s m + pack s c
  | [], _ => by simp [addL, pack]
  | y :: m, [] => by simp only [addL, pack, pack_addL s x m []]; ring
  | y :: m, z :: c => by simp only [addL, pack, pack_addL s x m c]; ring
theorem pack_convL (s : ℕ) (m : List ℕ) : ∀ l, pack s (convL m l) = pack s m * pack s l
  | [] => rfl
  | x :: l => by simp only [convL, forceL_eq, id, pack_addL, pack, pack_convL s m l]; ring
theorem length_addL (x : ℕ) : ∀ m c, (addL x m c).length = max m.length c.length
  | [], _ => by simp [addL]
  | y :: m, [] => by simp [addL, length_addL x m []]
  | y :: m, z :: c => by simp [addL, length_addL x m c]
theorem length_convL (m : List ℕ) : ∀ l, (convL m l).length = width m.length l.length
  | [] => rfl
  | x :: l => by simp only [convL, forceL_eq, id, length_addL, List.length_cons, length_convL m l, width]
theorem unpack_pack : ∀ c : List ℕ, pack 0 c < 2 ^ 900 → unpack c.length (pack 900 c) = c
  | [], _ => rfl
  | x :: c, h => by
    rw [pack, pow_zero, one_mul] at h
    have p : 0 < 2 ^ 900 := Nat.two_pow_pos _
    rw [List.length_cons, unpack, force_eq, force_eq, pack, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ p, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h),
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h), Nat.zero_add, unpack_pack c (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h)]
theorem withConv_spec {m l k} (h : withConv m l k = true) : k (convL m l) = true := by
  simp only [withConv, force_eq, forceL_eq, Bool.and_eq_true, decide_eq_true_eq, ← pack_convL, ← length_convL] at h
  rw [← unpack_pack _ h.1]; exact h.2
def check (r : Line) (t : Table) : Bool :=
  force 18850675170876015535 fun R => force t.first.natAbs fun A => forceL (highs t) fun one => forceL (lows t) fun low =>
  withConv one one fun two => withConv two one fun three => withConv low low fun both => withConv both low fun under =>
  shapeOk r.three t R A one && tailsOk r.three t.first two three && omegaOk r.three t.omega R A one two three under && ratesOk r R A one three &&
    (heavy (· < r.low + 1) under (t.first + (t.first + t.first)) && heavy (r.high - 1 < ·) under (t.first + (t.first + t.first)))
/-- The checks of row number a: its table, and its figures on the table. -/
def checks (a : ℕ) : Bool := ((lines.drop a).take 1).all fun x => Cells.check x.1.ρ.g x.1.ρ.bnd x.1.ρ.level x.2
def reads (a : ℕ) : Bool := ((lines.drop a).take 1).all fun x => check x.1 x.2
end Glaze.Committees
