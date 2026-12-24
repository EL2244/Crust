import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Statement.Fidelity.BoolHalf
import Aggregate.Inner.Statement.BoolHalf

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K) (C : Cn R)
  (B : Bool8 K R)

structure FitsR : Prop where
  A : C.A = algebraMap K R B.A
  t1 : C.t1 = algebraMap K R B.t₁
  t2 : C.t2 = algebraMap K R B.t₂
  r0 : C.r0 = B.r0
  d : ∀ k < 5, C.d k = B.d k
  Y : X.O.y 1 = B.Y
  step : ∀ k < 6, whatC X.O C (k + 1) (2 ^ (k + 1)) = 1
  x : ∀ z < 64, X.wd (2 ^ z) = B.x ^ z

def whatV (z : R) : ℕ → R
  | 0 => z
  | k + 1 => (whatV z k ^ 2 + whatV z k) * C.step k

structure Agree (rw : Rows R) (D : Drawn R) : Prop where
  lag : Tab σ rw.lag 64 D.lag
  al : Tab σ rw.al 6 D.al
  rt : Tab σ rw.rt 8 D.rt
  zt : Tab σ rw.zt 8 D.zt
  zy : Tab σ rw.zy 5 D.zy
  wb1 : Tab σ rw.wb1 25 (B.wb1 D)

def Slots (tk : List (Lc R) × List (Lc R)) (D : Drawn R) : Prop :=
  Tab σ tk.1 256 (eqv 8 D.rt) ∧ Tab σ tk.2 256 (eqv 8 D.zt)

variable {X C B} (L : ∀ a < 2 ^ 64, ∀ b < 2 ^ 64, X.wd (a ^^^ b) = X.wd a + X.wd b)
include L

theorem wd_zero : X.wd 0 = 0 := by
  have := L 0 (by norm_num) 0 (by norm_num)
  rw [Nat.xor_self] at this
  exact left_eq_add.1 this

theorem ck_zero : X.O.ck 0 = 0 := by rw [X.ck, wd_zero L, map_zero]

omit L in
theorem ck_one : X.O.ck 1 = 1 := by rw [X.ck, X.one, map_one]

omit L in
theorem pw_eq (a : R) (n : ℕ) : pw X.O a n = a ^ n := by
  induction n with
  | zero => simp [pw, ck_one]
  | succ n ih => rw [pw, ih, pow_succ]

variable (F : FitsR X C B)
include F

theorem f8_eq (v : ℕ) : f8 X.O C v = B.f8 v := by
  simp only [f8, Bool8.f8, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, sum_range_succ, sum_range_zero, pw_eq, ck_zero L, F.A]
  have e : ∀ (b : Bool) (s t : R), (if b = true then s + t else s) = s + if b = true then t else 0 := by
    intro b s t; cases b <;> simp
  simp only [e]

omit L in
theorem g_eq (k : ℕ) : g X.O C k = B.g k := by rw [g, pw_eq, F.A, Bool8.g]

omit L in
theorem tw_eq (y : ℕ) : tw X.O C y = B.tw y := by
  simp [tw, pw_eq, F.t1, F.t2, Bool8.tw]

theorem zk_eq (y : ℕ) : zk X.O C y = B.zk y := by
  simp only [zk, Bool8.zk, tw_eq F, f8_eq L F, F.t1, F.Y, ck_zero L]

theorem wo_eq (i : ℕ) : wo X.O C i = B.wo i := by rw [wo, zk_eq L F, g_eq F, Bool8.wo]

theorem wb0_eq (i : ℕ) : wb0 X.O C i = B.wb0 i := by
  simp only [wb0, Bool8.wb0, zk_eq L F, g_eq F, ck_zero L, F.d 1 (by norm_num), pow_two]

theorem whatC_eq (k z : ℕ) : whatC X.O C k z = whatV C (B.f8 z) k := by
  induction k with
  | zero => exact f8_eq L F z
  | succ k ih => simp only [whatC, whatV, ih, pow_two]

end Aggregate.Iop.Fidelity.BoolHalf
