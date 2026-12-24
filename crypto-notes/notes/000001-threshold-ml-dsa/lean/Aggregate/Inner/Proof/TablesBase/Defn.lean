import Aggregate.Inner.Statement.Tables
import Aggregate.Outer.Proof.Constraints.Aff

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Tables

open Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step

section Ring
variable {R : Type} [CommRing R]

theorem slot_rounds (V : ValsA R) : ∀ (k : ℕ) (c : R),
    rounds V.slotStep k c = rounds V.slotStep k 0 + c * ∏ j ∈ range k, V.xs j
  | 0, c => by simp [rounds]
  | k + 1, c => by
    rw [rounds, rounds, slot_rounds V k (V.slotStep k c), slot_rounds V k (V.slotStep k 0),
      prod_range_succ]
    unfold ValsA.slotStep
    ring

def acc (V : ValsA R) (B : ValsB R) (n h : ℕ) : ℕ → R
  | 0 => 0
  | q + 1 => ∑ c ∈ range 69, V.wc c * B.leaf q (leafCol n c h) + B.mu * acc V B n h q

theorem acc_sum (V : ValsA R) (B : ValsB R) (n : ℕ) : ∀ q,
    B.mu * ∑ h ∈ range 4, V.r ^ (64 * h) * acc V B n h q =
      ∑ i ∈ range q, B.mu ^ (q - i) * B.yq V n i
  | 0 => by simp [acc]
  | q + 1 => by
    have e : ∑ i ∈ range q, B.mu ^ (q + 1 - i) * B.yq V n i =
        B.mu * ∑ i ∈ range q, B.mu ^ (q - i) * B.yq V n i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show q + 1 - i = q - i + 1 by have := mem_range.1 hi; omega]; ring
    have y : B.yq V n q = ∑ h ∈ range 4, V.r ^ (64 * h) *
        ∑ c ∈ range 69, V.wc c * B.leaf q (leafCol n c h) := by
      rw [ValsB.yq, sum_comm]
      exact sum_congr rfl fun h _ => by rw [mul_sum]; exact sum_congr rfl fun c _ => mul_assoc _ _ _
    rw [sum_range_succ (n := q), e, ← acc_sum V B n q, y, Nat.add_sub_cancel_left, pow_one, ← mul_add]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by rw [acc]; ring

theorem eqZ_split (a b : ℕ) (p : ℕ → R) (j : ℕ) : eqZ (a + b) p j =
    eqZ b (fun k => p (a + k)) (j / 2 ^ a) * eqZ a (fun k => p (0 + k)) (j % 2 ^ a) := by
  unfold eqZ
  rw [prod_range_add, mul_comm]
  congr 1
  · exact prod_congr rfl fun k _ => by rw [Nat.testBit_div_two_pow, add_comm k a]
  · exact prod_congr rfl fun k hk => by
      simp [Nat.testBit_mod_two_pow, mem_range.1 hk]

theorem eqZ_low {k j : ℕ} (x : ℕ → R) (hj : j < 2 ^ k) : eqZ (k + 1) x j = eqZ k x j * (1 - x k) := by
  rw [eqZ, prod_range_succ, Front.testBit_low hj]; rfl

theorem eqZ_high {k j : ℕ} (x : ℕ → R) (hj : j < 2 ^ k) :
    eqZ (k + 1) x (2 ^ k + j) = eqZ k x j * x k := by
  rw [eqZ, prod_range_succ, Front.testBit_high hj, if_pos rfl, eqZ]
  exact congrArg (· * _) (prod_congr rfl fun b hb => by rw [Front.testBit_add_lt _ (mem_range.1 hb)])

theorem eqZ_all (x : ℕ → R) : ∀ k, ∑ j ∈ range (2 ^ k), eqZ k x j = 1
  | 0 => by simp [eqZ]
  | k + 1 => by
    rw [Front.sum_pow_succ, sum_congr rfl fun j hj => by
      rw [eqZ_low x (mem_range.1 hj), eqZ_high x (mem_range.1 hj), ← mul_add, sub_add_cancel,
        mul_one], eqZ_all x k]

def bitR (R : Type) [CommRing R] (s k : ℕ) : R := if s.testBit k then 1 else 0

def eS (x : ℕ → R) (s k : ℕ) : R := 1 - x k - bitR R s k + 2 * (x k * bitR R s k)

theorem sel_low (x : ℕ → R) (s : ℕ) : ∀ k, ∑ i ∈ range k,
    (1 - x (k - 1 - i)) * (∏ u ∈ range i, eS x s (k - 1 - u)) * bitR R s (k - 1 - i) =
      ∑ j ∈ range (s % 2 ^ k), eqZ k x j
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    have e : ∀ i ∈ range k, (1 - x (k + 1 - 1 - (i + 1))) *
        (∏ u ∈ range (i + 1), eS x s (k + 1 - 1 - u)) * bitR R s (k + 1 - 1 - (i + 1)) =
        (1 - x (k - 1 - i)) * (∏ u ∈ range i, eS x s (k - 1 - u)) * bitR R s (k - 1 - i) *
          eS x s k := by
      intro i _
      rw [prod_range_succ', show k + 1 - 1 - (i + 1) = k - 1 - i by omega,
        prod_congr rfl fun u _ => by rw [show k + 1 - 1 - (u + 1) = k - 1 - u by omega]]
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      ring
    have hm : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    rw [sum_range_succ', sum_congr rfl e, ← sum_mul, sel_low x s k, Nat.mod_pow_succ,
      ← Nat.toNat_testBit]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, range_zero, prod_empty, eS, bitR]
    cases s.testBit k
    · simp only [Bool.toNat_false, mul_zero, add_zero, Bool.false_eq_true, if_false, sub_zero]
      rw [sum_mul]
      exact sum_congr rfl fun j hj => (eqZ_low x ((mem_range.1 hj).trans hm)).symm
    · simp only [Bool.toNat_true, mul_one, if_true]
      rw [add_comm (s % 2 ^ k), sum_range_add,
        sum_congr rfl fun j hj => eqZ_low x (mem_range.1 hj), ← sum_mul, eqZ_all,
        sum_congr rfl fun j hj => eqZ_high x ((mem_range.1 hj).trans hm), ← sum_mul]
      ring

theorem sel_eq (x : ℕ → R) {s k : ℕ} (hs : s ≤ 2 ^ k) : bitR R s k + ∑ i ∈ range k,
    (1 - x (k - 1 - i)) * (∏ u ∈ range i, eS x s (k - 1 - u)) * bitR R s (k - 1 - i) =
      ∑ j ∈ range s, eqZ k x j := by
  rw [sel_low]
  rcases hs.eq_or_lt with rfl | h
  · simp [bitR, eqZ_all]
  · rw [Nat.mod_eq_of_lt h, bitR, Front.testBit_low h]; simp

theorem geom (r : R) : ∀ k, ∏ i ∈ range k, (1 + r ^ 2 ^ i) = ∑ u ∈ range (2 ^ k), r ^ u
  | 0 => by simp
  | k + 1 => by
    rw [prod_range_succ, geom r k, Front.sum_pow_succ, sum_mul]
    exact sum_congr rfl fun u _ => by ring

def roundsX (step : ℕ → X → X) : ℕ → X → X
  | 0, c => c
  | k + 1, c => roundsX step k (step k c)

theorem den_roundsX (g : ℕ → R) {step : ℕ → X → X} {st : ℕ → R → R} : ∀ (k : ℕ) (c : X),
    (∀ i < k, ∀ e, den g (step i e) = st i (den g e)) → den g (roundsX step k c) = rounds st k (den g c)
  | 0, _, _ => rfl
  | k + 1, c, h => by
    rw [roundsX, rounds, den_roundsX g k _ fun i hi => h i (by omega), h k (by omega)]

end Ring

namespace Tabs
variable (T : Tabs)

def ch (i : ℕ) : X := v 8 i 0
def rd (i : ℕ) : X := v 6 (2 * T.place (T.n + 1 + i)) 1
def lf (q c : ℕ) : X := v 7 (2 * T.place (T.n + 1 + (5 * T.n + 278 + q)) + c) 0
def rX : X := ch (T.n + 257)
def phiX : X := ch (5 * T.n + 276)
def muX : X := ch (5 * T.n + 277)
def tfX (k : ℕ) : X := ch (T.n - k)
def xsX (k : ℕ) : X := ch (T.n + 258 + 4 * (T.n - 1 - k) + 3)
def dX (k j : ℕ) : X := T.rd (T.n + 258 + 4 * (T.n - 1 - k) + j)
def mqX (u : ℕ) : X := T.rd (T.n + 1 + u)
def vX (i : ℕ) : X := T.rd (5 * T.n + 258 + i)
def mX (k j : ℕ) : X := T.rd (5 * T.n + 278 + T.nq + 3 * (T.n + 5 - k) + j)
def yX (k : ℕ) : X := ch (5 * T.n + 278 + T.nq + 3 * (T.n + 5 - k) + 2)
def fX : X := T.rd (8 * T.n + 296 + T.nq)
def uX : X := T.rd (8 * T.n + 297 + T.nq)
def bS (k : ℕ) : X := v 6 (2 * T.place (T.n - k)) 1
def bL (k : ℕ) : X := v 7 (2 * T.place (T.n - k)) 0
def len (g : ℕ) : ℕ := if g < 2 then 3 else T.n / 2
def off (g : ℕ) : ℕ := if g = 0 then T.n else if g = 1 then T.n + 3 else if g % 2 = 0 then 0 else T.n / 2
def first (g : ℕ) : ℕ :=
  if g = 0 then 128 else if g = 1 then 135 else if g = 2 then 142 else 142 + (2 ^ (T.n / 2) - 1)
def coX (g k : ℕ) : X := if g < 4 then T.yX (T.off g + k) else T.xsX (T.off g + k)
def oX (k : ℕ) : X := .pow (ch 0) (7 + k)
def oaX (k : ℕ) : X := if k < 16 then oX k else .mul T.rX (oX (k - 16))
def obX (k : ℕ) : X := if k < 16 then (if k < 11 then oX (16 + k) else .num 0) else .mul T.rX (oX k)
def wcX (c : ℕ) : X :=
  if c < 30 then .mul (.pow T.phiX (11 + c % 5)) (.pow (ch 0) (c / 5))
  else if c < 36 then .mul (.pow T.phiX 16) (.pow (ch 0) (c - 30))
  else if c = 36 then .pow T.phiX 17 else v 12 c 0
def etX : X := .mul (two 1 0) (v 19 (T.n - 1) 0)
def ekX (k : ℕ) : X :=
  .add (.sub (.sub (.num 1) (T.tfX k)) (T.xsX k)) (.mul (.mul (nat 2) (T.tfX k)) (T.xsX k))
def eX (k : ℕ) : X :=
  .add (.sub (.sub (.num 1) (T.xsX k)) (T.bS k)) (.mul (nat 2) (.mul (T.xsX k) (T.bL k)))
def pkX (i : ℕ) : X := if i = 0 then .num 1 else v 16 i 0
def slX (i : ℕ) : X :=
  if i = 0 then v 21 0 0 else if i = 1 then .mul (nat 64) (v 21 0 0)
  else if i = 2 then .mul (nat 67083712) (v 21 0 0) else if i = 3 then .mul (nat 64) (v 21 1 0)
  else .mul (nat 67083712) (v 21 1 0)
def shX (i : ℕ) : X := if i = 0 then v 21 1 0 else .mul (nat 1024) (slX i)
def wsX (m : ℕ) : X :=
  if m < 5 then .sub (.add (.mul (T.etX) (T.vX (11 + m))) (T.vX m)) (slX m)
  else if m = 5 then .mul (T.etX) (T.vX 16)
  else if m = 6 then T.vX 10
  else if m < 13 then .neg (.mul (.mul (T.etX) (.pow (ch 0) (m - 7))) (.neg (two 261888 258048)))
  else if m = 13 then .neg (.mul (T.etX) (.pow (ch 0) 6))
  else .sub (.add (.mul (.mul (nat 1024) (T.etX)) (T.vX (11 + (m - 14)))) (T.vX (5 + (m - 14))))
    (shX (m - 14))
def ghX (h : ℕ) : X :=
  .neg (.mul (.mul (.add (.pow T.rX 256) (.num 1)) (prodX T.xsX T.n)) (.pow T.rX (64 * h)))

def check2X : X :=
  .sub (.mul T.fX (.add (.mul T.uX (v 17 5 0))
    (sumX (fun q => .mul (.pow T.muX (T.nq - q))
      (.mul (.mul (.mul (v 14 0 q) (v 14 1 q)) (v 14 2 q)) (v 14 3 q))) T.nq)))
  (roundsX (fun k c => .add (T.mX k 0) (.mul (T.yX k) (.add (.sub (.sub c (.mul (nat 2) (T.mX k 0)))
      (T.mX k 1)) (.mul (T.yX k) (T.mX k 1))))) (T.n + 6)
    (.add (sumX (fun i => .mul (.pow T.phiX i) (T.vX i)) 18)
      (.mul T.muX (sumX (fun h => .mul (.pow T.rX (64 * h)) (v 13 (T.nq - 1) h)) 4))))

def check3X : X := .sub (sumX (fun l => .mul (v 9 2 l) (v 15 l 0)) (2 ^ (T.n / 2))) T.uX

def check4X : X :=
  .sub (sumX (fun l => .mul (.mul (v 9 1 (l / 2 ^ 3)) (v 9 0 (l % 2 ^ 3))) (v 22 l 0)) 64) T.fX

def check1X : X :=
  .sub (.add (sumX (fun l => .mul (.pow T.rX l) (v 24 l 0)) 64)
    (.mul (T.etX) (.sub (.mul (.pow (ch 0) 6) (T.vX 17))
      (.mul (.mul (.add (T.bS T.n) (sumX (fun i => .mul (.mul (.sub (.num 1) (T.xsX (T.n - 1 - i)))
          (pkX i)) (T.bL (T.n - 1 - i))) T.n)) (v 18 7 0))
        (.add (.mul (nat 524091) (sumX (fun i => T.vX (11 + i)) 5))
          (sumX (fun k => .mul (.pow (ch 0) k) (.neg (two 261888 258048))) 6))))))
  (roundsX (fun k c => .add (T.dX k 0) (.mul (T.xsX k) (.add (.sub (.sub (.sub c
      (.mul (nat 2) (T.dX k 0))) (T.dX k 1)) (T.dX k 2))
      (.mul (T.xsX k) (.add (T.dX k 1) (.mul (T.xsX k) (T.dX k 2))))))) T.n (.num 0))

def defn (tag i j : ℕ) : X :=
  match tag with
  | 8 => .add (v 6 (2 * T.place (T.n + 1 + i)) 2)
      (.mul (nat (2 ^ 23)) (v 6 (2 * T.place (T.n + 1 + i) + 1) 2))
  | 9 => prodX (fun k => if j.testBit k then T.coX i k else .sub (.num 1) (T.coX i k)) (T.len i)
  | 10 => .mul (v 9 5 (i / 2 ^ (T.n / 2))) (v 9 4 (i % 2 ^ (T.n / 2)))
  | 11 => .mul (v 9 3 (i / 2 ^ (T.n / 2))) (v 9 2 (i % 2 ^ (T.n / 2)))
  | 12 => if i < 53 then sumX (fun u => .mul (.pow T.phiX u) (T.oaX (i - 37 + u))) 11
      else sumX (fun u => .mul (.pow T.phiX u) (T.obX (i - 53 + u))) 11
  | 13 => .add (sumX (fun c => .mul (T.wcX c) (T.lf i (leafCol T.n c j))) 69)
      (.mul T.muX (if i = 0 then .num 0 else v 13 (i - 1) j))
  | 14 => sumX (fun u => .mul (v 9 i u) (if u = 0 then .num 1 else T.lf j (T.first i + u - 1)))
      (2 ^ T.len i)
  | 15 => sumX (fun h => .mul (v 9 3 h) (v 5 (2 ^ (T.n / 2) * h + i) 0)) (2 ^ (T.n / 2))
  | 16 => .mul (pkX (i - 1)) (T.eX (T.n - 1 - (i - 1)))
  | 17 => .mul (if i = 0 then .num 1 else v 17 (i - 1) 0)
      (.add (.sub (.num 1) (T.yX (T.n + i))) (.mul (T.yX (T.n + i)) (.pow T.rX (2 ^ i))))
  | 18 => .mul (if i = 0 then .num 1 else v 18 (i - 1) 0) (.add (.num 1) (.pow T.rX (2 ^ i)))
  | 22 => sumX (fun u => .mul (.pow (v 4 0 0) u) (v 0 (i + 64 * (19 + u)) 0)) 9
  | 19 => .mul (if i = 0 then .num 1 else v 19 (i - 1) 0) (T.ekX (T.n - 1 - i))
  | 20 => .mul (v 10 i 0) (.pow T.rX (64 * j))
  | 21 => if i = 0 then sumX (fun k => .mul (oX k) (v 10 k 0)) 16
      else sumX (fun k => .mul (oX (16 + k)) (v 10 k 0)) 11
  | 24 => .add (sumX (fun m => .mul (T.wsX m) (v 0 (i + 64 * m) 0)) 19)
      (sumX (fun h => .mul (T.ghX h) (T.mqX (64 * h + i))) 4)
  | 25 => if i = 0 then T.check2X else if i = 1 then T.check3X else if i = 2 then T.check4X
      else T.check1X
  | _ => .pow (ch i) j

def repl (tag i j : ℕ) : X :=
  if tag = 11 ∨ tag = 20 ∨ tag = 25 ∨ tag = 26 then T.defn tag i j else v tag i j

def valid (tag i j : ℕ) : Bool :=
  match tag with
  | 8 => i < nItems T.n T.nq ∧ 9 ≤ itemLen T.n T.nq i ∧ j = 0
  | 9 => i < 6
  | 10 => j = 0
  | 12 => 37 ≤ i ∧ j = 0
  | 13 => i < T.nq ∧ j < 4
  | 14 => i < 4 ∧ j < T.nq
  | 15 => j = 0
  | 16 => 1 ≤ i ∧ i ≤ T.n ∧ j = 0
  | 17 => i < 6 ∧ j = 0
  | 18 => j = 0
  | 22 => j = 0
  | 19 => i < T.n ∧ j = 0
  | 21 => j = 0
  | 24 => i < 64 ∧ j = 0
  | 11 | 20 | 25 | 26 => true
  | _ => false

def lab (ρ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if T.we ≤ ρ ∧ ρ < T.we + 2 ^ (T.n + 2) then
    (if (ρ - T.we) % 4 = 0 then some (10, (ρ - T.we) / 4, 0, T.rankWE)
    else some (20, (ρ - T.we) / 4, (ρ - T.we) % 4, 100000))
  else if T.wk ≤ ρ ∧ ρ < T.wk + 2 ^ T.n then some (11, ρ - T.wk, 0, 100000)
  else if T.ck ≤ ρ ∧ ρ < T.ck + 4 then some (25, ρ - T.ck, 0, 100000) else T.label ρ

noncomputable def test (ρ : ℕ) : Bool := T.rowOk T.lab T.repl T.defn T.valid ρ

def Good (π : Fin 2) (ρ : ℕ) : Prop :=
  T.RowGood π T.lab T.repl T.defn T.valid ρ

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

noncomputable def sem (β : Module.Basis (Fin 64) (ZMod 2) K) (bm : Finset ℕ) (s : ℕ) (t : Items K)
    (b : Tab K) (π : Fin 2) (tag i j : ℕ) : F π :=
  let M := T.rm β bm s
  let V := valsA β T.n π t
  let B := valsB β T.n T.nq π t
  match tag with
  | 0 => M.value b π i
  | 1 => inF π (M.cellVec b π i)
  | 2 => ∑ u ∈ range 9, (M.limbAt b π (i + j * u) : F π) * AdjoinRoot.root _ ^ u
  | 3 => M.limbAt b π i
  | 4 => AdjoinRoot.root _
  | 5 => M.ehatValue b π i
  | 6 => ∑ u ∈ range 9, half M t π (i + j * u) * AdjoinRoot.root _ ^ u
  | 7 => half M t π i
  | 8 => chalF β π (t π i)
  | 9 => eqZ (T.len i) (fun k => if i < 4 then B.y (T.off i + k) else V.xs (T.off i + k)) j
  | 10 => V.e T.n i 0
  | 12 => V.wc i
  | 13 => acc V B T.n j (i + 1)
  | 14 => B.powers j (T.len i) (T.off i) (T.first i)
  | 15 => ∑ h ∈ range (2 ^ (T.n / 2)), eqZ (T.n / 2) (fun k => B.y (T.n / 2 + k)) h *
      M.ehatValue b π (2 ^ (T.n / 2) * h + i)
  | 16 => ∏ u ∈ range i, eS V.xs s (T.n - 1 - u)
  | 17 => ∏ k ∈ range (i + 1), (1 - B.y (T.n + k) + B.y (T.n + k) * V.r ^ 2 ^ k)
  | 18 => ∏ k ∈ range (i + 1), (1 + V.r ^ 2 ^ k)
  | 22 => ∑ u ∈ range 9, AdjoinRoot.root _ ^ u * M.value b π (i + 64 * (19 + u))
  | 19 => ∏ u ∈ range (i + 1), (1 - V.tf (T.n - 1 - u) - V.xs (T.n - 1 - u) +
      2 * V.tf (T.n - 1 - u) * V.xs (T.n - 1 - u))
  | 21 => if i = 0 then V.sw1 T.n else V.sw2 T.n
  | 24 => ∑ m ∈ range 19, V.ws T.n (onF π) (inv32 π) m * M.value b π (i + 64 * m) +
      ∑ h ∈ range 4, -((V.r ^ 256 + 1) * (∏ k ∈ range T.n, V.xs k) * V.r ^ (64 * h)) *
        V.mq (64 * h + i)
  | _ => 0

end Tabs

end Aggregate.Iop.Inner.Tables
