import Aggregate.Inner.Proof.Tables.Core
import Aggregate.Inner.Proof.TablesBase.Defn

open Finset
open scoped Classical

namespace Aggregate.Iop.Mod.Tables

open Aggregate.Iop.Inner Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step Aggregate.Iop.Inner.Tables Aggregate.Iop.Inner.Tables.Tabs

section Ring
variable {R : Type} [CommRing R]

def acc (V : ValsA R) (B : ValsB R) (n h : ℕ) : ℕ → R
  | 0 => 0
  | q + 1 => ∑ c ∈ range 73, wc pinned V c * B.leaf q (leafCol pinned n c h) + B.mu * acc V B n h q

theorem acc_sum (V : ValsA R) (B : ValsB R) (n : ℕ) : ∀ q,
    B.mu * ∑ h ∈ range 4, V.r ^ (64 * h) * acc V B n h q =
      ∑ i ∈ range q, B.mu ^ (q - i) * yq pinned B V n i
  | 0 => by simp [acc]
  | q + 1 => by
    have e : ∑ i ∈ range q, B.mu ^ (q + 1 - i) * yq pinned B V n i =
        B.mu * ∑ i ∈ range q, B.mu ^ (q - i) * yq pinned B V n i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show q + 1 - i = q - i + 1 by have := mem_range.1 hi; omega]; ring
    have y : yq pinned B V n q = ∑ h ∈ range 4, V.r ^ (64 * h) *
        ∑ c ∈ range 73, wc pinned V c * B.leaf q (leafCol pinned n c h) := by
      rw [yq, show 37 + (pinned.k + pinned.w) * pinned.w = 73 from rfl, sum_comm]
      exact sum_congr rfl fun h _ => by rw [mul_sum]; exact sum_congr rfl fun c _ => mul_assoc _ _ _
    rw [sum_range_succ (n := q), e, ← acc_sum V B n q, y, Nat.add_sub_cancel_left, pow_one, ← mul_add]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by rw [acc]; ring

end Ring

namespace Tabs
variable (T : Tabs)

def first (g : ℕ) : ℕ :=
  if g = 0 then 144 else if g = 1 then 151 else if g = 2 then 158 else 158 + (2 ^ (T.n / 2) - 1)

def weightX (γ t : ℕ) : X :=
  if t < 16 then oX (16 * γ + t)
  else if γ + 6 * (t - 16) < 11 then oX (96 + (γ + 6 * (t - 16))) else .num 0

def defn (tag i j : ℕ) : X :=
  match tag with
  | 8 => .add (v 6 (2 * T.place (T.n + 1 + i)) 2)
      (.mul (nat (2 ^ 23)) (v 6 (2 * T.place (T.n + 1 + i) + 1) 2))
  | 9 => prodX (fun k => if j.testBit k then T.coX i k else .sub (.num 1) (T.coX i k)) (T.len i)
  | 10 => .mul (v 9 5 (i / 2 ^ (T.n / 2))) (v 9 4 (i % 2 ^ (T.n / 2)))
  | 11 => .mul (v 9 3 (i / 2 ^ (T.n / 2))) (v 9 2 (i % 2 ^ (T.n / 2)))
  | 12 => sumX (fun γ => if γ + 6 * ((i - 37) % 2) < 11 then
      .mul (.pow T.phiX (γ + 6 * ((i - 37) % 2))) (weightX γ ((i - 37) / 2)) else .num 0) 6
  | 13 => .add (sumX (fun c => .mul (T.wcX c) (T.lf i (leafCol pinned T.n c j))) 73)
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
  | 21 => if i = 0 then sumX (fun k => .mul (oX (2 * k)) (v 10 k 0)) 54
      else sumX (fun k => .mul (oX (2 * k + 1)) (v 10 k 0)) 53
  | 24 => .add (sumX (fun m => .mul (T.wsX m) (v 0 (i + 64 * m) 0)) 19)
      (sumX (fun h => .mul (T.ghX h) (T.mqX (64 * h + i))) 4)
  | 25 => if i = 0 then T.check2X else if i = 1 then T.check3X else if i = 2 then T.check4X
      else T.check1X
  | _ => .pow (ch i) j

def repl (tag i j : ℕ) : X :=
  if tag = 11 ∨ tag = 20 ∨ tag = 25 ∨ tag = 26 then T.defn tag i j else v tag i j

def valid (tag i j : ℕ) : Bool :=
  match tag with
  | 8 => i < nItems T.n T.nq ∧ 9 ≤ itemLen pinned T.n T.nq i ∧ j = 0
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
  | 12 => wc pinned V i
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
  | 21 => if i = 0 then sw1 pinned V T.n else sw2 pinned V T.n
  | 24 => ∑ m ∈ range 19, ws pinned V T.n (onF π) (inv32 π) m * M.value b π (i + 64 * m) +
      ∑ h ∈ range 4, -((V.r ^ 256 + 1) * (∏ k ∈ range T.n, V.xs k) * V.r ^ (64 * h)) *
        V.mq (64 * h + i)
  | _ => 0

end Tabs

end Aggregate.Iop.Mod.Tables
