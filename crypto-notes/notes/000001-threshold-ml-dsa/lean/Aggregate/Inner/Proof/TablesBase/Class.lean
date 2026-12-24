import Aggregate.Inner.Proof.TablesBase.Solve
import Aggregate.Inner.Proof.TablesBase.Wide

open Finset

namespace Aggregate.Iop.Inner.Tables

namespace Packed
variable (P : Packed)

def depth (ρ : ℕ) : ℕ :=
  if P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2) then (if (ρ - P.we) % 4 = 0 then P.rankWE else 100000)
  else if P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n then 100000
  else if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then fld (record P.rowTr 77 (ρ - P.r0)) 65 12 else 0

def deps (ρ : ℕ) : Bool := P.tabs.depsOk P.depth ρ

structure Tested : Prop where
  numbers : P.Numbers
  places : P.tabs.Places
  ranges : P.Ranges
  sizes : (P.r0 ≤ P.ck ∧ P.ck + 4 ≤ P.r0 + P.nr) ∧ 6 ≤ P.n ∧ P.n ≤ P.hc ∧ P.hc ≤ P.n + 4 ∧
    P.n + 2 ≤ P.hc ∧ P.n + 25 ≤ P.KB ∧ 35 ≤ P.KB
  place : allFrom P.placeOk 9 0 = true
  factor : allFrom P.factorOk (P.n / 2) 0 = true
  rows : UpTo P.rowCells P.r0 (P.r0 + P.nr)
  cells : UpTo P.cellOk P.c0 (P.c0 + P.nc)
  rest : UpTo P.rest P.r0 (P.r0 + P.nr)
  deps : UpTo P.deps 0 (2 ^ P.lr)

variable {P} {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem Tested.ok_means (h : P.Tested) (β : Module.Basis (Fin 64) (ZMod 2) K) (h1 : β 0 = 1) {s : ℕ}
    (l : Decode.InnerStmt) (hs : s < 2 ^ (P.n + 1)) (hb : l.bm ⊆ range (2 ^ P.n)) :
    (P.tabs.rm β l.bm s).Ok ∧ (s ≤ 2 ^ P.n → (P.tabs.rm β l.bm s).Means l P.nq) :=
  Packed.ok_means h.numbers h.places h.ranges h.rows h.cells h.place h.factor h.rest h.sizes.1 β h1
    l hs hb

theorem Tested.solves (h : P.Tested) (β : Module.Basis (Fin 64) (ZMod 2) K) (h1 : β 0 = 1) {s : ℕ}
    (l : Decode.InnerStmt) (hC : Count l P.n s) (hb : l.bm ⊆ range (2 ^ P.n)) {g : Group}
    (hg : g.logMsg = P.hc + 1) : (P.tabs.rm β l.bm s).Solves l P.nq g := by
  refine Tabs.solves (dp := P.depth) (h.ok_means β h1 l
    (hC.2.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))) hb).1 h1 h.places hC
    (fun π ρ _ => good_all h.places h.ranges h.factor h.rest h.sizes.1 π ρ)
    (fun ρ hρ => h.deps ρ (Nat.zero_le _) hρ) (fun j hj => ?_) (fun ρ => ?_) h.sizes.2 hg
  · change j < 2 ^ P.n at hj
    change P.depth (P.we + 4 * j) = P.rankWE
    rw [depth, if_pos (by rw [pow_add]; omega), Nat.add_sub_cancel_left,
      if_pos (Nat.mul_mod_right _ _)]
  · have := h.ranges.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : fld (record P.rowTr 77 (ρ - P.r0)) 65 12 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
    unfold depth
    split_ifs <;> omega

end Packed

theorem UpTo.less {f : ℕ → Bool} {a m b : ℕ} (h : UpTo f a m) (hb : b ≤ m) : UpTo f a b :=
  fun x h1 h2 => h x h1 (h2.trans_le hb)

end Aggregate.Iop.Inner.Tables
