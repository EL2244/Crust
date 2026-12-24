import Aggregate.Unregistered.Proof.Inner.PinSolve
import Aggregate.Unregistered.Proof.Inner.PinWide

open Finset

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

namespace Packed
variable (P : Packed)

def depth (ρ : ℕ) : ℕ :=
  if P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2) then (if (ρ - P.we) % 4 = 0 then P.rankWE else 100000)
  else if (P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n) ∨ (P.wa ≤ ρ ∧ ρ < P.wa + 2 ^ (P.n + 3)) then 100000
  else if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then fld (record P.rowTr 77 (ρ - P.r0)) 65 12 else 0

def deps (ρ : ℕ) : Bool := P.tabs.depsOk P.depth ρ

structure Tested : Prop where
  numbers : P.Numbers
  places : P.tabs.Places
  ranges : P.Ranges
  sizes : (P.r0 ≤ P.ck ∧ P.ck + 4 ≤ P.r0 + P.nr) ∧
    (216 + 2 ^ (P.hc - P.n) - 1) / 2 ^ (P.hc - P.n) ≤ 2 ^ 6 ∧ P.n + 26 ≤ P.KB ∧ 35 ≤ P.KB
  place : allFrom P.placeOk 9 0 = true
  factor : allFrom P.factorOk (P.n / 2) 0 = true
  power : allFrom P.powerOk 3 0 = true
  rows : UpTo P.rowCells P.r0 (P.r0 + P.nr)
  cells : UpTo P.cellOk P.c0 (P.c0 + P.nc)
  rest : UpTo P.rest P.r0 (P.r0 + P.nr)
  deps : UpTo P.deps 0 (2 ^ P.lr)

variable {P} {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem Tested.factors (h : P.Tested) : (∀ x < 2 ^ (P.n / 2), P.factorOk x = true) ∧ ∀ k < 6, P.powerOk k = true :=
  ⟨fun x hx => allFrom_spec h.factor x (Nat.zero_le _) (by omega),
    fun k hk => allFrom_spec h.power k (Nat.zero_le _) (by omega)⟩

theorem Tested.good (h : P.Tested) (π : Fin 2) (ρ : ℕ) : P.tabs.Good π ρ :=
  good_all h.places h.ranges h.factors.1 h.factors.2 h.rest h.sizes.1 π ρ

theorem Tested.ok (h : P.Tested) (β : Module.Basis (Fin 64) (ZMod 2) K) {s : ℕ} (hs : s ≤ 2 ^ P.n) :
    (P.tabs.rm β s).Ok :=
  Packed.ok h.numbers (fun ρ _ => cells_all h.numbers h.rows ρ)
    (fun c _ => cell_all h.numbers h.places h.ranges h.factors.1 h.factors.2 h.cells c)
    (fun i hi => allFrom_spec h.place i (Nat.zero_le _) (by omega)) β
    (hs.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))

theorem Tested.means (h : P.Tested) (β : Module.Basis (Fin 64) (ZMod 2) K) (h1 : β 0 = 1) {s : ℕ}
    (hs : s ≤ 2 ^ P.n) : (P.tabs.rm β s).Means P.nq :=
  Tabs.means (h.ok β hs) h1 h.places hs fun π ρ _ => h.good π ρ

theorem Tested.solves (h : P.Tested) (β : Module.Basis (Fin 64) (ZMod 2) K) (h1 : β 0 = 1) {s : ℕ}
    (hs : s ≤ 2 ^ P.n) {g : Group} (hg : g.logMsg = P.hc + 1) : (P.tabs.rm β s).Solves P.nq g := by
  refine Tabs.solves (dp := P.depth) (h.ok β hs) h1 h.places hs (fun π ρ _ => h.good π ρ)
    (fun ρ hρ => h.deps ρ (Nat.zero_le _) hρ) (fun ρ => ?_) h.sizes.2 hg
  have := h.ranges.2.2.2.2.2.1
  have h2 : fld (record P.rowTr 77 (ρ - P.r0)) 65 12 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
  unfold depth
  split_ifs <;> omega

end Packed

end Aggregate.Iop.Inner.Any.Pin
