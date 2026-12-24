import Aggregate.Outer.Proof.Constraints.Lem
import Aggregate.Outer.Proof.Constraints.Wit
import Aggregate.Outer.Proof.Keccak.Wit
import Aggregate.Outer.Statement.Verifier
/-! # Witnesses for the outer constraint system at the pinned systems

This module builds, for a layout, a stack of four matrices that read no word but the statement's word 0, and a table
of words `table`. The table holds true calls of the permutation in the call banks, true ANDs in the AND banks, the
word 1 at the logical address top - 2^sl, and zeros elsewhere. Under the conditions `Room`, `table` is a witness of
the constraint system of section 5 of specs/aggregate-proof-system.md for the statement whose only word is 1. The
module also defines `treeOf`, the honest words of level 0 of the opening for any table. -/
open Aggregate.Iop.Keccak

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace CoreWit
open Aggregate.Iop.Front Aggregate.Iop.Fields

theorem le_phys (ly : Layout) {t y : ℕ} (hy : 64 * 2 ^ ly.lu * t ≤ y) :
    64 * 2 ^ ly.lu * t ≤ ly.phys y := by
  have h2 : t ≤ y / 64 / 2 ^ ly.lu := by
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact hy
  have : 2 ^ ly.lu * (64 * t) ≤ 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu)) :=
    Nat.mul_le_mul_left _ (by omega)
  calc 64 * 2 ^ ly.lu * t = 2 ^ ly.lu * (64 * t) := by ring
    _ ≤ _ := this.trans (Nat.le_add_left _ _)

theorem phys_lt_mul (ly : Layout) {t y : ℕ} (hy : y < 64 * 2 ^ ly.lu * t) :
    ly.phys y < 64 * 2 ^ ly.lu * t := by
  have h2 : y / 64 / 2 ^ ly.lu < t := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    exact hy
  have h3 : y / 64 % 2 ^ ly.lu < 2 ^ ly.lu := Nat.mod_lt _ (by positivity)
  have : 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu) + 1) ≤ 2 ^ ly.lu * (64 * t) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold Layout.phys
  calc _ < 2 ^ ly.lu * (y % 64 + 64 * (y / 64 / 2 ^ ly.lu) + 1) := by rw [mul_add_one]; omega
    _ ≤ 64 * 2 ^ ly.lu * t := this.trans (le_of_eq (by ring))

theorem item5_congr {ly : Layout} {W W' : ℕ → K}
    (h : ∀ y < 64 * 2 ^ ly.lu * (ly.nb + ly.na), W' y = W y) (h5 : Item5 β ly W) :
    Item5 β ly W' := by
  have hw : ∀ u < 2 ^ ly.lu, ∀ b < ly.nb + ly.na, ∀ c < 64,
      Keccak.word β ly W' (u + 2 ^ ly.lu * b) c = Keccak.word β ly W (u + 2 ^ ly.lu * b) c := by
    intro u hu b hb c hc
    funext z
    unfold Keccak.word
    rw [h _ (phys_lt_mul ly ?_)]
    have : 2 ^ ly.lu * (b + 1) ≤ 2 ^ ly.lu * (ly.nb + ly.na) := Nat.mul_le_mul_left _ hb
    rw [mul_add_one] at this
    rw [mul_assoc]; omega
  intro u hu
  refine ⟨fun b hb => ?_, fun b hb hb' y hy z => ?_⟩
  · have hw := hw u hu b (by omega)
    have e1 : sIn β ly W' b (u + 2 ^ ly.lu * b) = sIn β ly W b (u + 2 ^ ly.lu * b) := by
      funext x y z
      have := Wit.lane_lt x y
      unfold sIn
      rw [hw _ (show lane x y < 64 by omega), hw _ (show lane x y - 1 < 64 by omega),
        hw 22 (by norm_num)]
    have e2 : middle β ly W' (u + 2 ^ ly.lu * b) = middle β ly W (u + 2 ^ ly.lu * b) := by
      funext x y z
      have := Wit.lane_lt x y
      unfold middle
      rw [hw _ (by omega)]
    obtain ⟨h1, h2⟩ := (h5 u hu).1 b hb
    refine ⟨by rw [e1, e2, h1], fun x y => ?_⟩
    have := Wit.lane_lt x y
    exact ⟨fun hl => by rw [e2, hw _ (by omega)]; exact (h2 x y).1 hl,
      fun hn hl => by rw [e2, hw _ (by omega)]; exact (h2 x y).2 hn hl⟩
  · rw [hw u hu b hb' _ (by omega), hw u hu b hb' _ (by omega), hw u hu b hb' _ (by omega)]
    exact (h5 u hu).2 b hb hb' y hy z

/-- The logical address `top - 2^sl` of the layout `ly`. Item 4 of the constraint system places the statement's word 0
there. -/
def first (ly : Layout) : ℕ := ly.top - 2 ^ ly.sl

/-- This table of words is indexed by physical address, and under `Room` it is a witness for the matrices `stack` and the
statement whose only word is 1 (`table_witness`). Below 64 * 2^lu * (nb + na) it holds the words `Keccak.Wit.tableOf β
ly Keccak.Wit.honest`, which are true calls of the permutation in the call banks and true ANDs in the AND banks. From
there on it holds 1 at the physical address of `first ly` and 0 elsewhere. -/
noncomputable def table (ly : Layout) (y : ℕ) : K :=
  if y < 64 * 2 ^ ly.lu * (ly.nb + ly.na) then Wit.tableOf β ly Wit.honest y
  else if y = ly.phys (first ly) then 1 else 0

/-- This stack gives the same four matrices for every table number, since it ignores that unnamed argument. The entry of
matrix `j` at row `x` and logical column `y` is `good j x` when `y` is `first ly`, and 0 otherwise. So no matrix reads
any word other than the statement's word 0. -/
noncomputable def stack (ly : Layout) (_ : ℕ) (j : Fin 4) (x y : ℕ) : E4 :=
  if y = first ly then good j x else 0

/-- This is the honest word at row `x` and column `t` of level 0 of the opening, for any table of words `W` and the level
parameters `l`. Column `t` is the 2^(mu - l.k) words of `W` from address t * 2^(mu - l.k) on. The word is `enc` of
that column evaluated at `cm x`. -/
noncomputable def treeOf (mu : ℕ) (l : Lv) (W : ℕ → K) (x t : ℕ) : K :=
  enc (mu - l.k) (fun j => W (t * 2 ^ (mu - l.k) + j)) (cm x)

def Room (p : Pin) (kd : Kind) : Prop :=
  64 * 2 ^ p.ly.lu * (p.ly.nb + p.ly.na) ≤ first p.ly ∧ first p.ly < p.ly.top ∧
    p.ly.top = 64 * 2 ^ p.ly.lu * (p.ly.top / (64 * 2 ^ p.ly.lu)) ∧ p.ly.top ≤ 2 ^ p.ly.mu ∧
    (1 : ℚ) / 2 ^ 28 < pass (powG (13 + p.ly.fv)) ∧ (1 : ℚ) / 2 ^ 28 < pass (powG (p.ly.m + 7)) ∧
    (1 : ℚ) / 2 ^ 28 < pass kd.gm ∧ ∀ l ∈ kd.levels, (1 : ℚ) / 2 ^ 28 < pass l.gq ∧
      2 ^ (p.ly.mu - l.k) - 1 + l.k < l.A - 1 ∨ some l.k ≠ (kd.levels.map Lv.k).head? ∧
        (1 : ℚ) / 2 ^ 28 < pass l.gq

instance (p : Pin) (kd : Kind) : Decidable (Room p kd) := by
  unfold Room
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (List.decidableBAll _ _)))))))

theorem table_region {p : Pin} {kd : Kind} (h : Room p kd) {y : ℕ} (hy : first p.ly ≤ y) :
    table p.ly (p.ly.phys y) = if y = first p.ly then 1 else 0 := by
  unfold table
  rw [if_neg (not_lt.2 (le_phys _ (h.1.trans hy)))]
  simp [(phys_injective p.ly).eq_iff]

theorem table_zero {p : Pin} {kd : Kind} (h : Room p kd) {y : ℕ} (hy : p.ly.top ≤ y) :
    table p.ly y = 0 := by
  have h1 : p.ly.phys (first p.ly) < p.ly.top := by
    rw [h.2.2.1]; exact phys_lt_mul _ (h.2.2.1 ▸ h.2.1)
  unfold table
  rw [if_neg (by have := h.1; have := h.2.1; omega), if_neg (by omega)]

theorem MW_table {p : Pin} {kd : Kind} (h : Room p kd) (gm : ℕ) (j : Fin 4) (x : ℕ) :
    (p.sys gm (stack p.ly) [1]).MW (table p.ly) j x = good j x := by
  show ∑ y ∈ range (2 ^ p.ly.mu), stack p.ly 0 j x y *
    algebraMap K E4 (table p.ly (p.ly.phys y)) = good j x
  rw [Finset.sum_eq_single (first p.ly)]
  · simp [stack, table_region h le_rfl]
  · intro y _ hy; simp [stack, hy]
  · intro hn; exact absurd (Finset.mem_range.2 (h.2.1.trans_le h.2.2.2.1)) hn

theorem table_witness {p : Pin} {kd : Kind} (h : Room p kd) (gm : ℕ) :
    (p.sys gm (stack p.ly) [1]).Witness (table p.ly) := by
  refine ⟨fun y hy => ?_, ⟨⟨fun x _ _ => ?_, fun xh _ => Finset.sum_congr rfl fun x _ => ?_⟩,
    fun x _ => ?_, fun i _ => ?_⟩,
    item5_congr (fun y hy => if_pos hy) (Wit.honest_item5 β p.ly)⟩
  · have hy : p.ly.top ≤ y := hy
    have := h.2.1
    exact (table_region h (by omega)).trans (if_neg (by omega))
  · simp [MW_table h, good]
  · simp [MW_table h, good]
  · simp [MW_table h, good]
  · refine (table_region h (y := first p.ly + i) (by omega)).trans ?_
    show _ = ([1] : List K).getD i 0
    cases i <;> simp

theorem fold_room : (1 : ℚ) / 2 ^ 28 < pass (powG 4) * (1 - (1 + Nat.choose 5 2) / (2 ^ 128 : ℕ)) := by
  decide +kernel

end CoreWit
end Aggregate.Iop
