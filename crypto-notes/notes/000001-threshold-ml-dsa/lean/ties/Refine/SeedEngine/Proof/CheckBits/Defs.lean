import Refine.SeedEngine.Proof.CheckBits.Base
import Refine.SeedEngine.Proof.Check.Fits
import Rust.SeedEngineCheck.Funs
/-! # How the tables and groups of check/bits.rs read -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

theorem and_words (a b : k.K) : check.bits.and a b ⦃ r => ∀ w < 4, r.val[w]! = a.val[w]! &&& b.val[w]! ⦄ := by
  unfold check.bits.and
  step*
  obtain ⟨_, _, _, _, ha⟩ := four a
  obtain ⟨_, _, _, _, hb⟩ := four b
  intro w hw
  simp only [ha, hb] at *
  interval_cases w <;> simp [*, UScalar.eq_equiv]
theorem and_kb (a b : k.K) : check.bits.and a b ⦃ r => ∀ w i, kb r w i = (kb a w i && kb b w i) ⦄ := by
  refine spec_mono (and_words a b) fun r h w i => ?_
  by_cases hw : w < 4
  · rw [kb, h w hw, UScalar.val_and, Nat.testBit_and]; rfl
  · rw [kb_out _ (by omega), kb_out _ (by omega), kb_out _ (by omega)]; rfl
theorem and_B (a b : k.K) : check.bits.and a b ⦃ r => ∀ i, B r i = B a i * B b i ⦄ :=
  spec_mono (and_kb a b) fun r h i => by rw [B_eq, B_eq, B_eq, h, toNat_and]

/-! ## Sums of lanes -/
/-- picks holds the four matrices of list, transposed. -/
def Turned (picks list : Array k.K 64#usize) : Prop := ∀ w < 4, ∀ i < 64, ∀ j < 64, kb picks.val[i]! w j = kb list.val[j]! w i
/-- The sum of lane l, where entry r of rows[w] holds bit 64 w + r of all sums. -/
def rowSum (rows : Array (Array k.K 64#usize) 4#usize) (l : ℕ) : K :=
  ∑ b ∈ range 256, B (rows.val[b / 64]!).val[b % 64]! l * gen ^ b
/-- The sum of lane l = 64 q + r, where word q of t[w][r] is its word w. -/
def turnSum (t : Array (Array k.K 64#usize) 4#usize) (l : ℕ) : K :=
  ∑ w ∈ range 4, (gen ^ 64) ^ w * digits gen (((t.val[w]!).val[l % 64]!).val[l / 64]!).val
/-- The first entry of each table is zero. -/
def Tabled (t : Array (Array k.K 64#usize) 11#usize) : Prop := ∀ j < 11, (t.val[j]!).val[0]! = k.K.ZERO
/-- f holds the factors scale a[i] z^c of the planes. -/
structure Factored (m : ℕ) (f : check.bits.Factors) (a : List K) (scale : K) : Prop where
  list : ∀ j < 8 * m, elK f.list.val[j]! = a.getD (j / m) 0 * zeta m ^ (j % m) * scale
  zero : ∀ j, 8 * m ≤ j → j < 64 → f.list.val[j]! = k.K.ZERO
  picks : Turned f.picks f.list

/-! ## Groups -/
/-- The wire w holds bits, has this group, and is there. -/
def Has (P : Plan) (x : Mem) (w group : ℕ) : Prop :=
  w < P.nodes.val.length ∧ (node P w).ring = .Bit ∧ 256 * group < (node P w).count.val ∧ (x.points w).There
structure Fine (P : Plan) (x : Mem) (g : check.Groups k.K) : Prop where
  size : g.size.val = (g.entries.val.length + 7) / 8 ∧ 0 < g.entries.val.length ∧ g.entries.val.length < 2 ^ 32
  entries : ∀ e ∈ g.entries.val, Has P x e.left.val e.group.val ∧ Has P x e.right.val e.group.val ∧ e.weight.val < g.weights.val.length
/-- The entry at place i of block m. -/
def entryAt (g : check.Groups k.K) (m i : ℕ) : Option check.Entry := if i < g.size.val then g.entries.val[m * g.size.val + i]? else none
/-- Its weight, and lane l of its left and right factor, or zero. -/
def wAt (g : check.Groups k.K) (m i : ℕ) : K := (entryAt g m i).elim 0 fun e => elK g.weights.val[e.weight.val]!
def lAt (g : check.Groups k.K) (x : Mem) (m i l : ℕ) : K :=
  (entryAt g m i).elim 0 fun e => (x.points e.left.val).ks.getD (256 * e.group.val + l) 0
def rAt (g : check.Groups k.K) (x : Mem) (m i l : ℕ) : K :=
  (entryAt g m i).elim 0 fun e => (x.points e.right.val).ks.getD (256 * e.group.val + l) 0
/-- Lane l at place i after the first level with the weights a, in X without its power of x, and in Y. -/
def onceL (g : check.Groups k.K) (x : Mem) (a : List K) (i l : ℕ) : K := ∑ m ∈ range 8, a.getD m 0 * (wAt g m i * lAt g x m i l)
def onceR (g : check.Groups k.K) (x : Mem) (a : List K) (i l : ℕ) : K := ∑ m ∈ range 8, a.getD m 0 * rAt g x m i l
theorem onceL_out (g : check.Groups k.K) (x : Mem) (a : List K) {i : ℕ} (h : g.size.val ≤ i) (l : ℕ) : onceL g x a i l = 0 := by
  simp [onceL, wAt, entryAt, h.not_gt]
theorem onceR_out (g : check.Groups k.K) (x : Mem) (a : List K) {i : ℕ} (h : g.size.val ≤ i) (l : ℕ) : onceR g x a i l = 0 := by
  simp [onceR, rAt, entryAt, h.not_gt]

end Refine.SeedEngine.Batch.Proof.Bits
