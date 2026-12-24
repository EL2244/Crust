import ExactSeeds.Prep.Proof.KeyGates
import ExactSeeds.Prep.Proof.GatesChain
/-! # Gates for the folds of key generation -/
noncomputable section
namespace ExactSeeds.Prep.Key.Gated
open Classical Finset KeyBatch Lines Gates
open Common hiding shown
open ExactSeeds.Proof (bit_num num_bit num_lt bit_div bit_mod bit_of_lt)
open Sizes (carries)
open scoped BigOperators

variable {D : Design} {S : Finset (Gates.Gate (world D))}
/-- The entered bits of a group of lines. -/
def group (v : In D.n D.ι → Bit) (F : Family) (g : ℕ) (d : D.ι) (i : ℕ) : Bit :=
  if h : g < D.n ∧ i < 23 then v ((F, ⟨_, h.1⟩, d), ⟨i, h.2⟩) else 0
theorem bit_line (v : In D.n D.ι → Bit) (F : Family) (l : ℕ) :
    bit (D.line v F l) = (D.chain l).bits (width F) (group v F (l / D.M)) ∧ D.line v F l ≤ (D.chain l).most (width F) := by
  obtain ⟨T, e, le, -⟩ := ExactSeeds.Proof.rows (width F) D.ι (D.chain l) (group v F (l / D.M))
  have : D.line v F l = T := by
    change num _ ((D.chain l).bits _ (group v F (l / D.M))) = T
    rw [e, num_bit, Nat.mod_eq_of_lt (le.trans_lt (Nat.lt_size_self _))]
  rw [this, e]
  exact ⟨rfl, le⟩
/-- The digits of all lines in use, one in each round. -/
theorem lines : Builds S (∑ F, ((D.count F + D.M - 1) / D.M) • (carries D.chain (width F), carries D.chain (width F))) fun T =>
    ∀ F, ∀ l < D.count F, Skew T (D.times.enter F) fun ω => bit (D.line ω.v F l) := by
  refine (Builds.univ fun F => Builds.each _ fun g _ => chains (W := world D) (τ := D.times.enter F) D.chain (width F)
    (v := fun ω => group ω.v F g) fun d i _ => ?_).imp fun T _ h F l hl i => (h F _ ?_ l i).congr fun ω => congrFun (bit_line ..).1 i
  · by_cases a : g < D.n ∧ i < 23
    · exact (Known.input (W := world D) ((F, ⟨g, a.1⟩, d), ⟨i, a.2⟩) (Nat.le_add_right ..)).congr fun ω => dif_pos a
    · exact .of_zero fun ω => dif_neg a
  · have pos := NeZero.pos D.M
    have := Nat.mul_div_le l D.M
    rw [Nat.lt_div_iff_mul_lt pos, mul_comm]
    omega

variable (hT : D.times = schedule) (most : ∀ i, ((D.chain i).most 10 + 15) / 2 ^ 10 ≤ 19)
include most in
/-- The fold modulo `p` of line `i`, with four digits of a fold modulo `q` as a further summand. -/
theorem ten (i : Fin (D.g * 5)) (hs : Skew S 47 fun ω => bit (D.line ω.v .small i))
    (hw : ∀ e < 20, Known S 47 fun ω => foldQ (bit (D.line ω.v .wide i.divNat)) e) :
    Builds S (29, 29) (Flat · 66 fun ω => bit (ω.x.ten i)) := by
  have le (ω : Case D) : (D.line ω.v .small i + ω.x.four i + (0 : Bit).val) / 2 ^ 10 ≤ 19 :=
    (Nat.div_le_div_right (Nat.add_le_add (bit_line ..).2 (Nat.le_of_lt_succ (num_lt 4 _)))).trans (most _)
  have four : Skew S 47 fun ω => bit (ω.x.four i) := fun e =>
    (Known.cond (p := e < 4) (fun he => (hw (4 * i.modNat + e) (by have := i.modNat.2; omega)).mono (Nat.le_add_right ..))
      fun _ => .zero).congr fun ω => congrFun (bit_num 4 _) e
  refine ((adder (W := world D) 14 hs four .zero fun ω => by have := le ω; omega).bind fun T _ k => foldSmall k le).imp
    fun T _ k e => ?_
  exact (Known.cond (p := e < 10) (fun he => (k e).mono (by omega)) fun _ => .zero).congr fun ω => congrFun (bit_mod _ 10) e
include hT most in
theorem built : D.Built D.times D.size := by
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) (i) : ω.x.early.top i = if ω.x.ten i / 64 = 0 then none else some (ω.x.ten i / 2 ^ 0) := rfl
  refine extract ?_ ?_ (((lines.bind fun S _ h => (Builds.each D.g fun j hj => foldLarge (h .wide j hj)).bind fun S' s k =>
    Builds.univ fun i => ten most i (((h .small i i.2).up s).mono ?_) fun e he => ((k _ i.divNat.2).1 e he).mono ?_).imp
      fun T _ k y => ?_).mono (le_of_eq ?_))
  · rw [hT]
    exact ⟨fun F => by cases F <;> simp [schedule], by simp [schedule]⟩
  · simp [hT, schedule]
  · simp [hT, schedule]
  · simp [hT, schedule]
  · obtain ⟨i, e | e⟩ := y
    · change Known T (D.times.high - 1) fun ω => bit ((ω.x.early.top i).getD 0) (6 + e)
      rw [hT]
      refine (k i (6 + e)).congr fun ω => ?_
      rw [form]
      split_ifs with c
      · exact (zero _).trans ((zero _).symm.trans (c ▸ bit_div _ 6 e))
      · rw [Option.getD_some, pow_zero, Nat.div_one]
    · change Known T (D.times.high + 1 - 1) fun ω => bit ((ω.x.early.top i).getD 0) e
      refine (Known.ite (public_kept i) ((k i e).mono (by rw [hT]; exact Nat.le_succ _)) .zero).congr fun ω => ?_
      rw [form]
      by_cases c : ω.x.ten i / 64 = 0
      · rw [if_pos c, if_neg (not_not.2 rfl)]
        exact zero _
      · rw [if_neg c, if_pos (Option.some_ne_none _), Option.getD_some, pow_zero, Nat.div_one]
  · ext <;> simp [Design.size, Prod.fst_sum, Prod.snd_sum] <;> ring
theorem sized : Design.Sized := fun D most => built (D := { D with times := schedule }) rfl most
end ExactSeeds.Prep.Key.Gated
