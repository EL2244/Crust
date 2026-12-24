import Aggregate.Inner.Proof.BoolHalf.CircWit
import Aggregate.Inner.Proof.Opening.CodeA
import Aggregate.Unregistered.Proof.Key.UseCut
import Aggregate.Unregistered.Proof.Key.UseSpare
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fields

open Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc AllHold Holds rowOf wordAt pubAt copies slotWord muAt)
open Aggregate.Circuit.Unregistered.KOk (SixRows ownRows blockL)
open Aggregate.Circuit.Unregistered.Use (Lean Blank Committed)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.UseWit

open Aggregate.Iop.Fields (K E4)

noncomputable def tab (n : ℕ) (T : ℕ → ℕ → W) : Tab K := fun c k =>
  if c ∈ cols₁ ∧ k < 2 ^ (n + 10) then Fields.word (T (k % 2 ^ n) (2 ^ 10 * c + k / 2 ^ n)).toNat else 0

theorem slots_tab {n : ℕ} {T : ℕ → ℕ → W} (h : ∀ j, Lean (T j)) (i : ℕ) (hi : i < 2 ^ n) :
    slots Fields.β n 10 (tab n T) i = T i := by
  funext j
  have e1 := Open.CodeA.index_mod hi (j % 2 ^ 10)
  have e2 := Open.CodeA.index_div hi (j % 2 ^ 10)
  have e3 := Open.CodeA.index_lt (m := 10) hi (Nat.mod_lt j (by norm_num))
  simp only [slots, slot, tab, e1, e2, Nat.div_add_mod]
  by_cases g : Committed j
  · rw [if_pos ⟨g, e3⟩]
    exact BoolProof.ofNat_wordNat _
  · rw [if_neg fun h' => g h'.1, FrontProof.wordNat_zero, h i j g]
    rfl

theorem words_tab {n : ℕ} {T : ℕ → ℕ → W} (h : ∀ j, Lean (T j)) (i : ℕ) (hi : i < 2 ^ n) :
    words Fields.β n 10 (tab n T) i = T i := by
  funext j
  unfold words
  split_ifs with hj
  · exact congrFun (slots_tab h i hi) j
  · exact (h i j (by rw [Use.committed_iff]; omega)).symm

noncomputable def wordOf (g : Group) (a : Tab K) : Tab K := fun x c => enc g.logMsg (a c) (cm x)

theorem numbers {c : Pins × Pin.Tabs} (hc : c ∈ pinnedClasses) : c.1.lr0 = 10 ∧ c.1.g₀.logMsg = c.1.n + 10 ∧
    c.1.g₀.logMsg + c.1.g₀.rate ≤ 32 ∧ 2 ^ c.1.g₀.logMsg ≤ c.1.g₀.agree ∧ 17 ≤ 2 ^ c.1.n := by
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem cols_sub : cols₁ ⊆ range 128 := fun c hc => by
  rw [Use.mem_cols] at hc
  exact mem_range.2 (by omega)

end Aggregate.Iop.Inner.Any.UseWit
