import NistP.GoSmall.Asm.Offset
import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Asm.Avx2Code
import NistP.GoSmall.Asm.Meet
/-! # The premises of the statements can be met -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Witness

set_option Elab.async false
set_option maxRecDepth 100000

/-- The program can be loaded, and addresses be found, so that for all inputs a state meets the premises of the contract. -/
def Met (p : Program) (c : Contract) : Prop := ∃ env β, Loaded env p ∧ Layout env p c β ∧ ∀ x, ∃ s, c.Pre env p β x s

theorem Met.of {p c c1} (h : realizable p c1 = true) (e : c1 = { c with entry := 0 } := by rfl) : Met p c := realizable_met (c := c) (by subst e; exact h)

/-- STATUS: the premises of the contracts of the units without a space can be met. -/
theorem leaf_met (e : Nat) : Met ifma (drainCall ifma.data.length e) ∧ (∀ level ∈ [0, 1, 2], Met ifma (zeroCall ifma.data.length e level)) ∧
    (∀ groups ∈ [1, 2, 4, 8, 16, 32, 64], ∀ limbs ∈ [6, 9], Met neon (threeCall neon.data.length e groups limbs)) ∧ Met neon (zeroCallArm e) := by
  have b : [0, 1, 2].all (fun l => realizable ifma (zeroCall ifma.data.length 0 l)) = true := by kernel_decide
  have c : [1, 2, 4, 8, 16, 32, 64].all (fun g => [6, 9].all fun l => realizable neon (threeCall neon.data.length 0 g l)) = true := by kernel_decide
  simp only [List.all_eq_true] at b c
  exact ⟨.of (c1 := drainCall ifma.data.length 0) (by kernel_decide), fun l h => .of (b l h), fun g hg l h => .of (c g hg l h), .of (c1 := zeroCallArm 0) (by kernel_decide)⟩

theorem world_real (A : Abi) (below : A.below ≤ 1024) (size : ℕ) (h : size ≤ 2 ^ 16) : ∀ p ∈ [ifma, avx2, neon], realizable p (A.world p.data.length size 16 (2 ^ 16) 1024) = true := fun p hp => by
  have : [ifma, avx2, neon].all (fun p => realizableParts p [] [] [] && p.data.length < 2 ^ 20) = true := by kernel_decide
  have := List.all_eq_true.1 this p hp
  obtain ⟨a64, _, _, _, _⟩ := A
  simp only [realizableParts, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at this below
  have r (b) : Isa.Witness.residue p.data.length [(p.data.length, 16, 0), (p.data.length + 1, 8, 0), (p.data.length + 2, 8, 0)] b = 0 := by
    simp only [Isa.Witness.residue, List.foldl]; split_ifs <;> rfl
  simp only [realizable, realizableParts, Abi.world, r, List.all_cons, List.all_nil, List.map, Bool.and_eq_true, decide_eq_true_eq, this, and_true, true_and]
  refine ⟨⟨by omega, by simp; omega⟩, ?_⟩
  cases a64 <;> simp only [Abi.sp, if_true, Bool.false_eq_true, if_false] <;> decide +kernel

/-- STATUS: the premises of Performs and Looks can be met, with all contents of the space, the table and the digits. -/
theorem units_met (A : Abi) (below : A.below ≤ 1024) (size : ℕ) (h : size ≤ 2 ^ 16) : ∀ p ∈ [ifma, avx2, neon], A.Met p size 16 (2 ^ 16) 1024 := fun p hp => Abi.met (world_real A below size h p hp)

/-- STATUS: the premises of Serves can be met. -/
theorem served_met (size : ℕ) (h : size ≤ 2 ^ 16) : ∃ env w, Loaded env neon ∧ ∀ entry (args : List W) (m : ℕ → W), args.length ≤ 16 →
    ∃ s, Given env neon entry size w args s ∧ ∀ i < size, word s.mem w i = m i := given_met (world_real framedArm (by decide) size h neon (by simp))

end NistP.GoSmall.Asm
