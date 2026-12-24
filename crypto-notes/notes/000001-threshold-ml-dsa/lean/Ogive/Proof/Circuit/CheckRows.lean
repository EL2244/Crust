import Ogive.Proof.Circuit.Check
import Ogive.Proof.Integers.KitTable
/-! # The test on the circuits of the rows 1 to 12 -/
namespace Ogive.Wires
open Ints.Kit
theorem good_one : good 3 6 2 ((Kit 3 6 2 thr3 alias3).run ⟨0, []⟩)
    0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad5ab5a6718b906311cc62e2f6ad26520c410842194a4520c418c6307b9ac5a92841cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4110421
    199 26 341 103 := by decide +kernel
theorem early_one : 103 + 1 = ((Number 3 6 2 thr3 alias3).run ⟨0, []⟩).2.size := by decide +kernel
theorem good_two : good 4 7 2 ((Kit 4 7 2 thr4 alias4).run ⟨0, []⟩)
    0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef77bded7b5ad5ad359ce0a5290a421063120e736717b569331483104210843294a4520c418c63183dcd62d49420e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e629062088420882110421
    289 27 495 112 := by decide +kernel
theorem early_two : 112 + 1 = ((Number 4 7 2 thr4 alias4).run ⟨0, []⟩).2.size := by decide +kernel
end Ogive.Wires
