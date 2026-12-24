import Ogive.Proof.Circuit.Check
import Ogive.Proof.Integers.KitTable
/-! # The test on the two further circuits -/
namespace Ogive.Wires
open Ints.Kit
theorem good_three : good 3 7 2 ((Kit 3 7 2 thr3 alias3).run ⟨0, []⟩)
    0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bbdef6bdad6ad69ace70529485210831890739b38bdab4998a4188210842194a4d62d4941cc520c418c6307b9ac5a92841cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4110421
    288 27 494 111 := by decide +kernel
theorem early_three : 111 + 1 = ((Number 3 7 2 thr3 alias3).run ⟨0, []⟩).2.size := by decide +kernel
theorem good_four : good 3 7 3 ((Kit 3 7 3 thr3 alias3).run ⟨0, []⟩)
    0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bddef7b5ed6b56b4d6738294a42908418c4839cd9c5ed5a4cc520c41084210ca5262d4941cc520c418c6307b9ac5a92841cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4110421
    287 27 493 110 := by decide +kernel
theorem early_four : 110 + 1 = ((Number 3 7 3 thr3 alias3).run ⟨0, []⟩).2.size := by decide +kernel
end Ogive.Wires
