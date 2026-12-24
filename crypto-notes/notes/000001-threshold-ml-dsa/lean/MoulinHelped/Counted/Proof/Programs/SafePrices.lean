import MoulinHelped.Counted.Proof.Programs.Plan
namespace MoulinHelped.Counted.Programs
def vaultPrices : Prices4 where
  move := ⟨178800001000000, 368700, 1, 319, 38760, 0⟩
  «show» := ⟨69100001000, 192, 0, 64, 0, 0⟩
  sec := ⟨5240000000, 7, 0, 0, 1, 0⟩
  ora := ⟨2 ^ 29 + 2 ^ 17, 16, 0, 0, 0, 1⟩
def safePrices : Prices4 where
  move := ⟨0, 0, 0, 0, 0, 0⟩
  «show» := ⟨26900002000, 0, 0, 0, 8, 0⟩
  sec := ⟨22200002000, 0, 0, 0, 1, 0⟩
  ora := ⟨26 * 2 ^ 28 + 2 ^ 25, 208, 1, 0, 0, 2⟩
end MoulinHelped.Counted.Programs
