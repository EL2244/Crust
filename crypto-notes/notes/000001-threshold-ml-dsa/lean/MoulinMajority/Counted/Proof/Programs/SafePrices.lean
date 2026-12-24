import MoulinMajority.Counted.Proof.Programs.Plan
namespace MoulinMajority.Counted.Programs
def vaultPrices : Prices4 where
  move := ⟨178500001000000, 465600, 1, 319, 38760, 0⟩
  «show» := ⟨69100001000, 192, 0, 64, 0, 0⟩
  sec := ⟨2 ^ 15, 0, 0, 0, 1, 0⟩
  ora := ⟨2 ^ 29 + 2 ^ 17, 16, 0, 0, 0, 1⟩
def safePrices : Prices4 where
  move := ⟨0, 0, 0, 0, 0, 0⟩
  «show» := ⟨26900002000, 0, 0, 0, 8, 0⟩
  sec := ⟨22200002000, 0, 0, 0, 1, 0⟩
  ora := ⟨26 * 2 ^ 28 + 2 ^ 25, 208, 1, 0, 0, 2⟩
end MoulinMajority.Counted.Programs
