import RoomLocal.Tables.Proof.Glue
/-! # The checks of the row 3 of 5 on stock pieces -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000

def stock3of5Jobs : List Job := [
  ⟨3, 4, 4, 4, 441, [448, 455, 462, 468, 474, 480, 487, 494, 501, 508, 515, 522], 1313100000000000000⟩,
  ⟨4, 1, 1, 1, 412, [436, 484], 84000000000000000⟩,
  ⟨5, 1, 1, 1, 380, [404, 464], 14200000000000000⟩]
theorem stock3of5Main : mainOk (base stock3of5 70312140388817993925363407068 70312140388817993925457386275 15354176727653196632) 640 840 4 (targets stock3of5Jobs) = true := by decide +kernel
theorem stock3of5Tails : ∀ j ∈ stock3of5Jobs, j.ok (base stock3of5 70312140388817993925363407068 70312140388817993925457386275 15354176727653196632) 18825207000000000000 stock3of5.α 308450000000000000000 = true := by
  unfold stock3of5Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem stock3of5Holds : Holds stock3of5 := holds_of (by decide +kernel) stock3of5Main stock3of5Tails (by decide +kernel)
end RoomLocal.Tables.Proof
