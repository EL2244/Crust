import RoomLocal.Tables.Proof.Glue
/-! # The checks of 2 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def parts17of25WideJobs : List Job := [
  ⟨9, 8, 8, 8, 248, [253, 258, 263, 268, 273, 278, 283, 288, 295, 306, 326, 351], 7956300000000000000⟩,
  ⟨10, 2, 1, 1, 248, [272, 320], 3850000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [264, 320], 2020000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [256, 312], 1130000000000000000⟩,
  ⟨13, 2, 1, 1, 224, [248, 304], 668000000000000000⟩,
  ⟨14, 2, 1, 1, 216, [240, 304], 415000000000000000⟩,
  ⟨15, 2, 1, 1, 208, [232, 296], 268000000000000000⟩,
  ⟨16, 2, 1, 1, 208, [232, 296], 180000000000000000⟩,
  ⟨17, 2, 1, 1, 200, [224, 288], 125000000000000000⟩,
  ⟨18, 2, 1, 1, 192, [216, 288], 89300000000000000⟩,
  ⟨19, 2, 1, 1, 192, [216, 288], 66100000000000000⟩,
  ⟨20, 2, 1, 1, 184, [208, 280], 50400000000000000⟩,
  ⟨21, 2, 1, 1, 184, [208, 280], 39700000000000000⟩,
  ⟨22, 2, 1, 1, 184, [216, 280], 32200000000000000⟩,
  ⟨23, 2, 1, 1, 176, [200, 272], 26900000000000000⟩,
  ⟨24, 2, 1, 1, 176, [208, 272], 23100000000000000⟩,
  ⟨25, 2, 1, 1, 176, [216, 272], 20300000000000000⟩]
theorem parts17of25WideMain : mainOk (base parts17of25Wide 67688272870732015947200767600 67688272870732015947327058422 15830592378080286666) 300 70 8 (targets parts17of25WideJobs) = true := by decide +kernel
theorem parts17of25WideTails : ∀ j ∈ parts17of25WideJobs, j.ok (base parts17of25Wide 67688272870732015947200767600 67688272870732015947327058422 15830592378080286666) 18757659000000000000 parts17of25Wide.α 381310000000000000000 = true := by
  unfold parts17of25WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts17of25WideHolds : Holds parts17of25Wide := holds_of (by decide +kernel) parts17of25WideMain parts17of25WideTails (by decide +kernel)

def parts13of19WideJobs : List Job := [
  ⟨7, 8, 8, 8, 281, [287, 293, 298, 303, 308, 313, 318, 323, 329, 338, 354, 380], 8418900000000000000⟩,
  ⟨8, 2, 1, 1, 272, [296, 344], 3160000000000000000⟩,
  ⟨9, 2, 1, 1, 264, [288, 336], 1370000000000000000⟩,
  ⟨10, 2, 1, 1, 256, [272, 328], 655000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [256, 320], 343000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [248, 312], 193000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [248, 312], 116000000000000000⟩,
  ⟨14, 2, 1, 1, 224, [240, 312], 73300000000000000⟩,
  ⟨15, 2, 1, 1, 216, [232, 304], 49200000000000000⟩,
  ⟨16, 2, 1, 1, 208, [224, 296], 34800000000000000⟩,
  ⟨17, 2, 1, 1, 208, [224, 296], 26000000000000000⟩,
  ⟨18, 2, 1, 1, 200, [216, 296], 20400000000000000⟩,
  ⟨19, 2, 1, 1, 192, [208, 288], 16800000000000000⟩]
theorem parts13of19WideMain : mainOk (base parts13of19Wide 67105264130211768765073545700 67105264130211768765199836522 17045486944084056848) 300 70 8 (targets parts13of19WideJobs) = true := by decide +kernel
theorem parts13of19WideTails : ∀ j ∈ parts13of19WideJobs, j.ok (base parts13of19Wide 67105264130211768765073545700 67105264130211768765199836522 17045486944084056848) 18814758000000000000 parts13of19Wide.α 378080000000000000000 = true := by
  unfold parts13of19WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts13of19WideHolds : Holds parts13of19Wide := holds_of (by decide +kernel) parts13of19WideMain parts13of19WideTails (by decide +kernel)
end RoomLocal.Tables.Proof
