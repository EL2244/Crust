import RoomLocal.Tables.Proof.Glue
/-! # The checks of 2 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000

def stock5of9Jobs : List Job := [
  ⟨5, 4, 4, 4, 336, [342, 348, 354, 360, 366, 372, 378, 385, 392, 399, 405, 410], 5544500000000000000⟩,
  ⟨6, 1, 1, 1, 320, [340, 380], 1280000000000000000⟩,
  ⟨7, 1, 1, 1, 304, [324, 372], 395000000000000000⟩,
  ⟨8, 1, 1, 1, 288, [308, 360], 150000000000000000⟩,
  ⟨9, 1, 1, 1, 276, [296, 352], 66100000000000000⟩]
theorem stock5of9Main : mainOk (base stock5of9 69642837053188931999621391306 69642837053188931999715370513 18245733231767611400) 400 160 4 (targets stock5of9Jobs) = true := by decide +kernel
theorem stock5of9Tails : ∀ j ∈ stock5of9Jobs, j.ok (base stock5of9 69642837053188931999621391306 69642837053188931999715370513 18245733231767611400) 18827580000000000000 stock5of9.α 306390000000000000000 = true := by
  unfold stock5of9Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem stock5of9Holds : Holds stock5of9 := holds_of (by decide +kernel) stock5of9Main stock5of9Tails (by decide +kernel)

def stock7of10Jobs : List Job := [
  ⟨4, 4, 4, 4, 375, [382, 389, 396, 403, 409, 415, 421, 427, 434, 441, 451, 465], 5646000000000000000⟩,
  ⟨5, 1, 1, 1, 352, [372, 412], 880000000000000000⟩,
  ⟨6, 1, 1, 1, 332, [348, 396], 214000000000000000⟩,
  ⟨7, 1, 1, 1, 312, [328, 384], 69200000000000000⟩,
  ⟨8, 1, 1, 1, 296, [312, 372], 28300000000000000⟩,
  ⟨9, 1, 1, 1, 280, [296, 360], 14400000000000000⟩,
  ⟨10, 1, 1, 1, 268, [284, 352], 9020000000000000⟩]
theorem stock7of10Main : mainOk (base stock7of10 68085275972143594630896952685 68085275972143594630990931892 14480899335811452810) 440 200 4 (targets stock7of10Jobs) = true := by decide +kernel
theorem stock7of10Tails : ∀ j ∈ stock7of10Jobs, j.ok (base stock7of10 68085275972143594630896952685 68085275972143594630990931892 14480899335811452810) 18829081000000000000 stock7of10.α 390540000000000000000 = true := by
  unfold stock7of10Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem stock7of10Holds : Holds stock7of10 := holds_of (by decide +kernel) stock7of10Main stock7of10Tails (by decide +kernel)
end RoomLocal.Tables.Proof
