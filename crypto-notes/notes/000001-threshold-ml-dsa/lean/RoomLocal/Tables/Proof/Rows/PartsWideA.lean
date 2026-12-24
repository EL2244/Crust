import RoomLocal.Tables.Proof.Glue
/-! # The checks of 2 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def parts13of25WideJobs : List Job := [
  ⟨13, 8, 8, 8, 203, [207, 211, 215, 219, 223, 227, 231, 236, 242, 255, 286, 331], 9883200000000000000⟩,
  ⟨14, 2, 1, 1, 208, [240, 304], 6320000000000000000⟩,
  ⟨15, 2, 1, 1, 200, [232, 304], 4180000000000000000⟩,
  ⟨16, 2, 1, 1, 200, [232, 304], 2840000000000000000⟩,
  ⟨17, 2, 1, 1, 192, [224, 296], 1990000000000000000⟩,
  ⟨18, 2, 1, 1, 184, [216, 296], 1420000000000000000⟩,
  ⟨19, 2, 1, 1, 184, [216, 296], 1040000000000000000⟩,
  ⟨20, 2, 1, 1, 184, [216, 296], 768000000000000000⟩,
  ⟨21, 2, 1, 1, 176, [208, 296], 581000000000000000⟩,
  ⟨22, 2, 1, 1, 176, [208, 296], 446000000000000000⟩,
  ⟨23, 2, 1, 1, 168, [200, 288], 348000000000000000⟩,
  ⟨24, 2, 1, 1, 168, [200, 288], 275000000000000000⟩,
  ⟨25, 2, 1, 1, 168, [200, 288], 220000000000000000⟩]
theorem parts13of25WideMain : mainOk (base parts13of25Wide 70672291032230659238626119431 70672291032230659238752410252 13398426140973519042) 300 70 8 (targets parts13of25WideJobs) = true := by decide +kernel
theorem parts13of25WideTails : ∀ j ∈ parts13of25WideJobs, j.ok (base parts13of25Wide 70672291032230659238626119431 70672291032230659238752410252 13398426140973519042) 18732763000000000000 parts13of25Wide.α 926320000000000000000 = true := by
  unfold parts13of25WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts13of25WideHolds : Holds parts13of25Wide := holds_of (by decide +kernel) parts13of25WideMain parts13of25WideTails (by decide +kernel)

def parts9of17WideJobs : List Job := [
  ⟨9, 8, 8, 8, 248, [253, 258, 263, 269, 278, 292, 310, 323, 330, 334, 336, 408], 7618600000000000000⟩,
  ⟨10, 2, 1, 1, 256, [296, 320], 3670000000000000000⟩,
  ⟨11, 2, 1, 1, 248, [280, 312], 1920000000000000000⟩,
  ⟨12, 2, 1, 1, 248, [288, 312], 1080000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [272, 304], 634000000000000000⟩,
  ⟨14, 2, 1, 1, 232, [280, 304], 393000000000000000⟩,
  ⟨15, 2, 1, 1, 232, [272, 296], 254000000000000000⟩,
  ⟨16, 2, 1, 1, 224, [264, 288], 170000000000000000⟩,
  ⟨17, 2, 1, 1, 232, [272, 288], 118000000000000000⟩]
theorem parts9of17WideMain : mainOk (base parts9of17Wide 69766250658459943734371481863 69766250658459943734497772685 18349855201279160588) 300 70 8 (targets parts9of17WideJobs) = true := by decide +kernel
theorem parts9of17WideTails : ∀ j ∈ parts9of17WideJobs, j.ok (base parts9of17Wide 69766250658459943734371481863 69766250658459943734497772685 18349855201279160588) 18806598000000000000 parts9of17Wide.α 406780000000000000000 = true := by
  unfold parts9of17WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts9of17WideHolds : Holds parts9of17Wide := holds_of (by decide +kernel) parts9of17WideMain parts9of17WideTails (by decide +kernel)
end RoomLocal.Tables.Proof
