import RoomLocal.Tables.Proof.Glue
/-! # The checks of 3 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def parts17of25NarrowJobs : List Job := [
  ⟨9, 8, 8, 8, 247, [252, 257, 262, 267, 272, 277, 282, 287, 293, 301, 320, 363], 8703600000000000000⟩,
  ⟨10, 2, 1, 1, 240, [264, 328], 4260000000000000000⟩,
  ⟨11, 2, 1, 1, 232, [256, 320], 2260000000000000000⟩,
  ⟨12, 2, 1, 1, 224, [248, 320], 1280000000000000000⟩,
  ⟨13, 2, 1, 1, 224, [248, 320], 764000000000000000⟩,
  ⟨14, 2, 1, 1, 216, [240, 312], 479000000000000000⟩,
  ⟨15, 2, 1, 1, 208, [232, 312], 312000000000000000⟩,
  ⟨16, 2, 1, 1, 200, [224, 304], 211000000000000000⟩,
  ⟨17, 2, 1, 1, 200, [216, 296], 148000000000000000⟩,
  ⟨18, 2, 1, 1, 192, [216, 296], 106000000000000000⟩,
  ⟨19, 2, 1, 1, 192, [208, 296], 78700000000000000⟩,
  ⟨20, 2, 1, 1, 184, [200, 288], 60000000000000000⟩,
  ⟨21, 2, 1, 1, 184, [200, 288], 47100000000000000⟩,
  ⟨22, 2, 1, 1, 176, [192, 280], 38000000000000000⟩,
  ⟨23, 2, 1, 1, 176, [192, 280], 31500000000000000⟩,
  ⟨24, 2, 1, 1, 176, [192, 280], 26800000000000000⟩,
  ⟨25, 2, 1, 1, 168, [184, 280], 23400000000000000⟩]
theorem parts17of25NarrowMain : mainOk (base parts17of25Narrow 73533399496025691109970633302 73533399496025691110096924124 18958171680416306508) 300 70 8 (targets parts17of25NarrowJobs) = true := by decide +kernel
theorem parts17of25NarrowTails : ∀ j ∈ parts17of25NarrowJobs, j.ok (base parts17of25Narrow 73533399496025691109970633302 73533399496025691110096924124 18958171680416306508) 18795967000000000000 parts17of25Narrow.α 400140000000000000000 = true := by
  unfold parts17of25NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts17of25NarrowHolds : Holds parts17of25Narrow := holds_of (by decide +kernel) parts17of25NarrowMain parts17of25NarrowTails (by decide +kernel)

def parts13of19NarrowJobs : List Job := [
  ⟨7, 8, 8, 8, 281, [287, 293, 299, 305, 311, 316, 321, 326, 332, 340, 357, 394], 7403300000000000000⟩,
  ⟨8, 2, 1, 1, 272, [296, 352], 2810000000000000000⟩,
  ⟨9, 2, 1, 1, 264, [288, 352], 1230000000000000000⟩,
  ⟨10, 2, 1, 1, 256, [272, 336], 595000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [256, 328], 315000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [248, 320], 179000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [248, 320], 109000000000000000⟩,
  ⟨14, 2, 1, 1, 224, [240, 320], 69200000000000000⟩,
  ⟨15, 2, 1, 1, 216, [232, 312], 46900000000000000⟩,
  ⟨16, 2, 1, 1, 208, [224, 304], 33500000000000000⟩,
  ⟨17, 2, 1, 1, 200, [216, 304], 25200000000000000⟩,
  ⟨18, 2, 1, 1, 200, [216, 304], 19900000000000000⟩,
  ⟨19, 2, 1, 1, 192, [208, 296], 16600000000000000⟩]
theorem parts13of19NarrowMain : mainOk (base parts13of19Narrow 73201183796184045905646722195 73201183796184045905773013017 17080386229038813768) 300 70 8 (targets parts13of19NarrowJobs) = true := by decide +kernel
theorem parts13of19NarrowTails : ∀ j ∈ parts13of19NarrowJobs, j.ok (base parts13of19Narrow 73201183796184045905646722195 73201183796184045905773013017 17080386229038813768) 18796379000000000000 parts13of19Narrow.α 348550000000000000000 = true := by
  unfold parts13of19NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts13of19NarrowHolds : Holds parts13of19Narrow := holds_of (by decide +kernel) parts13of19NarrowMain parts13of19NarrowTails (by decide +kernel)

def parts7of10NarrowJobs : List Job := [
  ⟨4, 4, 4, 4, 374, [381, 388, 395, 402, 409, 416, 422, 429, 436, 445, 458, 479], 4984700000000000000⟩,
  ⟨5, 1, 1, 1, 352, [372, 420], 796000000000000000⟩,
  ⟨6, 1, 1, 1, 332, [352, 408], 197000000000000000⟩,
  ⟨7, 1, 1, 1, 312, [332, 392], 64900000000000000⟩,
  ⟨8, 1, 1, 1, 296, [316, 384], 26900000000000000⟩,
  ⟨9, 1, 1, 1, 280, [300, 372], 13900000000000000⟩,
  ⟨10, 1, 1, 1, 268, [288, 364], 8860000000000000⟩]
theorem parts7of10NarrowMain : mainOk (base parts7of10Narrow 71998170064016203542419333681 71998170064016203542513312889 14594979031994440962) 440 200 4 (targets parts7of10NarrowJobs) = true := by decide +kernel
theorem parts7of10NarrowTails : ∀ j ∈ parts7of10NarrowJobs, j.ok (base parts7of10Narrow 71998170064016203542419333681 71998170064016203542513312889 14594979031994440962) 18824239000000000000 parts7of10Narrow.α 343110000000000000000 = true := by
  unfold parts7of10NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts7of10NarrowHolds : Holds parts7of10Narrow := holds_of (by decide +kernel) parts7of10NarrowMain parts7of10NarrowTails (by decide +kernel)
end RoomLocal.Tables.Proof
