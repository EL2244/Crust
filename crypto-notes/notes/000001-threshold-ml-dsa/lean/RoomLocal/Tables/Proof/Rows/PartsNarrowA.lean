import RoomLocal.Tables.Proof.Glue
/-! # The checks of 3 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def parts13of25NarrowJobs : List Job := [
  ⟨13, 8, 8, 8, 202, [206, 210, 214, 218, 222, 226, 230, 234, 239, 247, 271, 330], 10459000000000000000⟩,
  ⟨14, 2, 1, 1, 200, [224, 304], 6760000000000000000⟩,
  ⟨15, 2, 1, 1, 200, [224, 304], 4520000000000000000⟩,
  ⟨16, 2, 1, 1, 192, [216, 296], 3110000000000000000⟩,
  ⟨17, 2, 1, 1, 192, [216, 296], 2190000000000000000⟩,
  ⟨18, 2, 1, 1, 184, [208, 296], 1580000000000000000⟩,
  ⟨19, 2, 1, 1, 184, [208, 296], 1170000000000000000⟩,
  ⟨20, 2, 1, 1, 176, [200, 288], 870000000000000000⟩,
  ⟨21, 2, 1, 1, 176, [200, 288], 663000000000000000⟩,
  ⟨22, 2, 1, 1, 168, [192, 288], 513000000000000000⟩,
  ⟨23, 2, 1, 1, 168, [192, 288], 402000000000000000⟩,
  ⟨24, 2, 1, 1, 168, [192, 288], 320000000000000000⟩,
  ⟨25, 2, 1, 1, 160, [184, 280], 257000000000000000⟩]
theorem parts13of25NarrowMain : mainOk (base parts13of25Narrow 75194445704502202818055403892 75194445704502202818181694714 14282668884373508186) 300 70 8 (targets parts13of25NarrowJobs) = true := by decide +kernel
theorem parts13of25NarrowTails : ∀ j ∈ parts13of25NarrowJobs, j.ok (base parts13of25Narrow 75194445704502202818055403892 75194445704502202818181694714 14282668884373508186) 18718167000000000000 parts13of25Narrow.α 958020000000000000000 = true := by
  unfold parts13of25NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts13of25NarrowHolds : Holds parts13of25Narrow := holds_of (by decide +kernel) parts13of25NarrowMain parts13of25NarrowTails (by decide +kernel)

def parts9of17NarrowJobs : List Job := [
  ⟨9, 8, 8, 8, 245, [250, 255, 260, 265, 270, 275, 280, 285, 291, 299, 316, 363], 10471000000000000000⟩,
  ⟨10, 2, 1, 1, 240, [264, 328], 5180000000000000000⟩,
  ⟨11, 2, 1, 1, 232, [256, 320], 2780000000000000000⟩,
  ⟨12, 2, 1, 1, 224, [248, 320], 1590000000000000000⟩,
  ⟨13, 2, 1, 1, 216, [240, 312], 955000000000000000⟩,
  ⟨14, 2, 1, 1, 216, [232, 312], 602000000000000000⟩,
  ⟨15, 2, 1, 1, 208, [224, 304], 395000000000000000⟩,
  ⟨16, 2, 1, 1, 200, [216, 296], 268000000000000000⟩,
  ⟨17, 2, 1, 1, 200, [216, 296], 188000000000000000⟩]
theorem parts9of17NarrowMain : mainOk (base parts9of17Narrow 74761827555070304944728408258 74761827555070304944854699080 20091466074609700404) 300 70 8 (targets parts9of17NarrowJobs) = true := by decide +kernel
theorem parts9of17NarrowTails : ∀ j ∈ parts9of17NarrowJobs, j.ok (base parts9of17Narrow 74761827555070304944728408258 74761827555070304944854699080 20091466074609700404) 18792662000000000000 parts9of17Narrow.α 554670000000000000000 = true := by
  unfold parts9of17NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts9of17NarrowHolds : Holds parts9of17Narrow := holds_of (by decide +kernel) parts9of17NarrowMain parts9of17NarrowTails (by decide +kernel)

def parts5of9NarrowJobs : List Job := [
  ⟨5, 4, 4, 4, 334, [341, 348, 355, 361, 367, 373, 379, 385, 392, 401, 415, 445], 6445700000000000000⟩,
  ⟨6, 1, 1, 1, 316, [336, 392], 1540000000000000000⟩,
  ⟨7, 1, 1, 1, 300, [320, 380], 489000000000000000⟩,
  ⟨8, 1, 1, 1, 288, [308, 372], 190000000000000000⟩,
  ⟨9, 1, 1, 1, 272, [292, 360], 85300000000000000⟩]
theorem parts5of9NarrowMain : mainOk (base parts5of9Narrow 73652298652876787476277255955 73652298652876787476371235162 20203391949601249586) 400 160 4 (targets parts5of9NarrowJobs) = true := by decide +kernel
theorem parts5of9NarrowTails : ∀ j ∈ parts5of9NarrowJobs, j.ok (base parts5of9Narrow 73652298652876787476277255955 73652298652876787476371235162 20203391949601249586) 18822702000000000000 parts5of9Narrow.α 428290000000000000000 = true := by
  unfold parts5of9NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem parts5of9NarrowHolds : Holds parts5of9Narrow := holds_of (by decide +kernel) parts5of9NarrowMain parts5of9NarrowTails (by decide +kernel)
end RoomLocal.Tables.Proof
