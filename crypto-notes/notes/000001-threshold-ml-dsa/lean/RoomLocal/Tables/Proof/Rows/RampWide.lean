import RoomLocal.Tables.Proof.Glue
/-! # The checks of 5 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000

def ramp17of25WideJobs : List Job := [
  ⟨9, 8, 8, 8, 249, [254, 259, 264, 269, 275, 283, 295, 309, 320, 327, 331, 404], 7832400000000000000⟩,
  ⟨10, 2, 1, 1, 256, [288, 312], 3760000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [272, 304], 1960000000000000000⟩,
  ⟨12, 2, 1, 1, 240, [272, 304], 1090000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [264, 296], 642000000000000000⟩,
  ⟨14, 2, 1, 1, 232, [272, 296], 396000000000000000⟩,
  ⟨15, 2, 1, 1, 224, [264, 288], 255000000000000000⟩,
  ⟨16, 2, 1, 1, 224, [264, 288], 171000000000000000⟩,
  ⟨17, 2, 1, 1, 216, [256, 280], 118000000000000000⟩]
theorem ramp17of25WideMain : mainOk (base ramp17of25Wide 66646564700316528508443395667 66646564700316528508569686489 16817632401639945422) 300 70 8 (targets ramp17of25WideJobs) = true := by decide +kernel
theorem ramp17of25WideTails : ∀ j ∈ ramp17of25WideJobs, j.ok (base ramp17of25Wide 66646564700316528508443395667 66646564700316528508569686489 16817632401639945422) 18816089000000000000 ramp17of25Wide.α 306860000000000000000 = true := by
  unfold ramp17of25WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp17of25WideHolds : Holds ramp17of25Wide := holds_of (by decide +kernel) ramp17of25WideMain ramp17of25WideTails (by decide +kernel)

def ramp17of25FamilyWideJobs : List Job := [
  ⟨9, 8, 8, 8, 250, [255, 260, 265, 272, 281, 293, 305, 314, 319, 322, 324, 398], 6368100000000000000⟩,
  ⟨10, 2, 1, 1, 248, [272, 296, 312], 3040000000000000000⟩,
  ⟨11, 2, 1, 1, 248, [280, 304], 1580000000000000000⟩,
  ⟨12, 2, 1, 1, 256, [288, 304], 873000000000000000⟩,
  ⟨13, 2, 1, 1, 240, [272, 296], 512000000000000000⟩,
  ⟨14, 2, 1, 1, 232, [264, 288], 316000000000000000⟩,
  ⟨15, 2, 1, 1, 240, [272, 288], 203000000000000000⟩,
  ⟨16, 2, 1, 1, 232, [264, 280], 136000000000000000⟩,
  ⟨17, 2, 1, 1, 224, [256, 272], 93800000000000000⟩]
theorem ramp17of25FamilyWideMain : mainOk (base ramp17of25FamilyWide 64756436621149813311071432077 64756436621149813311197722899 17816112680136220952) 300 70 8 (targets ramp17of25FamilyWideJobs) = true := by decide +kernel
theorem ramp17of25FamilyWideTails : ∀ j ∈ ramp17of25FamilyWideJobs, j.ok (base ramp17of25FamilyWide 64756436621149813311071432077 64756436621149813311197722899 17816112680136220952) 18821661000000000000 ramp17of25FamilyWide.α 244910000000000000000 = true := by
  unfold ramp17of25FamilyWideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp17of25FamilyWideHolds : Holds ramp17of25FamilyWide := holds_of (by decide +kernel) ramp17of25FamilyWideMain ramp17of25FamilyWideTails (by decide +kernel)

def ramp13of19WideJobs : List Job := [
  ⟨7, 8, 8, 8, 282, [287, 292, 297, 302, 307, 312, 317, 323, 331, 343, 362, 387], 6592200000000000000⟩,
  ⟨8, 2, 1, 1, 280, [304, 352], 2450000000000000000⟩,
  ⟨9, 2, 1, 1, 264, [288, 344], 1050000000000000000⟩,
  ⟨10, 2, 1, 1, 256, [280, 344], 498000000000000000⟩,
  ⟨11, 2, 1, 1, 248, [272, 336], 259000000000000000⟩,
  ⟨12, 2, 1, 1, 240, [264, 328], 146000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [256, 328], 86800000000000000⟩]
theorem ramp13of19WideMain : mainOk (base ramp13of19Wide 65911229091311928708297924517 65911229091311928708424215339 14558691809123360292) 300 70 8 (targets ramp13of19WideJobs) = true := by decide +kernel
theorem ramp13of19WideTails : ∀ j ∈ ramp13of19WideJobs, j.ok (base ramp13of19Wide 65911229091311928708297924517 65911229091311928708424215339 14558691809123360292) 18818152000000000000 ramp13of19Wide.α 362330000000000000000 = true := by
  unfold ramp13of19WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp13of19WideHolds : Holds ramp13of19Wide := holds_of (by decide +kernel) ramp13of19WideMain ramp13of19WideTails (by decide +kernel)

def ramp9of13WideJobs : List Job := [
  ⟨5, 4, 4, 4, 339, [345, 350, 355, 360, 365, 370, 375, 380, 384, 388, 391, 500], 4249600000000000000⟩,
  ⟨6, 1, 1, 1, 324, [344, 372], 950000000000000000⟩,
  ⟨7, 1, 1, 1, 308, [328, 364], 287000000000000000⟩,
  ⟨8, 1, 1, 1, 292, [312, 356], 107000000000000000⟩,
  ⟨9, 1, 1, 1, 280, [296, 344], 46700000000000000⟩]
theorem ramp9of13WideMain : mainOk (base ramp9of13Wide 64917390285926898246067539165 64917390285926898246161518372 17343699567406582034) 400 160 4 (targets ramp9of13WideJobs) = true := by decide +kernel
theorem ramp9of13WideTails : ∀ j ∈ ramp9of13WideJobs, j.ok (base ramp9of13Wide 64917390285926898246067539165 64917390285926898246161518372 17343699567406582034) 18833592000000000000 ramp9of13Wide.α 242930000000000000000 = true := by
  unfold ramp9of13WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp9of13WideHolds : Holds ramp9of13Wide := holds_of (by decide +kernel) ramp9of13WideMain ramp9of13WideTails (by decide +kernel)

def ramp7of10WideJobs : List Job := [
  ⟨4, 4, 4, 4, 378, [385, 392, 398, 404, 410, 416, 422, 428, 434, 441, 450, 462], 3936800000000000000⟩,
  ⟨5, 1, 1, 1, 356, [376, 416], 581000000000000000⟩,
  ⟨6, 1, 1, 1, 332, [352, 400], 137000000000000000⟩,
  ⟨7, 1, 1, 1, 316, [332, 384], 43600000000000000⟩]
theorem ramp7of10WideMain : mainOk (base ramp7of10Wide 64310971266392343137804573845 64310971266392343137898553052 13111008932631126604) 440 200 4 (targets ramp7of10WideJobs) = true := by decide +kernel
theorem ramp7of10WideTails : ∀ j ∈ ramp7of10WideJobs, j.ok (base ramp7of10Wide 64310971266392343137804573845 64310971266392343137898553052 13111008932631126604) 18833721000000000000 ramp7of10Wide.α 224120000000000000000 = true := by
  unfold ramp7of10WideJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp7of10WideHolds : Holds ramp7of10Wide := holds_of (by decide +kernel) ramp7of10WideMain ramp7of10WideTails (by decide +kernel)
end RoomLocal.Tables.Proof
