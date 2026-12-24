import RoomLocal.Tables.Proof.Glue
/-! # The checks of 5 rows -/
namespace RoomLocal.Tables.Proof
set_option maxRecDepth 100000

def ramp17of25NarrowJobs : List Job := [
  ⟨9, 8, 8, 8, 246, [251, 256, 261, 266, 271, 276, 281, 286, 292, 301, 320, 362], 10191000000000000000⟩,
  ⟨10, 2, 1, 1, 240, [264, 328], 5000000000000000000⟩,
  ⟨11, 2, 1, 1, 232, [256, 320], 2660000000000000000⟩,
  ⟨12, 2, 1, 1, 224, [248, 320], 1510000000000000000⟩,
  ⟨13, 2, 1, 1, 224, [248, 320], 900000000000000000⟩,
  ⟨14, 2, 1, 1, 216, [240, 312], 564000000000000000⟩,
  ⟨15, 2, 1, 1, 208, [232, 304], 368000000000000000⟩,
  ⟨16, 2, 1, 1, 200, [224, 304], 249000000000000000⟩,
  ⟨17, 2, 1, 1, 200, [216, 296], 174000000000000000⟩]
theorem ramp17of25NarrowMain : mainOk (base ramp17of25Narrow 73057090556557052278956449793 73057090556557052279082740614 20310643302049941658) 300 70 8 (targets ramp17of25NarrowJobs) = true := by decide +kernel
theorem ramp17of25NarrowTails : ∀ j ∈ ramp17of25NarrowJobs, j.ok (base ramp17of25Narrow 73057090556557052278956449793 73057090556557052279082740614 20310643302049941658) 18797568000000000000 ramp17of25Narrow.α 560730000000000000000 = true := by
  unfold ramp17of25NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp17of25NarrowHolds : Holds ramp17of25Narrow := holds_of (by decide +kernel) ramp17of25NarrowMain ramp17of25NarrowTails (by decide +kernel)

def ramp17of25FamilyNarrowJobs : List Job := [
  ⟨9, 8, 8, 8, 247, [252, 257, 262, 267, 272, 277, 284, 294, 311, 329, 341, 347], 8025400000000000000⟩,
  ⟨10, 2, 1, 1, 248, [280, 320], 3890000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [280, 320], 2050000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [264, 312], 1150000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [272, 312], 682000000000000000⟩,
  ⟨14, 2, 1, 1, 224, [264, 304], 425000000000000000⟩,
  ⟨15, 2, 1, 1, 216, [264, 304], 276000000000000000⟩,
  ⟨16, 2, 1, 1, 216, [256, 296], 186000000000000000⟩,
  ⟨17, 2, 1, 1, 216, [264, 296], 129000000000000000⟩]
theorem ramp17of25FamilyNarrowMain : mainOk (base ramp17of25FamilyNarrow 72055762823316016012317221462 72055762823316016012443512284 18410805868394979782) 300 70 8 (targets ramp17of25FamilyNarrowJobs) = true := by decide +kernel
theorem ramp17of25FamilyNarrowTails : ∀ j ∈ ramp17of25FamilyNarrowJobs, j.ok (base ramp17of25FamilyNarrow 72055762823316016012317221462 72055762823316016012443512284 18410805868394979782) 18799885000000000000 ramp17of25FamilyNarrow.α 379950000000000000000 = true := by
  unfold ramp17of25FamilyNarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp17of25FamilyNarrowHolds : Holds ramp17of25FamilyNarrow := holds_of (by decide +kernel) ramp17of25FamilyNarrowMain ramp17of25FamilyNarrowTails (by decide +kernel)

def ramp13of19NarrowJobs : List Job := [
  ⟨7, 8, 8, 8, 280, [286, 292, 298, 304, 309, 314, 319, 324, 330, 339, 356, 391], 9027300000000000000⟩,
  ⟨8, 2, 1, 1, 272, [296, 352], 3430000000000000000⟩,
  ⟨9, 2, 1, 1, 264, [288, 344], 1500000000000000000⟩,
  ⟨10, 2, 1, 1, 248, [272, 336], 729000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [264, 336], 386000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [256, 328], 219000000000000000⟩,
  ⟨13, 2, 1, 1, 224, [248, 320], 133000000000000000⟩]
theorem ramp13of19NarrowMain : mainOk (base ramp13of19Narrow 72341291019485750226906346830 72341291019485750227032637652 18220040525610382412) 300 70 8 (targets ramp13of19NarrowJobs) = true := by decide +kernel
theorem ramp13of19NarrowTails : ∀ j ∈ ramp13of19NarrowJobs, j.ok (base ramp13of19Narrow 72341291019485750226906346830 72341291019485750227032637652 18220040525610382412) 18799003000000000000 ramp13of19Narrow.α 553470000000000000000 = true := by
  unfold ramp13of19NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp13of19NarrowHolds : Holds ramp13of19Narrow := holds_of (by decide +kernel) ramp13of19NarrowMain ramp13of19NarrowTails (by decide +kernel)

def ramp9of13NarrowJobs : List Job := [
  ⟨5, 4, 4, 4, 334, [341, 347, 353, 359, 365, 371, 377, 384, 393, 405, 419, 431], 5715400000000000000⟩,
  ⟨6, 1, 1, 1, 320, [344, 392], 1340000000000000000⟩,
  ⟨7, 1, 1, 1, 304, [324, 380], 420000000000000000⟩,
  ⟨8, 1, 1, 1, 288, [308, 372], 161000000000000000⟩,
  ⟨9, 1, 1, 1, 276, [296, 364], 71800000000000000⟩]
theorem ramp9of13NarrowMain : mainOk (base ramp9of13Narrow 72182612508606957835091038667 72182612508606957835185017875 18305888129858232622) 400 160 4 (targets ramp9of13NarrowJobs) = true := by decide +kernel
theorem ramp9of13NarrowTails : ∀ j ∈ ramp9of13NarrowJobs, j.ok (base ramp9of13Narrow 72182612508606957835091038667 72182612508606957835185017875 18305888129858232622) 18824403000000000000 ramp9of13Narrow.α 363200000000000000000 = true := by
  unfold ramp9of13NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp9of13NarrowHolds : Holds ramp9of13Narrow := holds_of (by decide +kernel) ramp9of13NarrowMain ramp9of13NarrowTails (by decide +kernel)

def ramp7of10NarrowJobs : List Job := [
  ⟨4, 4, 4, 4, 374, [381, 388, 395, 402, 409, 416, 422, 429, 436, 445, 458, 479], 5158200000000000000⟩,
  ⟨5, 1, 1, 1, 352, [372, 420], 822000000000000000⟩,
  ⟨6, 1, 1, 1, 328, [348, 404], 204000000000000000⟩,
  ⟨7, 1, 1, 1, 312, [332, 392], 67000000000000000⟩]
theorem ramp7of10NarrowMain : mainOk (base ramp7of10Narrow 71957111499610187949554128900 71957111499610187949648108107 14635308101868038748) 440 200 4 (targets ramp7of10NarrowJobs) = true := by decide +kernel
theorem ramp7of10NarrowTails : ∀ j ∈ ramp7of10NarrowJobs, j.ok (base ramp7of10Narrow 71957111499610187949554128900 71957111499610187949648108107 14635308101868038748) 18824290000000000000 ramp7of10Narrow.α 366710000000000000000 = true := by
  unfold ramp7of10NarrowJobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem ramp7of10NarrowHolds : Holds ramp7of10Narrow := holds_of (by decide +kernel) ramp7of10NarrowMain ramp7of10NarrowTails (by decide +kernel)
end RoomLocal.Tables.Proof
