import CorrelatedParts.Proof.Tables.Glue
/-! # The checks of the rows with fewer than half corrupt -/
namespace CorrelatedParts.Tables
open RoomLocal.Tables.Proof
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def row5of9Jobs : List Job := [
  ⟨5, 4, 4, 4, 338, [344, 350, 356, 362, 368, 374, 380, 386, 392, 400, 411, 426], 4303300000000000000⟩,
  ⟨6, 1, 1, 1, 324, [344, 384], 988000000000000000⟩,
  ⟨7, 1, 1, 1, 304, [324, 372], 303000000000000000⟩,
  ⟨8, 1, 1, 1, 292, [312, 364], 114000000000000000⟩,
  ⟨9, 1, 1, 1, 276, [296, 352], 50300000000000000⟩]
theorem row5of9Main : mainOk (base row5of9 65027406722579613575475669996 65027406722579613575569649204 17165479542200716288) 400 160 4 (targets row5of9Jobs) = true := by decide +kernel
theorem row5of9Tails : ∀ j ∈ row5of9Jobs, j.ok (base row5of9 65027406722579613575475669996 65027406722579613575569649204 17165479542200716288) 18834027000000000000 row5of9.α 229990000000000000000 = true := by
  unfold row5of9Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem row5of9Holds : Holds row5of9 := holds_of (by simp [rows]) (by decide +kernel) row5of9Main row5of9Tails (by decide +kernel)

def row7of13Jobs : List Job := [
  ⟨7, 8, 8, 8, 283, [289, 294, 299, 304, 309, 314, 319, 324, 330, 339, 354, 379], 7260700000000000000⟩,
  ⟨8, 2, 1, 1, 272, [296, 344], 2750000000000000000⟩,
  ⟨9, 2, 1, 1, 264, [288, 336], 1200000000000000000⟩,
  ⟨10, 2, 1, 1, 256, [272, 328], 576000000000000000⟩,
  ⟨11, 2, 1, 1, 248, [264, 320], 303000000000000000⟩,
  ⟨12, 2, 1, 1, 240, [256, 320], 171000000000000000⟩,
  ⟨13, 2, 1, 1, 232, [248, 312], 103000000000000000⟩]
theorem row7of13Main : mainOk (base row7of13 66736164535203238685750739937 66736164535203238685877030758 17297623386055203204) 300 70 8 (targets row7of13Jobs) = true := by decide +kernel
theorem row7of13Tails : ∀ j ∈ row7of13Jobs, j.ok (base row7of13 66736164535203238685750739937 66736164535203238685877030758 17297623386055203204) 18816181000000000000 row7of13.α 331940000000000000000 = true := by
  unfold row7of13Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem row7of13Holds : Holds row7of13 := holds_of (by simp [rows]) (by decide +kernel) row7of13Main row7of13Tails (by decide +kernel)

def row9of17Jobs : List Job := [
  ⟨9, 8, 8, 8, 248, [253, 258, 263, 268, 273, 278, 283, 288, 295, 307, 328, 358], 7946500000000000000⟩,
  ⟨10, 2, 1, 1, 248, [272, 328], 3910000000000000000⟩,
  ⟨11, 2, 1, 1, 240, [272, 328], 2080000000000000000⟩,
  ⟨12, 2, 1, 1, 232, [256, 320], 1180000000000000000⟩,
  ⟨13, 2, 1, 1, 224, [248, 312], 701000000000000000⟩,
  ⟨14, 2, 1, 1, 216, [240, 312], 438000000000000000⟩,
  ⟨15, 2, 1, 1, 208, [232, 304], 285000000000000000⟩,
  ⟨16, 2, 1, 1, 208, [232, 304], 192000000000000000⟩,
  ⟨17, 2, 1, 1, 200, [224, 304], 134000000000000000⟩]
theorem row9of17Main : mainOk (base row9of17 67477323474925497488303677767 67477323474925497488429968589 17597988754718487486) 300 70 8 (targets row9of17Jobs) = true := by decide +kernel
theorem row9of17Tails : ∀ j ∈ row9of17Jobs, j.ok (base row9of17 67477323474925497488303677767 67477323474925497488429968589 17597988754718487486) 18815853000000000000 row9of17.α 466930000000000000000 = true := by
  unfold row9of17Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem row9of17Holds : Holds row9of17 := holds_of (by simp [rows]) (by decide +kernel) row9of17Main row9of17Tails (by decide +kernel)

def row13of25Jobs : List Job := [
  ⟨13, 8, 8, 8, 206, [210, 214, 218, 222, 226, 230, 234, 238, 244, 256, 283, 324], 9169100000000000000⟩,
  ⟨14, 2, 1, 1, 208, [240, 304], 5890000000000000000⟩,
  ⟨15, 2, 1, 1, 200, [232, 296], 3910000000000000000⟩,
  ⟨16, 2, 1, 1, 200, [232, 296], 2670000000000000000⟩,
  ⟨17, 2, 1, 1, 192, [224, 296], 1870000000000000000⟩,
  ⟨18, 2, 1, 1, 192, [224, 296], 1350000000000000000⟩,
  ⟨19, 2, 1, 1, 184, [216, 288], 981000000000000000⟩,
  ⟨20, 2, 1, 1, 184, [216, 288], 731000000000000000⟩,
  ⟨21, 2, 1, 1, 176, [200, 280], 554000000000000000⟩,
  ⟨22, 2, 1, 1, 176, [200, 280], 426000000000000000⟩,
  ⟨23, 2, 1, 1, 168, [200, 280], 333000000000000000⟩,
  ⟨24, 2, 1, 1, 168, [200, 280], 264000000000000000⟩,
  ⟨25, 2, 1, 1, 168, [192, 280], 211000000000000000⟩]
theorem row13of25Main : mainOk (base row13of25 68328467315352721874473674805 68328467315352721874599965626 18309296615315432084) 300 70 8 (targets row13of25Jobs) = true := by decide +kernel
theorem row13of25Tails : ∀ j ∈ row13of25Jobs, j.ok (base row13of25 68328467315352721874473674805 68328467315352721874599965626 18309296615315432084) 18815634000000000000 row13of25.α 453850000000000000000 = true := by
  unfold row13of25Jobs
  repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.2 ⟨by decide +kernel, ?_⟩
theorem row13of25Holds : Holds row13of25 := holds_of (by simp [rows]) (by decide +kernel) row13of25Main row13of25Tails (by decide +kernel)
end CorrelatedParts.Tables
