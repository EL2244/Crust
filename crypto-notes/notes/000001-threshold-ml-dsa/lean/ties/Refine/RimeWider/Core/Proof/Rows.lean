import Refine.RimeWider.Core.Proof.Release
/-! # The checks of the five tables -/
namespace Refine.RampCore.Proof
open Refine.RimeWider (Row nine ramp)
open RoomLocal.Tables.Proof (Base)
open CorrelatedParts.Tables (Fit fit_of)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem order_of {ρ : Row} {β : Base} {R w J n : ℕ} {jobs : List Job} {a xi x : ℕ}
    (h₁ : CorrelatedParts.Tables.mainOk β w J n (jobs.map fun j => (j.g, j.L)) = true)
    (h₂ : ∀ j ∈ jobs, RoomLocal.Tables.Proof.tailOk β R (a + 1) j.g j.n1 j.n2 j.n3 j.k j.ks j.L x = true)
    (h₃ : jobs.map (·.g) = List.range' (ρ.T - ρ.f) (ρ.f + 1) ∧ ρ.f + 2 ≤ ρ.T ∧ ρ.T ≤ 17 ∧ 2 ≤ a ∧ a ≤ 256 ∧ x ≤ 2 ^ 128 ∧
      (x + 2 ^ 47) ^ 100 * 2 ^ xi ≤ 2 ^ 12800) : orderOk ρ β R w J n jobs a xi x = true := by
  rw [orderOk, h₁, List.all_eq_true.2 h₂, decide_eq_true h₃]; rfl

namespace Four
def row : Row := ramp 7 10 3 0 3 8738330 347056 28620558 1136706 231694 112516 77813 66500000 207 5000 10 22465 6 20 RimeWider.Table.four
def base : Base := ⟨66500000, 414, 20, RimeWider.Table.four.map (· / 2), 61748818573710691359805048607, 61748818573710691359899027814, 13882887451140341581⟩
theorem link : Link row base 207 5000 RimeWider.Table.four := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem fit : Fit base 18762911000000000000 := fit_of (by decide +kernel)
theorem low : orderOk row base 18762911000000000000 440 200 4 [
    ⟨4, 4, 4, 4, 386, [392, 398, 404, 410, 416, 421, 426, 431, 437, 443, 450, 457], 1217000000000000000⟩,
    ⟨5, 2, 1, 1, 360, [372, 388, 420], 171800000000000000⟩,
    ⟨6, 2, 1, 1, 340, [348, 364, 404], 39720000000000000⟩,
    ⟨7, 2, 1, 1, 316, [324, 340, 388], 13570000000000000⟩] 181 6127 57080000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
theorem high : orderOk row base 18762911000000000000 440 200 4 [
    ⟨4, 4, 4, 4, 383, [389, 395, 401, 407, 413, 419, 425, 431, 438, 445, 452, 458], 1217000000000000000⟩,
    ⟨5, 2, 1, 1, 360, [376, 400, 432], 171800000000000000⟩,
    ⟨6, 2, 1, 1, 336, [348, 376, 420], 39720000000000000⟩,
    ⟨7, 2, 1, 1, 316, [328, 352, 408], 13570000000000000⟩] 255 5939 235300000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
end Four

namespace Nine
def row : Row := ramp 9 13 4 0 3 3324659 132044 70630292 2805182 102376 48276 33214 55500000 83 2000 10 23449 9 10 RimeWider.Table.nine
def base : Base := ⟨55500000, 415, 10, RimeWider.Table.nine.map (· / 2), 62679422119871903007506345541, 62679422119871903007632636363, 15254502091330925958⟩
theorem link : Link row base 83 2000 RimeWider.Table.nine := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem fit : Fit base 18787193000000000000 := fit_of (by decide +kernel)
theorem low : orderOk row base 18787193000000000000 300 70 8 [
    ⟨5, 8, 8, 8, 343, [349, 355, 361, 367, 372, 377, 382, 388, 395, 403, 414, 427], 1817000000000000000⟩,
    ⟨6, 2, 1, 1, 324, [336, 356, 392], 400800000000000000⟩,
    ⟨7, 2, 1, 1, 308, [316, 336, 380], 120300000000000000⟩,
    ⟨8, 2, 1, 1, 292, [300, 320, 372], 45260000000000000⟩,
    ⟨9, 2, 1, 1, 280, [288, 308, 364], 20890000000000000⟩] 181 6102 68100000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
theorem high : orderOk row base 18787193000000000000 300 70 8 [
    ⟨5, 8, 8, 8, 341, [347, 353, 359, 365, 371, 378, 386, 395, 404, 414, 423, 432], 1817000000000000000⟩,
    ⟨6, 2, 1, 1, 328, [344, 372, 408], 400800000000000000⟩,
    ⟨7, 2, 1, 1, 308, [324, 356, 400], 120300000000000000⟩,
    ⟨8, 2, 1, 1, 292, [304, 336, 388], 45260000000000000⟩,
    ⟨9, 2, 1, 1, 280, [292, 324, 384], 20890000000000000⟩] 255 5936 230800000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
end Nine

namespace Thirteen
def row : Row := ramp 13 19 6 0 3 359523 14279 243070389 9653884 33003 14348 9865 41600000 419 10000 11 23643 20 10 RimeWider.Table.thirteen
def base : Base := ⟨41600000, 419, 10, RimeWider.Table.thirteen.map (· / 2), 63694471419921381120749314696, 63694471419921381120875605518, 16901744772690287557⟩
theorem link : Link row base 419 10000 RimeWider.Table.thirteen := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem fit : Fit base 18785154000000000000 := fit_of (by decide +kernel)
theorem low : orderOk row base 18785154000000000000 300 70 8 [
    ⟨7, 8, 8, 8, 289, [294, 299, 304, 309, 314, 319, 324, 330, 337, 348, 364, 385], 2265000000000000000⟩,
    ⟨8, 2, 1, 1, 280, [292, 316, 356], 822100000000000000⟩,
    ⟨9, 2, 1, 1, 268, [276, 300, 348], 346300000000000000⟩,
    ⟨10, 2, 1, 1, 256, [264, 284, 340], 163900000000000000⟩,
    ⟨11, 2, 1, 1, 248, [256, 276, 336], 85510000000000000⟩,
    ⟨12, 2, 1, 1, 240, [248, 268, 328], 48810000000000000⟩,
    ⟨13, 2, 1, 1, 232, [240, 260, 324], 30380000000000000⟩] 181 6104 51430000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
theorem high : orderOk row base 18785154000000000000 300 70 8 [
    ⟨7, 8, 8, 8, 287, [292, 297, 302, 307, 312, 318, 325, 335, 349, 366, 382, 396], 2265000000000000000⟩,
    ⟨8, 2, 1, 1, 280, [300, 336, 372], 822100000000000000⟩,
    ⟨9, 2, 1, 1, 268, [284, 320, 368], 346300000000000000⟩,
    ⟨10, 2, 1, 1, 256, [272, 308, 360], 163900000000000000⟩,
    ⟨11, 2, 1, 1, 248, [260, 296, 356], 85510000000000000⟩,
    ⟨12, 2, 1, 1, 240, [252, 288, 352], 48810000000000000⟩,
    ⟨13, 2, 1, 1, 232, [244, 280, 348], 30380000000000000⟩] 255 5966 140800000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
end Thirteen

namespace Seventeen
def row : Row := ramp 17 25 8 0 3 29849 1186 580856828 23069550 14840 5904 4184 33200000 427 10000 11 24253 50 10 RimeWider.Table.seventeen
def base : Base := ⟨33200000, 427, 10, RimeWider.Table.seventeen.map (· / 2), 64109267221525084849989599361, 64109267221525084850115890182, 21617223918715022004⟩
theorem link : Link row base 427 10000 RimeWider.Table.seventeen := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem fit : Fit base 18788504000000000000 := fit_of (by decide +kernel)
theorem low : orderOk row base 18788504000000000000 300 70 8 [
    ⟨9, 8, 8, 8, 255, [260, 265, 270, 275, 280, 285, 290, 295, 302, 314, 334, 361], 2178000000000000000⟩,
    ⟨10, 2, 1, 1, 248, [260, 284, 332], 1026000000000000000⟩,
    ⟨11, 2, 1, 1, 240, [248, 272, 328], 527000000000000000⟩,
    ⟨12, 2, 1, 1, 232, [240, 264, 320], 290800000000000000⟩,
    ⟨13, 2, 1, 1, 224, [232, 256, 316], 170700000000000000⟩,
    ⟨14, 2, 1, 1, 216, [224, 248, 312], 105800000000000000⟩,
    ⟨15, 2, 1, 1, 212, [220, 240, 308], 69080000000000000⟩,
    ⟨16, 2, 1, 1, 208, [216, 236, 304], 47410000000000000⟩,
    ⟨17, 2, 1, 1, 200, [208, 228, 300], 34190000000000000⟩] 181 6132 32840000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
theorem high : orderOk row base 18788504000000000000 300 70 8 [
    ⟨9, 8, 8, 8, 254, [259, 264, 269, 274, 279, 284, 290, 300, 315, 336, 357, 375], 2178000000000000000⟩,
    ⟨10, 2, 1, 1, 248, [268, 308, 352], 1026000000000000000⟩,
    ⟨11, 2, 1, 1, 240, [260, 300, 348], 527000000000000000⟩,
    ⟨12, 2, 1, 1, 232, [248, 288, 344], 290800000000000000⟩,
    ⟨13, 2, 1, 1, 224, [240, 280, 340], 170700000000000000⟩,
    ⟨14, 2, 1, 1, 220, [232, 272, 336], 105800000000000000⟩,
    ⟨15, 2, 1, 1, 212, [224, 264, 332], 69080000000000000⟩,
    ⟨16, 2, 1, 1, 208, [220, 260, 332], 47410000000000000⟩,
    ⟨17, 2, 1, 1, 200, [212, 252, 328], 34190000000000000⟩] 255 6008 80520000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
end Seventeen

namespace Drawn
def row : Row := ramp 17 25 8 30000 2 968439 38463 627030159 24903389 36602 13118 0 34500000 49 1000 11 24704 103 10 RimeWider.Table.drawn
def base : Base := ⟨34500000, 490, 10, RimeWider.Table.drawn.map (· / 2), 61937841327683103876438026500, 61937841327683103876564317322, 20843996313700529384⟩
theorem link : Link row base 49 1000 RimeWider.Table.drawn := ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩
theorem fit : Fit base 18795394000000000000 := fit_of (by decide +kernel)
theorem low : orderOk row base 18795394000000000000 300 70 8 [
    ⟨9, 8, 8, 8, 256, [261, 266, 271, 276, 281, 286, 291, 296, 303, 315, 335, 361], 1810000000000000000⟩,
    ⟨10, 2, 1, 1, 248, [260, 284, 332], 842400000000000000⟩,
    ⟨11, 2, 1, 1, 240, [248, 272, 328], 428400000000000000⟩,
    ⟨12, 2, 1, 1, 232, [240, 264, 324], 234400000000000000⟩,
    ⟨13, 2, 1, 1, 224, [232, 256, 320], 136800000000000000⟩,
    ⟨14, 2, 1, 1, 220, [228, 252, 316], 84520000000000000⟩,
    ⟨15, 2, 1, 1, 212, [220, 244, 312], 55230000000000000⟩,
    ⟨16, 2, 1, 1, 208, [216, 236, 308], 38110000000000000⟩,
    ⟨17, 2, 1, 1, 200, [208, 228, 304], 27770000000000000⟩] 181 6190 22780000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
theorem high : orderOk row base 18795394000000000000 300 70 8 [
    ⟨9, 8, 8, 8, 255, [260, 265, 270, 275, 280, 285, 292, 304, 321, 342, 361, 376], 1810000000000000000⟩,
    ⟨10, 2, 1, 1, 252, [272, 312, 352], 842400000000000000⟩,
    ⟨11, 2, 1, 1, 244, [264, 308, 352], 428400000000000000⟩,
    ⟨12, 2, 1, 1, 232, [248, 292, 344], 234400000000000000⟩,
    ⟨13, 2, 1, 1, 228, [244, 288, 344], 136800000000000000⟩,
    ⟨14, 2, 1, 1, 220, [236, 280, 340], 84520000000000000⟩,
    ⟨15, 2, 1, 1, 212, [224, 268, 336], 55230000000000000⟩,
    ⟨16, 2, 1, 1, 208, [220, 260, 332], 38110000000000000⟩,
    ⟨17, 2, 1, 1, 200, [212, 252, 328], 27770000000000000⟩] 255 6066 55900000000000000000 = true :=
  order_of (by decide +kernel) (by simp only [List.forall_mem_cons]; and_intros <;> decide +kernel) (by decide +kernel)
end Drawn

theorem released : Released := by
  intro x hx
  simp only [nine, printed, List.take, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rate_near Four.link Four.fit (by decide +kernel) (by decide +kernel) (by decide), fun A o hA hc => List.forall_mem_cons.2
      ⟨order Four.link Four.fit Four.low hA hc, List.forall_mem_singleton.2 (order Four.link Four.fit Four.high hA hc)⟩⟩
  · exact ⟨_, rate_near Nine.link Nine.fit (by decide +kernel) (by decide +kernel) (by decide), fun A o hA hc => List.forall_mem_cons.2
      ⟨order Nine.link Nine.fit Nine.low hA hc, List.forall_mem_singleton.2 (order Nine.link Nine.fit Nine.high hA hc)⟩⟩
  · exact ⟨_, rate_near Thirteen.link Thirteen.fit (by decide +kernel) (by decide +kernel) (by decide), fun A o hA hc => List.forall_mem_cons.2
      ⟨order Thirteen.link Thirteen.fit Thirteen.low hA hc, List.forall_mem_singleton.2 (order Thirteen.link Thirteen.fit Thirteen.high hA hc)⟩⟩
  · exact ⟨_, rate_near Seventeen.link Seventeen.fit (by decide +kernel) (by decide +kernel) (by decide), fun A o hA hc => List.forall_mem_cons.2
      ⟨order Seventeen.link Seventeen.fit Seventeen.low hA hc, List.forall_mem_singleton.2 (order Seventeen.link Seventeen.fit Seventeen.high hA hc)⟩⟩
  · exact ⟨_, rate_near Drawn.link Drawn.fit (by decide +kernel) (by decide +kernel) (by decide), fun A o hA hc => List.forall_mem_cons.2
      ⟨order Drawn.link Drawn.fit Drawn.low hA hc, List.forall_mem_singleton.2 (order Drawn.link Drawn.fit Drawn.high hA hc)⟩⟩
end Refine.RampCore.Proof
