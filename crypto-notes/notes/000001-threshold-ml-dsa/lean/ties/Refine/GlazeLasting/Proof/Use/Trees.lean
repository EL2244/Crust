import Refine.GlazeLasting.Statement.Grown
import Refine.GlazeLasting.Proof.Use.Code
/-! # The laws of trees and columns as steps -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical

section
variable [L : Laws]
@[step] theorem names_spec : type_of% (@Laws.names L) := @Laws.names L
@[step] theorem session_spec : type_of% (@Laws.session L) := @Laws.session L
@[step] theorem setup_spec : type_of% (@Laws.setup L) := @Laws.setup L
@[step] theorem putRows_spec : type_of% (@Laws.putRows L) := @Laws.putRows L
@[step] theorem putCover_spec : type_of% (@Laws.putCover L) := @Laws.putCover L
@[step] theorem takeRows_spec : type_of% (@Laws.takeRows L) := @Laws.takeRows L
@[step] theorem takeCover_spec : type_of% (@Laws.takeCover L) := @Laws.takeCover L
@[step] theorem expected_spec : type_of% (@Laws.expected L) := @Laws.expected L
@[step] theorem hash_spec : type_of% (@Laws.hash L) := @Laws.hash L
@[step] theorem differ_spec : type_of% (@Laws.differ L) := @Laws.differ L
end
section
variable {O : Fns} [L : Expands O]
@[step] theorem drawn_spec : type_of% (@Expands.drawn O L) := @Expands.drawn O L
@[step] theorem keyed_spec : type_of% (@Expands.keyed O L) := @Expands.keyed O L
end
section
variable {O : Grown} [L : Grows O]
theorem size_use (O : Grown) [L : Grows O] : type_of% (@Grows.size O L) := @Grows.size O L
@[step] theorem grow_use : type_of% (@Grows.grow O L) := @Grows.grow O L
@[step] theorem puncture_use : type_of% (@Grows.puncture O L) := @Grows.puncture O L
@[step] theorem leaves_use : type_of% (@Grows.leaves O L) := @Grows.leaves O L
@[step] theorem turned_use : type_of% (@Grows.turned O L) := @Grows.turned O L
end

@[simp] theorem putRows_tags (F : Fresh) (a R) : (F.putRows a R).1.tags = F.tags := rfl
@[simp] theorem putCover_tags (F : Fresh) (a t) : (F.putCover a t).1.tags = F.tags := rfl
theorem putRows_values (F : Fresh) {a R} (h : a + R.length ≤ F.values.length) : (F.putRows a R).1.values.length = F.values.length := by
  simp [Fresh.putRows]; omega
@[simp] theorem putRows_sent (F : Fresh) (a R) : (F.putRows a R).2.length = 31 * R.length := by
  simp [Fresh.putRows, List.length_flatMap, mul_comm]
@[simp] theorem putCover_values (F : Fresh) (a t) : (F.putCover a t).1.values.length = F.values.length := by simp [Fresh.putCover]
@[simp] theorem putCover_sent (F : Fresh) (a t) : (F.putCover a t).2.length = 9 := by simp [Fresh.putCover]
@[simp] theorem takeRows_length (V : Verifier) (K a d) : (V.takeRows K a d).length = K.length := by simp [Verifier.takeRows]
@[simp] theorem takeCover_length (V : Verifier) (K a d) : (V.takeCover K a d).length = K.length := by simp [Verifier.takeCover]
@[simp] theorem sums_length (x p v t) : (sums x p v t).length = 64 := by simp [sums, Glaze.digest, Mldsa.read]
end Refine.GlazeLasting.Trees
