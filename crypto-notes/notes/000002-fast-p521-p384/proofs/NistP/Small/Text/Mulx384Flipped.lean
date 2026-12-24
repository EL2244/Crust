import NistP.Small.Text.Mulx384Laws
/-! # Keys with other stamps -/
namespace NistP.Small.Text.Mulx384
open Isa Seam.Mulx384
set_option maxRecDepth 100000
set_option Elab.async false

/-- The key of call n has the stamp of the curve with bit n flipped. -/
written flipped : Edge.Program := files 0 ((caller (dump 2) (head 2) ((List.range 64).map (4, ·)) "own" s!"head[{stampAt}] ^ (uint64_t)1 << n").replace "if (a >= 4) if (in[63] & 255) field = ((const curve *)&c)->stamp;" "")
/-- STATUS: verify_prepared refuses a key whose stamp differs from that of the curve in any one bit. -/
theorem refused_flipped : ∀ n ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], SmallBase.Words.Acts flipped (entry (dump 2) 4 n) fun x y => y = (untouched (dump 2) 4).eval ⟨fun _ _ => [], fun _ _ => True⟩ x :=
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_cons (refuses' (by kernel_decide) (by walks [[[]]] (fun _ => ()))) <|
  Kernel.all_nil

end NistP.Small.Text.Mulx384
