import Aeneas
/-! Each integer type's method is the generic definition that TCB/Lib/IntMethods describes. -/
open Aeneas Aeneas.Std

namespace Lib

theorem wrapping_add_names :
    core.num.U8.wrapping_add = @UScalar.wrapping_add .U8 ∧
    core.num.U16.wrapping_add = @UScalar.wrapping_add .U16 ∧
    core.num.U32.wrapping_add = @UScalar.wrapping_add .U32 ∧
    core.num.U64.wrapping_add = @UScalar.wrapping_add .U64 ∧
    core.num.U128.wrapping_add = @UScalar.wrapping_add .U128 ∧
    core.num.Usize.wrapping_add = @UScalar.wrapping_add .Usize ∧
    core.num.I8.wrapping_add = @IScalar.wrapping_add .I8 ∧
    core.num.I16.wrapping_add = @IScalar.wrapping_add .I16 ∧
    core.num.I32.wrapping_add = @IScalar.wrapping_add .I32 ∧
    core.num.I64.wrapping_add = @IScalar.wrapping_add .I64 ∧
    core.num.I128.wrapping_add = @IScalar.wrapping_add .I128 ∧
    core.num.Isize.wrapping_add = @IScalar.wrapping_add .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wrapping_sub_names :
    core.num.U8.wrapping_sub = @UScalar.wrapping_sub .U8 ∧
    core.num.U16.wrapping_sub = @UScalar.wrapping_sub .U16 ∧
    core.num.U32.wrapping_sub = @UScalar.wrapping_sub .U32 ∧
    core.num.U64.wrapping_sub = @UScalar.wrapping_sub .U64 ∧
    core.num.U128.wrapping_sub = @UScalar.wrapping_sub .U128 ∧
    core.num.Usize.wrapping_sub = @UScalar.wrapping_sub .Usize ∧
    core.num.I8.wrapping_sub = @IScalar.wrapping_sub .I8 ∧
    core.num.I16.wrapping_sub = @IScalar.wrapping_sub .I16 ∧
    core.num.I32.wrapping_sub = @IScalar.wrapping_sub .I32 ∧
    core.num.I64.wrapping_sub = @IScalar.wrapping_sub .I64 ∧
    core.num.I128.wrapping_sub = @IScalar.wrapping_sub .I128 ∧
    core.num.Isize.wrapping_sub = @IScalar.wrapping_sub .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wrapping_mul_names :
    core.num.U8.wrapping_mul = @UScalar.wrapping_mul .U8 ∧
    core.num.U16.wrapping_mul = @UScalar.wrapping_mul .U16 ∧
    core.num.U32.wrapping_mul = @UScalar.wrapping_mul .U32 ∧
    core.num.U64.wrapping_mul = @UScalar.wrapping_mul .U64 ∧
    core.num.U128.wrapping_mul = @UScalar.wrapping_mul .U128 ∧
    core.num.Usize.wrapping_mul = @UScalar.wrapping_mul .Usize ∧
    core.num.I8.wrapping_mul = @IScalar.wrapping_mul .I8 ∧
    core.num.I16.wrapping_mul = @IScalar.wrapping_mul .I16 ∧
    core.num.I32.wrapping_mul = @IScalar.wrapping_mul .I32 ∧
    core.num.I64.wrapping_mul = @IScalar.wrapping_mul .I64 ∧
    core.num.I128.wrapping_mul = @IScalar.wrapping_mul .I128 ∧
    core.num.Isize.wrapping_mul = @IScalar.wrapping_mul .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wrapping_shl_names :
    core.num.U8.wrapping_shl = @UScalar.wrapping_shl .U8 ∧
    core.num.U16.wrapping_shl = @UScalar.wrapping_shl .U16 ∧
    core.num.U32.wrapping_shl = @UScalar.wrapping_shl .U32 ∧
    core.num.U64.wrapping_shl = @UScalar.wrapping_shl .U64 ∧
    core.num.U128.wrapping_shl = @UScalar.wrapping_shl .U128 ∧
    core.num.Usize.wrapping_shl = @UScalar.wrapping_shl .Usize ∧
    core.num.I8.wrapping_shl = @IScalar.wrapping_shl .I8 ∧
    core.num.I16.wrapping_shl = @IScalar.wrapping_shl .I16 ∧
    core.num.I32.wrapping_shl = @IScalar.wrapping_shl .I32 ∧
    core.num.I64.wrapping_shl = @IScalar.wrapping_shl .I64 ∧
    core.num.I128.wrapping_shl = @IScalar.wrapping_shl .I128 ∧
    core.num.Isize.wrapping_shl = @IScalar.wrapping_shl .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wrapping_shr_names :
    core.num.U8.wrapping_shr = @UScalar.wrapping_shr .U8 ∧
    core.num.U16.wrapping_shr = @UScalar.wrapping_shr .U16 ∧
    core.num.U32.wrapping_shr = @UScalar.wrapping_shr .U32 ∧
    core.num.U64.wrapping_shr = @UScalar.wrapping_shr .U64 ∧
    core.num.U128.wrapping_shr = @UScalar.wrapping_shr .U128 ∧
    core.num.Usize.wrapping_shr = @UScalar.wrapping_shr .Usize ∧
    core.num.I8.wrapping_shr = @IScalar.wrapping_shr .I8 ∧
    core.num.I16.wrapping_shr = @IScalar.wrapping_shr .I16 ∧
    core.num.I32.wrapping_shr = @IScalar.wrapping_shr .I32 ∧
    core.num.I64.wrapping_shr = @IScalar.wrapping_shr .I64 ∧
    core.num.I128.wrapping_shr = @IScalar.wrapping_shr .I128 ∧
    core.num.Isize.wrapping_shr = @IScalar.wrapping_shr .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rotate_left_names :
    core.num.U8.rotate_left = @UScalar.rotate_left .U8 ∧
    core.num.U16.rotate_left = @UScalar.rotate_left .U16 ∧
    core.num.U32.rotate_left = @UScalar.rotate_left .U32 ∧
    core.num.U64.rotate_left = @UScalar.rotate_left .U64 ∧
    core.num.U128.rotate_left = @UScalar.rotate_left .U128 ∧
    core.num.Usize.rotate_left = @UScalar.rotate_left .Usize ∧
    core.num.I8.rotate_left = @IScalar.rotate_left .I8 ∧
    core.num.I16.rotate_left = @IScalar.rotate_left .I16 ∧
    core.num.I32.rotate_left = @IScalar.rotate_left .I32 ∧
    core.num.I64.rotate_left = @IScalar.rotate_left .I64 ∧
    core.num.I128.rotate_left = @IScalar.rotate_left .I128 ∧
    core.num.Isize.rotate_left = @IScalar.rotate_left .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rotate_right_names :
    core.num.U8.rotate_right = @UScalar.rotate_right .U8 ∧
    core.num.U16.rotate_right = @UScalar.rotate_right .U16 ∧
    core.num.U32.rotate_right = @UScalar.rotate_right .U32 ∧
    core.num.U64.rotate_right = @UScalar.rotate_right .U64 ∧
    core.num.U128.rotate_right = @UScalar.rotate_right .U128 ∧
    core.num.Usize.rotate_right = @UScalar.rotate_right .Usize ∧
    core.num.I8.rotate_right = @IScalar.rotate_right .I8 ∧
    core.num.I16.rotate_right = @IScalar.rotate_right .I16 ∧
    core.num.I32.rotate_right = @IScalar.rotate_right .I32 ∧
    core.num.I64.rotate_right = @IScalar.rotate_right .I64 ∧
    core.num.I128.rotate_right = @IScalar.rotate_right .I128 ∧
    core.num.Isize.rotate_right = @IScalar.rotate_right .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem saturating_add_names :
    core.num.U8.saturating_add = @UScalar.saturating_add .U8 ∧
    core.num.U16.saturating_add = @UScalar.saturating_add .U16 ∧
    core.num.U32.saturating_add = @UScalar.saturating_add .U32 ∧
    core.num.U64.saturating_add = @UScalar.saturating_add .U64 ∧
    core.num.U128.saturating_add = @UScalar.saturating_add .U128 ∧
    core.num.Usize.saturating_add = @UScalar.saturating_add .Usize ∧
    core.num.I8.saturating_add = @IScalar.saturating_add .I8 ∧
    core.num.I16.saturating_add = @IScalar.saturating_add .I16 ∧
    core.num.I32.saturating_add = @IScalar.saturating_add .I32 ∧
    core.num.I64.saturating_add = @IScalar.saturating_add .I64 ∧
    core.num.I128.saturating_add = @IScalar.saturating_add .I128 ∧
    core.num.Isize.saturating_add = @IScalar.saturating_add .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem saturating_sub_names :
    core.num.U8.saturating_sub = @UScalar.saturating_sub .U8 ∧
    core.num.U16.saturating_sub = @UScalar.saturating_sub .U16 ∧
    core.num.U32.saturating_sub = @UScalar.saturating_sub .U32 ∧
    core.num.U64.saturating_sub = @UScalar.saturating_sub .U64 ∧
    core.num.U128.saturating_sub = @UScalar.saturating_sub .U128 ∧
    core.num.Usize.saturating_sub = @UScalar.saturating_sub .Usize ∧
    core.num.I8.saturating_sub = @IScalar.saturating_sub .I8 ∧
    core.num.I16.saturating_sub = @IScalar.saturating_sub .I16 ∧
    core.num.I32.saturating_sub = @IScalar.saturating_sub .I32 ∧
    core.num.I64.saturating_sub = @IScalar.saturating_sub .I64 ∧
    core.num.I128.saturating_sub = @IScalar.saturating_sub .I128 ∧
    core.num.Isize.saturating_sub = @IScalar.saturating_sub .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem overflowing_add_names :
    core.num.U8.overflowing_add = @UScalar.overflowing_add .U8 ∧
    core.num.U16.overflowing_add = @UScalar.overflowing_add .U16 ∧
    core.num.U32.overflowing_add = @UScalar.overflowing_add .U32 ∧
    core.num.U64.overflowing_add = @UScalar.overflowing_add .U64 ∧
    core.num.U128.overflowing_add = @UScalar.overflowing_add .U128 ∧
    core.num.Usize.overflowing_add = @UScalar.overflowing_add .Usize ∧
    core.num.I8.overflowing_add = @IScalar.overflowing_add .I8 ∧
    core.num.I16.overflowing_add = @IScalar.overflowing_add .I16 ∧
    core.num.I32.overflowing_add = @IScalar.overflowing_add .I32 ∧
    core.num.I64.overflowing_add = @IScalar.overflowing_add .I64 ∧
    core.num.I128.overflowing_add = @IScalar.overflowing_add .I128 ∧
    core.num.Isize.overflowing_add = @IScalar.overflowing_add .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem overflowing_sub_names :
    core.num.U8.overflowing_sub = @UScalar.overflowing_sub .U8 ∧
    core.num.U16.overflowing_sub = @UScalar.overflowing_sub .U16 ∧
    core.num.U32.overflowing_sub = @UScalar.overflowing_sub .U32 ∧
    core.num.U64.overflowing_sub = @UScalar.overflowing_sub .U64 ∧
    core.num.U128.overflowing_sub = @UScalar.overflowing_sub .U128 ∧
    core.num.Usize.overflowing_sub = @UScalar.overflowing_sub .Usize ∧
    core.num.I8.overflowing_sub = @IScalar.overflowing_sub .I8 ∧
    core.num.I16.overflowing_sub = @IScalar.overflowing_sub .I16 ∧
    core.num.I32.overflowing_sub = @IScalar.overflowing_sub .I32 ∧
    core.num.I64.overflowing_sub = @IScalar.overflowing_sub .I64 ∧
    core.num.I128.overflowing_sub = @IScalar.overflowing_sub .I128 ∧
    core.num.Isize.overflowing_sub = @IScalar.overflowing_sub .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem overflowing_mul_names :
    core.num.U8.overflowing_mul = @UScalar.overflowing_mul .U8 ∧
    core.num.U16.overflowing_mul = @UScalar.overflowing_mul .U16 ∧
    core.num.U32.overflowing_mul = @UScalar.overflowing_mul .U32 ∧
    core.num.U64.overflowing_mul = @UScalar.overflowing_mul .U64 ∧
    core.num.U128.overflowing_mul = @UScalar.overflowing_mul .U128 ∧
    core.num.Usize.overflowing_mul = @UScalar.overflowing_mul .Usize ∧
    core.num.I8.overflowing_mul = @IScalar.overflowing_mul .I8 ∧
    core.num.I16.overflowing_mul = @IScalar.overflowing_mul .I16 ∧
    core.num.I32.overflowing_mul = @IScalar.overflowing_mul .I32 ∧
    core.num.I64.overflowing_mul = @IScalar.overflowing_mul .I64 ∧
    core.num.I128.overflowing_mul = @IScalar.overflowing_mul .I128 ∧
    core.num.Isize.overflowing_mul = @IScalar.overflowing_mul .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checked_add_names :
    U8.checked_add = @core.num.checked_add_UScalar .U8 ∧
    U16.checked_add = @core.num.checked_add_UScalar .U16 ∧
    U32.checked_add = @core.num.checked_add_UScalar .U32 ∧
    U64.checked_add = @core.num.checked_add_UScalar .U64 ∧
    U128.checked_add = @core.num.checked_add_UScalar .U128 ∧
    Usize.checked_add = @core.num.checked_add_UScalar .Usize ∧
    I8.checked_add = @core.num.checked_add_IScalar .I8 ∧
    I16.checked_add = @core.num.checked_add_IScalar .I16 ∧
    I32.checked_add = @core.num.checked_add_IScalar .I32 ∧
    I64.checked_add = @core.num.checked_add_IScalar .I64 ∧
    I128.checked_add = @core.num.checked_add_IScalar .I128 ∧
    Isize.checked_add = @core.num.checked_add_IScalar .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checked_sub_names :
    U8.checked_sub = @core.num.checked_sub_UScalar .U8 ∧
    U16.checked_sub = @core.num.checked_sub_UScalar .U16 ∧
    U32.checked_sub = @core.num.checked_sub_UScalar .U32 ∧
    U64.checked_sub = @core.num.checked_sub_UScalar .U64 ∧
    U128.checked_sub = @core.num.checked_sub_UScalar .U128 ∧
    Usize.checked_sub = @core.num.checked_sub_UScalar .Usize ∧
    I8.checked_sub = @core.num.checked_sub_IScalar .I8 ∧
    I16.checked_sub = @core.num.checked_sub_IScalar .I16 ∧
    I32.checked_sub = @core.num.checked_sub_IScalar .I32 ∧
    I64.checked_sub = @core.num.checked_sub_IScalar .I64 ∧
    I128.checked_sub = @core.num.checked_sub_IScalar .I128 ∧
    Isize.checked_sub = @core.num.checked_sub_IScalar .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checked_mul_names :
    U8.checked_mul = @core.num.checked_mul_UScalar .U8 ∧
    U16.checked_mul = @core.num.checked_mul_UScalar .U16 ∧
    U32.checked_mul = @core.num.checked_mul_UScalar .U32 ∧
    U64.checked_mul = @core.num.checked_mul_UScalar .U64 ∧
    U128.checked_mul = @core.num.checked_mul_UScalar .U128 ∧
    Usize.checked_mul = @core.num.checked_mul_UScalar .Usize ∧
    I8.checked_mul = @core.num.checked_mul_IScalar .I8 ∧
    I16.checked_mul = @core.num.checked_mul_IScalar .I16 ∧
    I32.checked_mul = @core.num.checked_mul_IScalar .I32 ∧
    I64.checked_mul = @core.num.checked_mul_IScalar .I64 ∧
    I128.checked_mul = @core.num.checked_mul_IScalar .I128 ∧
    Isize.checked_mul = @core.num.checked_mul_IScalar .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checked_div_names :
    U8.checked_div = @core.num.checked_div_UScalar .U8 ∧
    U16.checked_div = @core.num.checked_div_UScalar .U16 ∧
    U32.checked_div = @core.num.checked_div_UScalar .U32 ∧
    U64.checked_div = @core.num.checked_div_UScalar .U64 ∧
    U128.checked_div = @core.num.checked_div_UScalar .U128 ∧
    Usize.checked_div = @core.num.checked_div_UScalar .Usize ∧
    I8.checked_div = @core.num.checked_div_IScalar .I8 ∧
    I16.checked_div = @core.num.checked_div_IScalar .I16 ∧
    I32.checked_div = @core.num.checked_div_IScalar .I32 ∧
    I64.checked_div = @core.num.checked_div_IScalar .I64 ∧
    I128.checked_div = @core.num.checked_div_IScalar .I128 ∧
    Isize.checked_div = @core.num.checked_div_IScalar .Isize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem checked_rem_names :
    U8.checked_rem = @core.num.checked_rem_UScalar .U8 ∧
    U16.checked_rem = @core.num.checked_rem_UScalar .U16 ∧
    U32.checked_rem = @core.num.checked_rem_UScalar .U32 ∧
    U64.checked_rem = @core.num.checked_rem_UScalar .U64 ∧
    U128.checked_rem = @core.num.checked_rem_UScalar .U128 ∧
    Usize.checked_rem = @core.num.checked_rem_UScalar .Usize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem is_multiple_of_names :
    core.num.U8.is_multiple_of = @UScalar.is_multiple_of .U8 ∧
    core.num.U16.is_multiple_of = @UScalar.is_multiple_of .U16 ∧
    core.num.U32.is_multiple_of = @UScalar.is_multiple_of .U32 ∧
    core.num.U64.is_multiple_of = @UScalar.is_multiple_of .U64 ∧
    core.num.U128.is_multiple_of = @UScalar.is_multiple_of .U128 ∧
    core.num.Usize.is_multiple_of = @UScalar.is_multiple_of .Usize :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Lib
