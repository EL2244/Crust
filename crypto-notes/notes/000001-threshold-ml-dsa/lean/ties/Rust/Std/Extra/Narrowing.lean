import Aeneas
/-! # try_from between unsigned words -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64 : U64) :
    Result (core.result.Result Usize core.num.error.TryFromIntError) := core.num.tryFromUScalar .Usize u64
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (usize : Usize) :
    Result (core.result.Result U64 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U64 usize
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64 : U64) :
    Result (core.result.Result U32 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U32 u64
def U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64 : U64) :
    Result (core.result.Result U16 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U16 u64
def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64 : U64) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U8 u64
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (usize : Usize) :
    Result (core.result.Result U16 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U16 usize
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (u128 : U128) :
    Result (core.result.Result U64 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U64 u128
def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (u32 : U32) :
    Result (core.result.Result U16 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U16 u32
def U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from (u32 : U32) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U8 u32
def U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from (u16 : U16) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U8 u16
