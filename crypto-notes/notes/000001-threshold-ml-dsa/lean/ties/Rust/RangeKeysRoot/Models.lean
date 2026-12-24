import Rust.RangeKeys.Funs
import Rust.NilasRoot.Funs
/-! The calls that leave nilas-root are those of nilas, which the class of range-keys holds. -/
/-- The approver reaches nilas-root on the outside calls of range-keys. -/
@[reducible] instance range_keys.toNilasRoot [X : range_keys.Ext] : nilas_root.Ext := { toExt := X.toExt }
