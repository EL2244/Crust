import Rust.Std.Types
/-! # A shared slice from a vector -/
open Aeneas Aeneas.Std Result
/-- Arc<[T]>::from(Vec<T>) holds the items of the vector. -/
def alloc.sync.ArcSlice.Insts.CoreConvertFromVec.from {T A : Type} (_ : core.alloc.AllocatorClone A)
    (v : alloc.vec.Vec T) : Result (alloc.sync.Arc (Slice T)) := ok ⟨alloc.vec.Vec.deref v⟩
