import TfCore.Matrix

/-- A cell stands for nothing: its value is that of the closure at each call. -/
structure std.sync.once_lock.OnceLock (T : Type) where
