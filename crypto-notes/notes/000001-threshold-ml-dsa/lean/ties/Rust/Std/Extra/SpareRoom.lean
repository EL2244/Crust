import Aeneas
/-! # The room past the end of a vector -/
/-- The room that Vec::spare_capacity_mut lends. A list does not fix the capacity of its buffer, so the room has no length or item that code may read. -/
structure Rust.SpareRoom (T : Type) where
