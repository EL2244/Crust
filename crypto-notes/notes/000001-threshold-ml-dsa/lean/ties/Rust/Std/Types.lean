import Aeneas
/-! # Models of the Rust types that Aeneas's library lacks

Each definition stands for a type or trait of Rust's standard library, or of the crates zeroize, subtle and rand_core,
under the name that Aeneas gives it. The models are trusted: no theorem ties them to Rust, and test/run.sh runs them
beside Rust on seeded inputs. They give values alone, so nothing follows on time, on addresses, or on what memory holds
after a drop. Allocation succeeds. An iterator is the list of the items that it has not yet given. -/
open Aeneas Aeneas.Std
set_option linter.dupNamespace false

/-- core::array::IntoIter: the items of the array that are left. -/
structure core.array.iter.IntoIter (T : Type) (N : Usize) where
  items : List T

/-- core::slice::Windows: the windows that are left. -/
structure core.slice.iter.Windows (T : Type) where
  items : List (Slice T)

/-- core::slice::Chunks: the chunks that are left. -/
structure core.slice.iter.Chunks (T : Type) where
  items : List (Slice T)

/-- zeroize::DefaultIsZeroes: a type whose default value is its cleared value. -/
structure zeroize.DefaultIsZeroes (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self

/-- zeroize::Zeroize. -/
structure zeroize.Zeroize (Self : Type) where
  zeroize : Self → Result Self

/-- zeroize::Zeroizing: the value that it holds. The clearing at its drop is seen by no live value. -/
structure zeroize.Zeroizing (Z : Type) where
  val : Z

/-! ## Maps, shared pointers, time, and the crates subtle and rand_core -/
/-- core::iter::Filter. -/
structure core.iter.adapters.filter.Filter (I P : Type) where (iter : I) (pred : P)
/-- core::borrow::Borrow. -/
structure core.borrow.Borrow (Self Borrowed : Type) where
  borrow : Self → Result Borrowed
/-- core::alloc::AllocatorClone. -/
structure core.alloc.AllocatorClone (Self : Type) where
  cloneCloneInst : core.clone.Clone Self
/-- BTreeMap: its entries. The type does not hold their order, so a theorem on a map carries that keys rise. -/
structure alloc.collections.btree.map.BTreeMap (K V A : Type) where
  items : List (K × V)
/-- btree_map::Iter: the entries that are left. -/
structure alloc.collections.btree.map.Iter (K V : Type) where
  items : List (K × V)
/-- btree_map::Entry: a key, with its value if the map holds one. -/
structure alloc.collections.btree.map.entry.Entry (K V A : Type) where (key : K) (value : Option V)
/-- The two halves of Rust's Entry. The model of Entry above needs neither. -/
structure alloc.collections.btree.map.entry.OccupiedEntry (K V A : Type) where
structure alloc.collections.btree.map.entry.VacantEntry (K V A : Type) where
/-- Arc: the value that it points to. -/
structure alloc.sync.Arc (T : Type) where
  val : T
/-- Duration: a count of nanoseconds, whose whole seconds fit 64 bits. -/
structure core.time.Duration where
  nanos : Nat
  fits : nanos < 2 ^ 64 * 10 ^ 9
/-- subtle::Choice: a byte. The model of conditional_assign agrees with Rust at 0 and 1 alone. -/
structure subtle.Choice where
  val : U8
/-- subtle::ConstantTimeEq. -/
structure subtle.ConstantTimeEq (Self : Type) where
  ct_eq : Self → Self → Result subtle.Choice
/-- rand_core::CryptoRngCore: a generator is read as the finite list of bytes that it will give. These bytes depend on
nothing else, such as time or the lengths of the calls. -/
structure rand_core.CryptoRngCore (Self : Type) where
  tape : Self → List U8
/-- core::iter::FilterMap. -/
structure core.iter.adapters.filter_map.FilterMap (I F : Type) where (iter : I) (f : F)
/-- MaybeUninit: a place that holds no value that code may read. -/
structure core.mem.maybe_uninit.MaybeUninit (T : Type) where
