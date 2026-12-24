import Rust.Gen.Types

/-!
# What the translation leaves outside

Models of three functions of Rust's library and of the crate's barriers, marks and wipes, and the class
`Outside` of what is unknown: the routines, the processor, addresses and the random source. The claims
hold for every instance whose routines meet their contracts.
-/

open Aeneas Aeneas.Std Result fastfrodo fastfrodo.kernels.frodo

/-! ## Rust's library -/

def alloc.vec.Vec.as_slice {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result (Slice T) := ok v.slice

def alloc.vec.Vec.as_mut_slice {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Slice T × (Slice T → alloc.vec.Vec T)) := ok (v.slice, fun s => ⟨s⟩)

/-- Whole arrays of `N` entries, and the rest. -/
def core.slice.Slice.as_chunks {T : Type} (N : Usize) (s : Slice T) : Result (Slice (Array T N) × Slice T) :=
  if N.val = 0 then fail .panic else
  let count := s.val.length / N.val
  ok (.from (List.ofFn fun i : Fin count => .from ((s.val.drop (i * N.val)).take N.val) (by
        have : (i.val + 1) * N.val ≤ s.val.length :=
          (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self ..)
        rw [List.length_take, List.length_drop]; rw [Nat.add_mul] at this; omega))
      (by have := Nat.div_le_self s.val.length N.val; simp only [List.length_ofFn]; scalar_tac),
    .from (s.val.drop (count * N.val)) (by simp only [List.length_drop]; scalar_tac))

/-! ## Guards, barriers and marks, which change no value; wipes -/

def cpu.DitGuard.new : Result cpu.DitGuard := ok ()
def secret.Operation.begin : Result secret.Operation := ok ()
def frodo.kernel.SteadyMultiply.begin : Result frodo.kernel.SteadyMultiply := ok ()
def ct.barrier.value_barrier_u64 (x : U64) : Result U64 := ok x
def ct.barrier.fenced_u64 (x : U64) : Result U64 := ok x
def ct.audit.declassify_word (x : U64) : Result U64 := ok x
def ct.audit.declassify (_ : Slice U8) : Result Unit := ok ()
def secret.wipe_bytes (s : Slice U8) : Result (Slice U8) :=
  ok (.from (s.val.map fun _ => 0#u8) (by simp only [List.length_map]; scalar_tac))

/-! ## Reads of the random source -/

/-- A computation that may read the random source. The state is the number of reads so far. -/
abbrev Drawing := StateT Nat Result

/-- A function that is called once and may read the source. -/
structure Drawing.FnOnce (Self Args Output : Type) where
  call_once : Self → Args → Drawing Output

/-! ## Unknown -/

class Outside where
  /-- The variants chosen for the processor. -/
  form : Form
  permutation : keccak.Keccak
  address : Slice U8 → Usize
  /-- Whether the read number `n` of the random source succeeds, and the bytes that it leaves. -/
  read : Nat → Bool
  drawn : Nat → Nat → U8
  sample : Slice U8 → Array U8 24#usize → Result (Slice U8)
  aes_as : Runs AesForm → Slice U8 → Slice U8 → Array U8 176#usize → Slice U8 → Slice U8 →
    Usize → Usize → Usize → Result (Slice U8 × Slice U8 × Slice U8)
  aes_sa : Runs AesForm → Slice U8 → Slice U8 → Array U8 176#usize → Slice U8 → Slice U8 →
    Usize → Usize → Usize → Result (Slice U8 × Slice U8 × Slice U8)
  sponge2 : Runs Sponge2 → Array U64 50#usize → Slice U8 → Slice U8 → Usize → Usize → Usize →
    Result (Array U64 50#usize × Slice U8)
  shake_rows : Runs ShakeRows → Slice U8 → Array U8 16#usize → Usize → Usize → Usize →
    Result (Slice U8)
  rows_as : Runs RowsForm → Slice U8 → Slice U8 → Slice U8 → Usize → Usize → Usize →
    Result (Slice U8)
  rows_sa : Runs RowsForm → Slice U8 → Slice U8 → Usize → Slice U8 → Usize → Usize →
    Result (Slice U8)
  prepare : Runs Layout → Slice U8 → Slice U8 → Array U8 176#usize → Usize → Bool →
    Result (Slice U8)
  sa_tile : Runs Layout → Slice U8 → Slice U8 → Array U8 176#usize → Usize → Usize →
    Slice U64 → Result (Slice U8 × Slice U8 × Slice U64)
  as_tile : Runs Layout → Slice U8 → Slice U8 → Array U8 176#usize → Usize → Usize →
    Slice U64 → Result (Slice U8 × Slice U64)
  table_rows_as : Runs Layout → Slice U8 → Slice U8 → Usize → Slice U8 → Usize →
    Result (Slice U8)
  table_rows_sa : Runs Layout → Slice U8 → Slice U8 → Usize → Slice U8 → Usize → Usize →
    Usize → Result (Slice U8)
  squeeze_rows : Runs Squeeze → Slice U8 → Usize → Slice U64 → Usize → Result (Slice U8)
  kernel_permute : keccak.Keccak → Array U64 25#usize → Result (Array U64 25#usize)
  kernel_permute_pair : keccak.Keccak → Array U64 50#usize → Result (Array U64 50#usize)

variable [o : Outside]

def frodo.kernel.detect : Result Form := ok o.form
def sha3.keccak_detect : Result sha3.Perm := ok (.Kernel o.permutation)
def frodo.buf.address (s : Slice U8) : Result Usize := ok (o.address s)
def rng.fill (s : Slice U8) : Drawing (core.result.Result Unit error.OpaqueError × Slice U8) := fun n =>
  ok ((if o.read n then .Ok () else .Err (),
    .from ((List.range s.val.length).map (o.drawn n)) (by simp only [List.length_map, List.length_range]; scalar_tac)),
    n + 1)
def frodo.kernel.sample := o.sample
def frodo.kernel.aes_as := o.aes_as
def frodo.kernel.aes_sa := o.aes_sa
def frodo.kernel.sponge2 := o.sponge2
def frodo.kernel.shake_rows := o.shake_rows
def frodo.kernel.rows_as := o.rows_as
def frodo.kernel.rows_sa := o.rows_sa
def frodo.kernel.prepare := o.prepare
def frodo.kernel.sa_tile := o.sa_tile
def frodo.kernel.as_tile := o.as_tile
def frodo.kernel.table_rows_as := o.table_rows_as
def frodo.kernel.table_rows_sa := o.table_rows_sa
def frodo.kernel.squeeze_rows := o.squeeze_rows
def sha3.kernel_permute := o.kernel_permute
def sha3.kernel_permute_pair := o.kernel_permute_pair
