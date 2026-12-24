import Spec.X86Statements
import Witness.FrodoContracts
import Proof.Model.Memory

/-!
# The statements of the x86-64 routines at the ends of their ranges

Each statement of `Spec/X86Statements.lean` gives the contract of its function in
`code/src/frodo/kernel.rs` or `code/src/sha3/mod.rs` at counts that the contract allows, most at
an end of their range. The lengths of the slices and the packed arguments are written out as numbers.
-/

namespace FrodoAsm.Witness.X86Instances

open FrodoAsm.X86 Spec.X86 Keccak Frodo FrodoContracts Isa.Core

variable {mc : List (BitVec 8)} {Left : (Loc → BitVec 64) → Prop}
  {pc sp ra out s rows x table seed rc st input rk xout scratch : BitVec 64}
  {S A B X T D P K : List (BitVec 8)}

/-! ## `high_zero` and tables -/

theorem high_zero_exact_window : high_zero (fun l : Nat => if 160 ≤ l ∧ l < 288 then 0 else 1) ∧
    ∀ i : Nat, 160 ≤ i → i < 288 → ¬ high_zero fun l => if l = i then 1 else 0 := by
  refine ⟨fun n k _ _ _ => ite_eq_left ?_, fun i _ _ h => ?_⟩
  · show 160 ≤ 32 + 8 * n + k ∧ 32 + 8 * n + k < 288
    omega
  · have e : 32 + 8 * ((i - 32) / 8) + i % 8 = i := by omega
    cases (ite_eq_left e).symm.trans (h ((i - 32) / 8) (i % 8) (by omega) (by omega) (by omega))

/-- The table of `sponge2`, which a test of the crate compares with its own. -/
theorem sponge2_table_values : sponge2_table =
    [0x0, 0x1c, 0x0, 0x1c, 0x2c, 0x14, 0x2c, 0x14, 0x2b, 0x3, 0x2b, 0x3, 0x15, 0x2d, 0x15, 0x2d,
      0xe, 0x3d, 0xe, 0x3d, 0x1, 0x1b, 0x1, 0x1b, 0x6, 0x24, 0x6, 0x24, 0x19, 0xa, 0x19, 0xa, 0x8,
      0xf, 0x8, 0xf, 0x12, 0x38, 0x12, 0x38, 0x1, 0, 0x1, 0, 0x8082, 0, 0x8082, 0,
      0x800000000000808a, 0, 0x800000000000808a, 0, 0x8000000080008000, 0, 0x8000000080008000, 0,
      0x808b, 0, 0x808b, 0, 0x80000001, 0, 0x80000001, 0, 0x8000000080008081, 0, 0x8000000080008081,
      0, 0x8000000000008009, 0, 0x8000000000008009, 0, 0x8a, 0, 0x8a, 0, 0x88, 0, 0x88, 0,
      0x80008009, 0, 0x80008009, 0, 0x8000000a, 0, 0x8000000a, 0, 0x8000808b, 0, 0x8000808b, 0,
      0x800000000000008b, 0, 0x800000000000008b, 0, 0x8000000000008089, 0, 0x8000000000008089, 0,
      0x8000000000008003, 0, 0x8000000000008003, 0, 0x8000000000008002, 0, 0x8000000000008002, 0,
      0x8000000000000080, 0, 0x8000000000000080, 0, 0x800a, 0, 0x800a, 0, 0x800000008000000a, 0,
      0x800000008000000a, 0, 0x8000000080008081, 0, 0x8000000080008081, 0, 0x8000000000008080, 0,
      0x8000000000008080, 0, 0x80000001, 0, 0x80000001, 0, 0x8000000080008008, 0,
      0x8000000080008008, 0] := by
  decide +kernel

/-! ## The statements -/

/-- The events of a call, from its arguments, address, stack pointer and return address. -/
abbrev Events := List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event

/-- `sample` on 128 bytes. -/
theorem of_sample_correct_128 (h : sample_correct mc)
    (sep : separate convention mc pc sp [(table, 24)]
      [(x, 128)]) :
    call_correct convention mc pc sp ra [x, table, 128]
      [(x, 128)]
      (fun m => m.bytes x 128 = X ∧ m.bytes table 24 = T ∧
        ∀ i, i < 12 → word T i ≤ 32767)
      (fun _ m => samples T X (m.bytes x 128)) :=
  h x table 128 X T pc sp ra (by decide) sep

theorem of_sample_safe_128 (h : sample_safe mc) : ∃ f : Events,
    ∀ x table : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(table, 24)]
      [(x, 128)] →
    call_safe convention mc pc sp ra [x, table, 128]
      [(table, 24), (x, 128)]
      [(x, 128)]
      (f [x, table, 128] pc sp ra) :=
  h.imp fun _ h x table pc sp ra sep =>
    h x table 128 pc sp ra _ (by decide) sep rfl

/-- `sample` on 65536 bytes. -/
theorem of_sample_correct_65536 (h : sample_correct mc)
    (sep : separate convention mc pc sp [(table, 24)]
      [(x, 65536)]) :
    call_correct convention mc pc sp ra [x, table, 65536]
      [(x, 65536)]
      (fun m => m.bytes x 65536 = X ∧ m.bytes table 24 = T ∧
        ∀ i, i < 12 → word T i ≤ 32767)
      (fun _ m => samples T X (m.bytes x 65536)) :=
  h x table 65536 X T pc sp ra (by decide) sep

theorem of_sample_safe_65536 (h : sample_safe mc) : ∃ f : Events,
    ∀ x table : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(table, 24)]
      [(x, 65536)] →
    call_safe convention mc pc sp ra [x, table, 65536]
      [(table, 24), (x, 65536)]
      [(x, 65536)]
      (f [x, table, 65536] pc sp ra) :=
  h.imp fun _ h x table pc sp ra sep =>
    h x table 65536 pc sp ra _ (by decide) sep rfl

/-- `rows_as` at `n = 640`: 4 rows, 1280 bytes apart. -/
theorem of_rows_as_correct_640 (h : rows_as_correct mc Left)
    (sep : separate convention mc pc sp [(s, 10240), (rows, 5120)]
      [(out, 64)]) :
    call_correct convention mc pc sp ra [out, s, rows, 640, 1280, 4]
      [(out, 64)]
      (fun m => m.bytes s 10240 = S ∧ m.bytes rows 5120 = A)
      (fun z m => Left z ∧ is_as 640 (stored A 1280) 0 4 S (m.bytes out 64)) :=
  h out s rows 640 1280 4 S A pc sp ra (by decide) sep

theorem of_rows_as_safe_640 (h : rows_as_safe mc) : ∃ f : Events,
    ∀ out s rows : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 10240), (rows, 5120)]
      [(out, 64)] →
    call_safe convention mc pc sp ra [out, s, rows, 640, 1280, 4]
      [(s, 10240), (rows, 5120)]
      [(out, 64)]
      (f [out, s, rows, 640, 1280, 4] pc sp ra) :=
  h.imp fun _ h out s rows pc sp ra sep =>
    h out s rows 640 1280 4 pc sp ra _ (by decide) sep rfl

/-- `rows_as` at `n = 1344`: 8 rows, 4096 bytes apart. -/
theorem of_rows_as_correct_1344 (h : rows_as_correct mc Left)
    (sep : separate convention mc pc sp [(s, 21504), (rows, 32768)]
      [(out, 128)]) :
    call_correct convention mc pc sp ra [out, s, rows, 1344, 4096, 8]
      [(out, 128)]
      (fun m => m.bytes s 21504 = S ∧ m.bytes rows 32768 = A)
      (fun z m => Left z ∧ is_as 1344 (stored A 4096) 0 8 S (m.bytes out 128)) :=
  h out s rows 1344 4096 8 S A pc sp ra (by decide) sep

theorem of_rows_as_safe_1344 (h : rows_as_safe mc) : ∃ f : Events,
    ∀ out s rows : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 21504), (rows, 32768)]
      [(out, 128)] →
    call_safe convention mc pc sp ra [out, s, rows, 1344, 4096, 8]
      [(s, 21504), (rows, 32768)]
      [(out, 128)]
      (f [out, s, rows, 1344, 4096, 8] pc sp ra) :=
  h.imp fun _ h out s rows pc sp ra sep =>
    h out s rows 1344 4096 8 pc sp ra _ (by decide) sep rfl

/-- `rows_sa` at `n = 976`: 4 rows from row 0, 1952 bytes apart. -/
theorem of_rows_sa_correct_976 (h : rows_sa_correct mc 4 Left)
    (sep : separate convention mc pc sp [(s, 15616), (rows, 7808)]
      [(out, 15616)]) :
    call_correct convention mc pc sp ra [out, s + 0, rows, 976, 1952]
      [(out, 15616)]
      (fun m => m.bytes s 15616 = S ∧ m.bytes rows 7808 = A ∧
        m.bytes out 15616 = B)
      (fun z m => Left z ∧
        adds_rows false 976 (stored A 1952) 0 4 S B (m.bytes out 15616)) :=
  h out s rows 0 976 1952 S A B pc sp ra (by decide) sep

theorem of_rows_sa_safe_976 (h : rows_sa_safe mc 4) : ∃ f : Events,
    ∀ out s rows : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 15616), (rows, 7808)]
      [(out, 15616)] →
    call_safe convention mc pc sp ra [out, s + 0, rows, 976, 1952]
      [(s, 15616), (rows, 7808), (out, 15616)]
      [(out, 15616)]
      (f [out, s + 0, rows, 976, 1952] pc sp ra) :=
  h.imp fun _ h out s rows pc sp ra sep =>
    h out s rows 0 976 1952 pc sp ra _ (by decide) sep rfl

/-- `rows_sa` at `n = 1344`: 8 rows from row 1336, 4096 bytes apart. -/
theorem of_rows_sa_correct_1344 (h : rows_sa_correct mc 8 Left)
    (sep : separate convention mc pc sp [(s, 21504), (rows, 32768)]
      [(out, 21504)]) :
    call_correct convention mc pc sp ra [out, s + 2672, rows, 1344, 4096]
      [(out, 21504)]
      (fun m => m.bytes s 21504 = S ∧ m.bytes rows 32768 = A ∧
        m.bytes out 21504 = B)
      (fun z m => Left z ∧
        adds_rows false 1344 (stored A 4096) 1336 8 S B (m.bytes out 21504)) :=
  h out s rows 1336 1344 4096 S A B pc sp ra (by decide) sep

theorem of_rows_sa_safe_1344 (h : rows_sa_safe mc 8) : ∃ f : Events,
    ∀ out s rows : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 21504), (rows, 32768)]
      [(out, 21504)] →
    call_safe convention mc pc sp ra [out, s + 2672, rows, 1344, 4096]
      [(s, 21504), (rows, 32768), (out, 21504)]
      [(out, 21504)]
      (f [out, s + 2672, rows, 1344, 4096] pc sp ra) :=
  h.imp fun _ h out s rows pc sp ra sep =>
    h out s rows 1336 1344 4096 pc sp ra _ (by decide) sep rfl

/-- `shake_rows`: 4 rows from row 0, of 168 bytes, 176 apart, with 64 bytes of stack. -/
theorem of_shake_rows_correct_4 (h : shake_rows_correct mc 4 64 Left)
    (sep : separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, 704), (sp - 64, 64)]) :
    call_correct convention mc pc sp ra [out, seed, rc, 0, 1, 176]
      [(out, 704), (sp - 64, 64)]
      (fun m => m.bytes seed 16 = D ∧ memory_words rc 24 m = round_constants)
      (fun z m => Left z ∧ ∀ r, r < 4 →
        subrange (m.bytes out 704) (r * 176) (r * 176 + 168) =
          shake128 (row_input D (0 + r)) 168) :=
  h out seed rc 0 1 176 D pc sp ra (by decide) sep

theorem of_shake_rows_safe_4 (h : shake_rows_safe mc 4 64) : ∃ f : Events,
    ∀ out seed rc : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, 704), (sp - 64, 64)] →
    call_safe convention mc pc sp ra [out, seed, rc, 0, 1, 176]
      [(seed, 16), (rc, 192), (out, 704), (sp - 64, 64)]
      [(out, 704), (sp - 64, 64)]
      (f [out, seed, rc, 0, 1, 176] pc sp ra) :=
  h.imp fun _ h out seed rc pc sp ra sep =>
    h out seed rc 0 1 176 pc sp ra _ (by decide) sep rfl

/-- `shake_rows`: 8 rows from row 65528, of 2688 bytes, 4096 apart, with 0 bytes of stack. -/
theorem of_shake_rows_correct_8 (h : shake_rows_correct mc 8 0 Left)
    (sep : separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, 32768), (sp - 0, 0)]) :
    call_correct convention mc pc sp ra [out, seed, rc, 65528, 16, 4096]
      [(out, 32768), (sp - 0, 0)]
      (fun m => m.bytes seed 16 = D ∧ memory_words rc 24 m = round_constants)
      (fun z m => Left z ∧ ∀ r, r < 8 →
        subrange (m.bytes out 32768) (r * 4096) (r * 4096 + 2688) =
          shake128 (row_input D (65528 + r)) 2688) :=
  h out seed rc 65528 16 4096 D pc sp ra (by decide) sep

theorem of_shake_rows_safe_8 (h : shake_rows_safe mc 8 0) : ∃ f : Events,
    ∀ out seed rc : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, 32768), (sp - 0, 0)] →
    call_safe convention mc pc sp ra [out, seed, rc, 65528, 16, 4096]
      [(seed, 16), (rc, 192), (out, 32768), (sp - 0, 0)]
      [(out, 32768), (sp - 0, 0)]
      (f [out, seed, rc, 65528, 16, 4096] pc sp ra) :=
  h.imp fun _ h out seed rc pc sp ra sep =>
    h out seed rc 65528 16 4096 pc sp ra _ (by decide) sep rfl

/-- `sponge2`: 1 block, at rates 136 in and 168 out. -/
theorem of_sponge2_correct_1 (W : List (BitVec 64)) (h : sponge2_correct mc)
    (sep : separate convention mc pc sp [(table, 1088), (input, 136)]
      [(st, 400), (out, 168)]) :
    call_correct convention mc pc sp ra [st, table, input, out, 1, 11010184]
      [(st, 400), (out, 168)]
      (fun m => memory_words st 50 m = W ∧ m.bytes input 136 = P ∧
        memory_words table 136 m = sponge2_table)
      (fun z m => high_zero z ∧
        (136 ≠ 0 → group (memory_words st 50 m) 0 = absorb_blocks (group W 0) P 136) ∧
        (168 ≠ 0 → m.bytes out 168 = squeezed (group W 1) 168 168) ∧
        group (memory_words st 50 m) 1 = iter_p (group W 1) 1) :=
  h st table input out 1 136 168 W P pc sp ra (by decide) sep

theorem of_sponge2_safe_1 (h : sponge2_safe mc) : ∃ f : Events,
    ∀ st table input out : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(table, 1088), (input, 136)]
      [(st, 400), (out, 168)] →
    call_safe convention mc pc sp ra [st, table, input, out, 1, 11010184]
      [(table, 1088), (input, 136), (st, 400)]
      [(st, 400), (out, 168)]
      (f [st, table, input, out, 1, 11010184] pc sp ra) :=
  h.imp fun _ h st table input out pc sp ra sep =>
    h st table input out 1 136 168 pc sp ra _ (by decide) sep rfl

/-- `sponge2`: 1024 blocks, at rates 168 in and 0 out. -/
theorem of_sponge2_correct_1024 (W : List (BitVec 64)) (h : sponge2_correct mc)
    (sep : separate convention mc pc sp [(table, 1088), (input, 172032)]
      [(st, 400), (out, 0)]) :
    call_correct convention mc pc sp ra [st, table, input, out, 1024, 168]
      [(st, 400), (out, 0)]
      (fun m => memory_words st 50 m = W ∧ m.bytes input 172032 = P ∧
        memory_words table 136 m = sponge2_table)
      (fun z m => high_zero z ∧
        (168 ≠ 0 → group (memory_words st 50 m) 0 = absorb_blocks (group W 0) P 168) ∧
        (0 ≠ 0 → m.bytes out 0 = squeezed (group W 1) 0 0) ∧
        group (memory_words st 50 m) 1 = iter_p (group W 1) 1024) :=
  h st table input out 1024 168 0 W P pc sp ra (by decide) sep

theorem of_sponge2_safe_1024 (h : sponge2_safe mc) : ∃ f : Events,
    ∀ st table input out : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(table, 1088), (input, 172032)]
      [(st, 400), (out, 0)] →
    call_safe convention mc pc sp ra [st, table, input, out, 1024, 168]
      [(table, 1088), (input, 172032), (st, 400)]
      [(st, 400), (out, 0)]
      (f [st, table, input, out, 1024, 168] pc sp ra) :=
  h.imp fun _ h st table input out pc sp ra sep =>
    h st table input out 1024 168 0 pc sp ra _ (by decide) sep rfl

/-- `sponge2`: 2 blocks, at rates 0 in and 136 out. -/
theorem of_sponge2_correct_2 (W : List (BitVec 64)) (h : sponge2_correct mc)
    (sep : separate convention mc pc sp [(table, 1088), (input, 0)]
      [(st, 400), (out, 272)]) :
    call_correct convention mc pc sp ra [st, table, input, out, 2, 8912896]
      [(st, 400), (out, 272)]
      (fun m => memory_words st 50 m = W ∧ m.bytes input 0 = P ∧
        memory_words table 136 m = sponge2_table)
      (fun z m => high_zero z ∧
        (0 ≠ 0 → group (memory_words st 50 m) 0 = absorb_blocks (group W 0) P 0) ∧
        (136 ≠ 0 → m.bytes out 272 = squeezed (group W 1) 136 272) ∧
        group (memory_words st 50 m) 1 = iter_p (group W 1) 2) :=
  h st table input out 2 0 136 W P pc sp ra (by decide) sep

theorem of_sponge2_safe_2 (h : sponge2_safe mc) : ∃ f : Events,
    ∀ st table input out : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(table, 1088), (input, 0)]
      [(st, 400), (out, 272)] →
    call_safe convention mc pc sp ra [st, table, input, out, 2, 8912896]
      [(table, 1088), (input, 0), (st, 400)]
      [(st, 400), (out, 272)]
      (f [st, table, input, out, 2, 8912896] pc sp ra) :=
  h.imp fun _ h st table input out pc sp ra sep =>
    h st table input out 2 0 136 pc sp ra _ (by decide) sep rfl

/-- `aes_as` at `n = 640`, with 46 blocks of 168 bytes. -/
theorem of_aes_correct_as_640 (h : aes_correct mc aes_as_product Left)
    (sep : separate convention mc pc sp [(s, 10240), (rk, 176)]
      [(out, 10240), (xout, 7728), (scratch, 41216), (sp - 144, 144)]) :
    call_correct convention mc pc sp ra [out, s, rk, xout, scratch, 721557521024]
      [(out, 10240), (xout, 7728), (scratch, 41216), (sp - 144, 144)]
      (fun m => m.bytes s 10240 = S ∧ m.bytes rk 176 = K ∧
        m.bytes scratch 41216 = T)
      (fun z m => Left z ∧ is_as 640 (aes_entry K) 0 640 S (m.bytes out 10240) ∧
        m.bytes xout 7728 = squeezed (lanes_of T) 168 7728) :=
  h out s rk xout scratch 640 46 168 S K T pc sp ra (by decide) sep

theorem of_aes_safe_as_640 (h : aes_safe mc) : ∃ f : Events,
    ∀ out s rk xout scratch : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 10240), (rk, 176)]
      [(out, 10240), (xout, 7728), (scratch, 41216), (sp - 144, 144)] →
    call_safe convention mc pc sp ra [out, s, rk, xout, scratch, 721557521024]
      [(s, 10240), (rk, 176), (out, 10240), (scratch, 41216), (sp - 144, 144)]
      [(out, 10240), (xout, 7728), (scratch, 41216), (sp - 144, 144)]
      (f [out, s, rk, xout, scratch, 721557521024] pc sp ra) :=
  h.imp fun _ h out s rk xout scratch pc sp ra sep =>
    h out s rk xout scratch 640 46 168 pc sp ra _ (by decide) sep rfl

/-- `aes_as` at `n = 1344`, with 159 blocks of 136 bytes. -/
theorem of_aes_correct_as_1344 (h : aes_correct mc aes_as_product Left)
    (sep : separate convention mc pc sp [(s, 21504), (rk, 176)]
      [(out, 21504), (xout, 21624), (scratch, 52480), (sp - 144, 144)]) :
    call_correct convention mc pc sp ra [out, s, rk, xout, scratch, 584125973824]
      [(out, 21504), (xout, 21624), (scratch, 52480), (sp - 144, 144)]
      (fun m => m.bytes s 21504 = S ∧ m.bytes rk 176 = K ∧
        m.bytes scratch 52480 = T)
      (fun z m => Left z ∧ is_as 1344 (aes_entry K) 0 1344 S (m.bytes out 21504) ∧
        m.bytes xout 21624 = squeezed (lanes_of T) 136 21624) :=
  h out s rk xout scratch 1344 159 136 S K T pc sp ra (by decide) sep

theorem of_aes_safe_as_1344 (h : aes_safe mc) : ∃ f : Events,
    ∀ out s rk xout scratch : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 21504), (rk, 176)]
      [(out, 21504), (xout, 21624), (scratch, 52480), (sp - 144, 144)] →
    call_safe convention mc pc sp ra [out, s, rk, xout, scratch, 584125973824]
      [(s, 21504), (rk, 176), (out, 21504), (scratch, 52480), (sp - 144, 144)]
      [(out, 21504), (xout, 21624), (scratch, 52480), (sp - 144, 144)]
      (f [out, s, rk, xout, scratch, 584125973824] pc sp ra) :=
  h.imp fun _ h out s rk xout scratch pc sp ra sep =>
    h out s rk xout scratch 1344 159 136 pc sp ra _ (by decide) sep rfl

/-- `aes_sa` at `n = 976`, with 116 blocks of 136 bytes. -/
theorem of_aes_correct_sa_976 (h : aes_correct mc aes_sa_product Left)
    (sep : separate convention mc pc sp [(s, 15616), (rk, 176)]
      [(out, 15616), (xout, 15776), (scratch, 46592), (sp - 144, 144)]) :
    call_correct convention mc pc sp ra [out, s, rk, xout, scratch, 584123155408]
      [(out, 15616), (xout, 15776), (scratch, 46592), (sp - 144, 144)]
      (fun m => m.bytes s 15616 = S ∧ m.bytes rk 176 = K ∧
        m.bytes scratch 46592 = T)
      (fun z m => Left z ∧ is_sa false 976 (aes_entry K) S (m.bytes out 15616) ∧
        m.bytes xout 15776 = squeezed (lanes_of T) 136 15776) :=
  h out s rk xout scratch 976 116 136 S K T pc sp ra (by decide) sep

theorem of_aes_safe_sa_976 (h : aes_safe mc) : ∃ f : Events,
    ∀ out s rk xout scratch : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(s, 15616), (rk, 176)]
      [(out, 15616), (xout, 15776), (scratch, 46592), (sp - 144, 144)] →
    call_safe convention mc pc sp ra [out, s, rk, xout, scratch, 584123155408]
      [(s, 15616), (rk, 176), (out, 15616), (scratch, 46592), (sp - 144, 144)]
      [(out, 15616), (xout, 15776), (scratch, 46592), (sp - 144, 144)]
      (f [out, s, rk, xout, scratch, 584123155408] pc sp ra) :=
  h.imp fun _ h out s rk xout scratch pc sp ra sep =>
    h out s rk xout scratch 976 116 136 pc sp ra _ (by decide) sep rfl

/-- One Keccak state. -/
theorem of_keccak_correct (W : List (BitVec 64)) (h : keccak_correct mc)
    (sep : separate convention mc pc sp [(rc, 192)]
      [(st, 200), (sp - 256, 256)]) :
    call_correct convention mc pc sp ra [st, rc]
      [(st, 200), (sp - 256, 256)]
      (fun m => memory_words st 25 m = W ∧ memory_words rc 24 m = round_constants)
      (fun _ m => memory_words st 25 m = keccak_f W) :=
  h st rc W pc sp ra sep

theorem of_keccak_safe (h : keccak_safe mc) : ∃ f : Events,
    ∀ st rc : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(rc, 192)]
      [(st, 200), (sp - 256, 256)] →
    call_safe convention mc pc sp ra [st, rc]
      [(rc, 192), (st, 200), (sp - 256, 256)]
      [(st, 200), (sp - 256, 256)]
      (f [st, rc] pc sp ra) :=
  h.imp fun _ h st rc pc sp ra sep =>
    h st rc pc sp ra _ sep rfl

/-- Two Keccak states. -/
theorem of_keccak_pair_correct (W : List (BitVec 64)) (h : keccak_pair_correct mc)
    (sep : separate convention mc pc sp [(rc, 192), (table, 640)]
      [(st, 400), (sp - 832, 832)]) :
    call_correct convention mc pc sp ra [st, rc, table]
      [(st, 400), (sp - 832, 832)]
      (fun m => memory_words st 50 m = W ∧ memory_words rc 24 m = round_constants ∧
        memory_words table 80 m = keccak_pair_counts)
      (fun _ m => permuted W (memory_words st 50 m)) :=
  h st rc table W pc sp ra sep

theorem of_keccak_pair_safe (h : keccak_pair_safe mc) : ∃ f : Events,
    ∀ st rc table : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [(rc, 192), (table, 640)]
      [(st, 400), (sp - 832, 832)] →
    call_safe convention mc pc sp ra [st, rc, table]
      [(rc, 192), (table, 640), (st, 400), (sp - 832, 832)]
      [(st, 400), (sp - 832, 832)]
      (f [st, rc, table] pc sp ra) :=
  h.imp fun _ h st rc table pc sp ra sep =>
    h st rc table pc sp ra _ sep rfl

/-- `kernel_permute` with AVX-512, which asks only that its 200 bytes are apart from the code and
the return address. -/
theorem of_keccak_vector_correct {W : List (BitVec 64)} (h : keccak_vector_correct mc)
    (sep : separate convention mc pc sp [] [(st, 200)]) :
    call_correct convention mc pc sp ra [st, rc]
      [(st, 200)]
      (fun m => memory_words st 25 m = W ∧ memory_words rc 24 m = round_constants)
      (fun z m => high_zero z ∧ memory_words st 25 m = keccak_f W) :=
  h st rc W pc sp ra sep

theorem of_keccak_vector_safe (h : keccak_vector_safe mc) : ∃ f : Events,
    ∀ st rc : BitVec 64, ∀ pc sp ra,
    separate convention mc pc sp [] [(st, 200)] →
    call_safe convention mc pc sp ra [st, rc]
      [(st, 200), (rc, 192)]
      [(st, 200)]
      (f [st, rc] pc sp ra) :=
  h.imp fun _ h st rc pc sp ra sep =>
    h st rc pc sp ra _ sep rfl

end FrodoAsm.Witness.X86Instances
