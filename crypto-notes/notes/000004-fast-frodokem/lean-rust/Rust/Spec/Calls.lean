import Rust.Spec.Contracts

/-!
# Calls of the routines, down to memory

`step c m m'` stands for a call, at the references of the contract `c`, that takes the memory `m` to `m'`.
`Calls step` says that each call of a chosen routine on arguments that meet its `requires` is such a step:
`m` holds the arguments, and `m'` holds the results where the mutable references point.
-/

open Aeneas Aeneas.Std Result fastfrodo

namespace FrodoAsm.Verus.Kem

structure Calls [Unspecified] [Outside] (step : Contract → Memory → Memory → Prop) : Prop where
  sample : ∀ x table,
    sample.requires (by8 x.val) (by8 table.val) →
    ∃ px ptable m m' x',
      step (Verus.sample px ptable) m m' ∧
      frodo.kernel.sample x table = ok x' ∧
      u8.view px m = by8 x.val ∧ u8.view ⟨ptable, 24⟩ m = by8 table.val ∧ u8.view px m' = by8 x'.val
  aes_as : ∀ form out st rk stream scratch n blocks rate, Chosen.aes form →
    aes_as.requires (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    ∃ pout pst prk pstream pscratch m m' out' stream' scratch',
      step (aes_as (vAesForm form) pout pst prk pstream pscratch (usz n) (usz blocks) (usz rate))
        m m' ∧
      frodo.kernel.aes_as form out st rk stream scratch n blocks rate = ok (out', stream', scratch') ∧
      u8.view pout m = by8 out.val ∧ u8.view pst m = by8 st.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧
      u8.view pstream m = by8 stream.val ∧ u8.view pscratch m = by8 scratch.val ∧
      u8.view pout m' = by8 out'.val ∧ u8.view pstream m' = by8 stream'.val ∧
      u8.view pscratch m' = by8 scratch'.val
  aes_sa : ∀ form out s rk stream scratch n blocks rate, Chosen.aes form →
    aes_sa.requires (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    ∃ pout ps prk pstream pscratch m m' out' stream' scratch',
      step (aes_sa (vAesForm form) pout ps prk pstream pscratch (usz n) (usz blocks) (usz rate)) m
        m' ∧
      frodo.kernel.aes_sa form out s rk stream scratch n blocks rate = ok (out', stream', scratch') ∧
      u8.view pout m = by8 out.val ∧ u8.view ps m = by8 s.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧
      u8.view pstream m = by8 stream.val ∧ u8.view pscratch m = by8 scratch.val ∧
      u8.view pout m' = by8 out'.val ∧ u8.view pstream m' = by8 stream'.val ∧
      u8.view pscratch m' = by8 scratch'.val
  sponge2 : ∀ runs states input out blocks rate_in rate_out, Chosen.sponge2 →
    sponge2.requires (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
      (usz rate_out) →
    ∃ pstates pinput pout m m' states' out',
      step (sponge2 pstates pinput pout (usz blocks) (usz rate_in) (usz rate_out)) m m' ∧
      frodo.kernel.sponge2 runs states input out blocks rate_in rate_out = ok (states', out') ∧
      u64.view ⟨pstates, 50⟩ m = by64 states.val ∧ u8.view pinput m = by8 input.val ∧
      u8.view pout m = by8 out.val ∧ u64.view ⟨pstates, 50⟩ m' = by64 states'.val ∧
      u8.view pout m' = by8 out'.val
  shake_rows : ∀ form out seed first blocks stride, Chosen.shake form →
    shake_rows.requires (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
      (usz stride) →
    ∃ pout pseed m m' out',
      step (shake_rows (vShakeRows form) pout pseed (usz first) (usz blocks) (usz stride)) m m' ∧
      frodo.kernel.shake_rows form out seed first blocks stride = ok out' ∧
      u8.view pout m = by8 out.val ∧ u8.view ⟨pseed, 16⟩ m = by8 seed.val ∧
      u8.view pout m' = by8 out'.val
  rows_as : ∀ form out st rows n stride count, Chosen.rows form →
    rows_as.requires (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
      (usz stride) (usz count) →
    ∃ pout pst prows m m' out',
      step (rows_as (vRowsForm form) pout pst prows (usz n) (usz stride) (usz count)) m m' ∧
      frodo.kernel.rows_as form out st rows n stride count = ok out' ∧
      u8.view pout m = by8 out.val ∧ u8.view pst m = by8 st.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view pout m' = by8 out'.val
  rows_sa : ∀ form out s first rows n stride, Chosen.rows form →
    rows_sa.requires (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val) (usz n)
      (usz stride) →
    ∃ pout ps prows m m' out',
      step (rows_sa (vRowsForm form) pout ps (usz first) prows (usz n) (usz stride)) m m' ∧
      frodo.kernel.rows_sa form out s first rows n stride = ok out' ∧
      u8.view pout m = by8 out.val ∧ u8.view ps m = by8 s.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view pout m' = by8 out'.val
  prepare : ∀ layout table s rk n by_column, Chosen.layout layout →
    prepare.requires (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column →
    ∃ ptable ps prk m m' table',
      step (prepare (vLayout layout) ptable ps prk (usz n) by_column) m m' ∧
      frodo.kernel.prepare layout table s rk n by_column = ok table' ∧
      u8.view ptable m = by8 table.val ∧ u8.view ps m = by8 s.val ∧ u8.view ⟨prk, 176⟩ m = by8 rk.val ∧
      u8.view ptable m' = by8 table'.val
  sa_tile : ∀ layout out table rk n first states g, Chosen.layout layout →
    sa_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    ∃ pout ptable prk pstates m m' out' table' states',
      step (sa_tile (vLayout layout) pout ptable prk (usz n) (usz first) pstates g) m m' ∧
      frodo.kernel.sa_tile layout out table rk n first states = ok (out', table', states') ∧
      u8.view pout m = by8 out.val ∧ u8.view ptable m = by8 table.val ∧
      u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 out'.val ∧ u8.view ptable m' = by8 table'.val ∧
      u64.view pstates m' = by64 states'.val
  as_tile : ∀ layout out table rk n first states g, Chosen.layout layout →
    as_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    ∃ pout ptable prk pstates m m' out' states',
      step (as_tile (vLayout layout) pout ptable prk (usz n) (usz first) pstates g) m m' ∧
      frodo.kernel.as_tile layout out table rk n first states = ok (out', states') ∧
      u8.view pout m = by8 out.val ∧ u8.view ptable m = by8 table.val ∧
      u8.view ⟨prk, 176⟩ m = by8 rk.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 out'.val ∧ u64.view pstates m' = by64 states'.val
  table_rows_as : ∀ layout out rows stride table n g, Chosen.layout layout →
    table_rows_as.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz n) g →
    ∃ pout prows ptable m m' out',
      step (table_rows_as (vLayout layout) pout prows (usz stride) ptable (usz n) g) m m' ∧
      frodo.kernel.table_rows_as layout out rows stride table n = ok out' ∧
      u8.view pout m = by8 out.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view ptable m = by8 table.val ∧ u8.view pout m' = by8 out'.val
  table_rows_sa : ∀ layout out rows stride table first n count g, Chosen.layout layout →
    table_rows_sa.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz first) (usz n) (usz count) g →
    ∃ pout prows ptable m m' out',
      step (table_rows_sa (vLayout layout) pout prows (usz stride) ptable (usz first) (usz n)
        (usz count) g) m m' ∧
      frodo.kernel.table_rows_sa layout out rows stride table first n count = ok out' ∧
      u8.view pout m = by8 out.val ∧ u8.view prows m = by8 rows.val ∧
      u8.view ptable m = by8 table.val ∧ u8.view pout m' = by8 out'.val
  squeeze_rows : ∀ form out stride states blocks, Chosen.squeeze form →
    squeeze_rows.requires (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val)
      (usz blocks) →
    ∃ pout pstates m m' out',
      step (squeeze_rows (vSqueeze form) pout (usz stride) pstates (usz blocks)) m m' ∧
      frodo.kernel.squeeze_rows form out stride states blocks = ok out' ∧
      u8.view pout m = by8 out.val ∧ u64.view pstates m = by64 states.val ∧
      u8.view pout m' = by8 out'.val
  kernel_permute : ∀ kc a, Chosen.keccak kc →
    kernel_permute.requires (by64 a.val) →
    ∃ pa m m' a',
      step (kernel_permute pa) m m' ∧
      sha3.kernel_permute kc a = ok a' ∧
      u64.view ⟨pa, 25⟩ m = by64 a.val ∧ u64.view ⟨pa, 25⟩ m' = by64 a'.val
  kernel_permute_pair : ∀ kc a, Chosen.keccak kc →
    kernel_permute_pair.requires (by64 a.val) →
    ∃ pa m m' a',
      step (kernel_permute_pair pa) m m' ∧
      sha3.kernel_permute_pair kc a = ok a' ∧
      u64.view ⟨pa, 50⟩ m = by64 a.val ∧ u64.view ⟨pa, 50⟩ m' = by64 a'.val

end FrodoAsm.Verus.Kem
