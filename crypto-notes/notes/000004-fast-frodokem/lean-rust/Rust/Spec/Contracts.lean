import Rust.Spec.Outside
import Rust.Spec.Views

/-!
# The routines' contracts, as a hypothesis on the translated Rust

A call of a variant that was chosen for the processor, on arguments that meet the `requires` of its
contract, returns, and what it leaves in its mutable references meets the `ensures`. The clauses are those of `Gen/Verus.lean`, which the
`_CONTRACT` theorems prove of the machine code.
-/

open Aeneas Aeneas.Std fastfrodo

namespace FrodoAsm.Verus.Kem

namespace Chosen
variable [o : Outside]
def aes (v : kernels.frodo.AesForm) : Prop := ∃ r s p b, o.form = .X86 v r s p b
def rows (v : kernels.frodo.RowsForm) : Prop := ∃ a s p b, o.form = .X86 a v s p b
def shake (v : kernels.frodo.ShakeRows) : Prop := ∃ a r p b, o.form = .X86 a r v p b
def sponge2 : Prop := ∃ a r s b, o.form = .X86 a r s (some ()) b
def layout (v : kernels.frodo.Layout) : Prop := ∃ s, o.form = .Arm v s
def squeeze (v : kernels.frodo.Squeeze) : Prop := ∃ l, o.form = .Arm l v
def keccak (v : keccak.Keccak) : Prop := v = o.permutation
end Chosen

class Contracts [Unspecified] [Outside] : Prop where
  sample : ∀ x table,
    sample.requires (by8 x.val) (by8 table.val) →
    frodo.kernel.sample x table ⦃ x' =>
      sample.ensures (by8 x.val) (by8 table.val) (by8 x'.val) ⦄
  aes_as : ∀ form out st rk stream scratch n blocks rate,
    Chosen.aes form →
    aes_as.requires (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    frodo.kernel.aes_as form out st rk stream scratch n blocks rate ⦃ out' stream' scratch' =>
      aes_as.ensures (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
        (by8 scratch.val) (usz n) (usz blocks) (usz rate) (by8 out'.val) (by8 stream'.val)
        (by8 scratch'.val) ⦄
  aes_sa : ∀ form out s rk stream scratch n blocks rate,
    Chosen.aes form →
    aes_sa.requires (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    frodo.kernel.aes_sa form out s rk stream scratch n blocks rate ⦃ out' stream' scratch' =>
      aes_sa.ensures (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
        (by8 scratch.val) (usz n) (usz blocks) (usz rate) (by8 out'.val) (by8 stream'.val)
        (by8 scratch'.val) ⦄
  sponge2 : ∀ runs states input out blocks rate_in rate_out,
    Chosen.sponge2 →
    sponge2.requires (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
      (usz rate_out) →
    frodo.kernel.sponge2 runs states input out blocks rate_in rate_out ⦃ states' out' =>
      sponge2.ensures (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
        (usz rate_out) (by64 states'.val) (by8 out'.val) ⦄
  shake_rows : ∀ form out seed first blocks stride,
    Chosen.shake form →
    shake_rows.requires (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
      (usz stride) →
    frodo.kernel.shake_rows form out seed first blocks stride ⦃ out' =>
      shake_rows.ensures (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
        (usz stride) (by8 out'.val) ⦄
  rows_as : ∀ form out st rows n stride count,
    Chosen.rows form →
    rows_as.requires (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
      (usz stride) (usz count) →
    frodo.kernel.rows_as form out st rows n stride count ⦃ out' =>
      rows_as.ensures (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
        (usz stride) (usz count) (by8 out'.val) ⦄
  rows_sa : ∀ form out s first rows n stride,
    Chosen.rows form →
    rows_sa.requires (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val) (usz n)
      (usz stride) →
    frodo.kernel.rows_sa form out s first rows n stride ⦃ out' =>
      rows_sa.ensures (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val)
        (usz n) (usz stride) (by8 out'.val) ⦄
  prepare : ∀ layout table s rk n by_column,
    Chosen.layout layout →
    prepare.requires (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column →
    frodo.kernel.prepare layout table s rk n by_column ⦃ table' =>
      prepare.ensures (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column
        (by8 table'.val) ⦄
  sa_tile : ∀ layout out table rk n first states s,
    Chosen.layout layout →
    sa_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) s →
    frodo.kernel.sa_tile layout out table rk n first states ⦃ out' table' states' =>
      sa_tile.ensures (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
        (usz first) (by64 states.val) s (by8 out'.val) (by8 table'.val) (by64 states'.val) ⦄
  as_tile : ∀ layout out table rk n first states s,
    Chosen.layout layout →
    as_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) s →
    frodo.kernel.as_tile layout out table rk n first states ⦃ out' states' =>
      as_tile.ensures (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
        (usz first) (by64 states.val) s (by8 out'.val) (by64 states'.val) ⦄
  table_rows_as : ∀ layout out rows stride table n s,
    Chosen.layout layout →
    table_rows_as.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz n) s →
    frodo.kernel.table_rows_as layout out rows stride table n ⦃ out' =>
      table_rows_as.ensures (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
        (by8 table.val) (usz n) s (by8 out'.val) ⦄
  table_rows_sa : ∀ layout out rows stride table first n count s,
    Chosen.layout layout →
    table_rows_sa.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz first) (usz n) (usz count) s →
    frodo.kernel.table_rows_sa layout out rows stride table first n count ⦃ out' =>
      table_rows_sa.ensures (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
        (by8 table.val) (usz first) (usz n) (usz count) s (by8 out'.val) ⦄
  squeeze_rows : ∀ form out stride states blocks,
    Chosen.squeeze form →
    squeeze_rows.requires (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val)
      (usz blocks) →
    frodo.kernel.squeeze_rows form out stride states blocks ⦃ out' =>
      squeeze_rows.ensures (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val)
        (usz blocks) (by8 out'.val) ⦄
  kernel_permute : ∀ kc a,
    Chosen.keccak kc →
    kernel_permute.requires (by64 a.val) →
    sha3.kernel_permute kc a ⦃ a' =>
      kernel_permute.ensures (by64 a.val) (by64 a'.val) ⦄
  kernel_permute_pair : ∀ kc a,
    Chosen.keccak kc →
    kernel_permute_pair.requires (by64 a.val) →
    sha3.kernel_permute_pair kc a ⦃ a' =>
      kernel_permute_pair.ensures (by64 a.val) (by64 a'.val) ⦄

end FrodoAsm.Verus.Kem
