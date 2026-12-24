import Challenge
import Rust.Spec.Calls

/-!
# Steps of the machine

A step is a run of a routine's bytes on the machine of note 000015, with the arguments, tables and frame
that `Spec/Contracts.lean` gives its wrapper.
-/

namespace FrodoAsm

open Isa hiding Contract
open Isa.Core Keccak Verus

/-- The code `mc` runs from a state with the memory `m` to its first arrival at the return address, with the
memory `m'`. The regions are placed as `ready` asks, and the written ones are also apart from `other`. -/
def Ran (cv : Convention) (mc : List u8) (frame : Nat) (tables : List Table) (c : Contract) (args : List W)
    (other : List (W × Nat)) (m m' : Memory) : Prop :=
  ∃ (s t : State) (u : Nat → Loc → W) (n : Nat) (es : List Event),
    ready { c with requires := fun _ => True } tables ((s.rip, mc.length) :: (s.reg cv.sp, cv.pop) :: other)
      (c.writes ++ [(s.reg cv.sp - BitVec.ofNat 64 frame, frame)]) m ∧
    s.mem = m ∧ s.mem.bytes s.rip mc.length = mc ∧ s.rip.toNat % cv.align = 0 ∧
    (s.reg cv.sp).toNat % cv.stack = 0 ∧ (List.range args.length).map (fun i => s.reg (cv.arg i)) = args ∧
    mc.length ≤ (cv.link s - s.rip).toNat ∧
    runM cv.fetch watched n u s = some (t, es) ∧ (∀ e ∈ es, e.rip ≠ cv.link s) ∧ t.rip = cv.link s ∧ t.mem = m'

variable [Unspecified]

namespace X86

def aes_as_mc : AesForm → List u8
  | .Vnni => frodo_aes_as_vnni_mc
  | .Wino => frodo_aes_as_wino_mc
  | .VnniYmm => frodo_aes_as_vl_mc
  | .Vaes => frodo_aes_as_vaes_mc
  | .Aesni => frodo_aes_as_aesni_mc

def aes_sa_mc : AesForm → List u8
  | .Vnni => frodo_aes_sa_vnni_mc
  | .Wino => frodo_aes_sa_wino_mc
  | .VnniYmm => frodo_aes_sa_vl_mc
  | .Vaes => frodo_aes_sa_vaes_mc
  | .Aesni => frodo_aes_sa_aesni_mc

def rows_as_mc : RowsForm → List u8
  | .Vnni => frodo_rows_as_vnni_mc
  | .VnniYmm => frodo_rows_as_vl_mc
  | .Avx2 => frodo_rows_as_avx2_mc

def rows_sa_mc : RowsForm → List u8
  | .Vnni => frodo_rows_sa_vnni_mc
  | .VnniYmm => frodo_rows_sa_vl_mc
  | .Avx2 => frodo_rows_sa_avx2_mc

def shake_rows_mc : ShakeRows → List u8 × Nat
  | .Zmm => (frodo_shake_rows8_mc, 0)
  | .Vl => (frodo_shake_rows4_vl_mc, 0)
  | .Avx2 => (frodo_shake_rows4_avx2_mc, 1696)

inductive Step : Contract → Memory → Memory → Prop
  | sample {x table m m'} :
    Ran convention frodo_sample_mc 0 [] (sample x table) [x.ptr, table, BitVec.ofNat 64 x.len] [] m m' →
    Step (sample x table) m m'
  | aes_as {form out st rk stream scratch n blocks rate m m'} :
    Ran convention (aes_as_mc form) 144 [] (aes_as form out st rk stream scratch n blocks rate)
      [out.ptr, st.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32] [] m m' →
    Step (aes_as form out st rk stream scratch n blocks rate) m m'
  | aes_sa {form out s rk stream scratch n blocks rate m m'} :
    Ran convention (aes_sa_mc form) 144 [] (aes_sa form out s rk stream scratch n blocks rate)
      [out.ptr, s.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32] [] m m' →
    Step (aes_sa form out s rk stream scratch n blocks rate) m m'
  | sponge2 {states input out blocks rate_in rate_out table m m'} :
    Ran convention frodo_sponge2_mc 0 [(table, sponge2_table)] (sponge2 states input out blocks rate_in rate_out)
      [states, table, input.ptr, out.ptr, blocks, rate_in ||| rate_out <<< 16] [] m m' →
    Step (sponge2 states input out blocks rate_in rate_out) m m'
  | shake_rows {form out seed first blocks stride rc m m'} :
    Ran convention (shake_rows_mc form).1 (shake_rows_mc form).2 [(rc, round_constants)]
      (shake_rows form out seed first blocks stride) [out.ptr, seed, rc, first, blocks, stride] [] m m' →
    Step (shake_rows form out seed first blocks stride) m m'
  | rows_as {form out st rows n stride count m m'} :
    Ran convention (rows_as_mc form) 0 [] (rows_as form out st rows n stride count)
      [out.ptr, st.ptr, rows.ptr, n, stride, count] [] m m' →
    Step (rows_as form out st rows n stride count) m m'
  | rows_sa {form out s first rows n stride m m'} :
    Ran convention (rows_sa_mc form) 0 [] (rows_sa form out s first rows n stride)
      [out.ptr, s.ptr + 2 * first, rows.ptr, n, stride] [] m m' →
    Step (rows_sa form out s first rows n stride) m m'
  | permute_scalar {a rc m m'} :
    Ran convention sha3_keccak_f1600_x1_scalar_mc 256 [(rc, round_constants)] (kernel_permute a) [a, rc] [] m m' →
    Step (kernel_permute a) m m'
  | permute_avx512 {a rc m m'} :
    Ran convention sha3_keccak_f1600_x1_avx512_mc 0 [(rc, round_constants)] (kernel_permute a) [a, rc] [] m m' →
    Step (kernel_permute a) m m'
  | permute_pair {a rc counts m m'} :
    Ran convention sha3_keccak_f1600_x2_avx2_mc 832 [(rc, round_constants), (counts, keccak_pair_counts)]
      (kernel_permute_pair a) [a, rc, counts] [] m m' →
    Step (kernel_permute_pair a) m m'

end X86

namespace Arm

/-- The first for `Mla`, the second for `Dot`. -/
def by_layout {α : Type} (mla dot : α) : Verus.Layout → α
  | .Mla => mla
  | .Dot => dot

def squeeze_rows_mc : Squeeze → List u8 × Nat
  | .Two => (frodo_squeeze2_mc, 224)
  | .Three => (frodo_squeeze3_mc, 224)
  | .Four => (frodo_squeeze4_mc, 624)

/-- One state is permuted, by either routine. -/
def Permuted (a : W) (other : List (W × Nat)) (m m' : Memory) : Prop :=
  ∃ rc, Ran convention (entry sha3_keccak_f1600_x1_scalar_mc) 128 [(rc, round_constants)]
      (kernel_permute a) [a, rc] other m m' ∨
    Ran convention (entry sha3_keccak_f1600_x1_sha3_mc) 64 [(rc, round_constants)]
      (kernel_permute a) [a, rc] other m m'

inductive Step : Contract → Memory → Memory → Prop
  | sample {x table m m'} :
    Ran convention (entry frodo_sample_mc) 0 [] (sample x table) [x.ptr, BitVec.ofNat 64 x.len, table] [] m m' →
    Step (sample x table) m m'
  | prepare {layout table s rk n by_column m m'} :
    Ran convention (entry (by_layout frodo_prep_mla_mc frodo_prep_dot_mc layout)) 0 [] (prepare layout table s rk n by_column)
      [table.ptr, s.ptr, rk, n, if by_column then 1#64 <<< 16 else 1#64] [] m m' →
    Step (prepare layout table s rk n by_column) m m'
  | sa_tile {layout out table rk n first states s rc m m'} :
    Ran convention (entry (by_layout frodo_sa_mla_mc frodo_sa_dot_mc layout)) 464 [(rc, round_constants)]
      (sa_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, BitVec.ofNat 64 (states.len / 25), rc] [] m m' →
    Step (sa_tile layout out table rk n first states s) m m'
  | as_tile {layout out table rk n first states s rc m m'} :
    Ran convention (entry (by_layout frodo_as_mla_mc frodo_as_dot_mc layout)) 464 [(rc, round_constants)]
      (as_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, BitVec.ofNat 64 (states.len / 25), rc] [] m m' →
    Step (as_tile layout out table rk n first states s) m m'
  | table_rows_as {layout out rows stride table n s m m'} :
    Ran convention (entry (by_layout frodo_rows_as_mla_mc frodo_rows_as_dot_mc layout)) (by_layout 0 64 layout) []
      (table_rows_as layout out rows stride table n s) [out.ptr, rows.ptr, stride, table.ptr, n] [] m m' →
    Step (table_rows_as layout out rows stride table n s) m m'
  | table_rows_sa {layout out rows stride table first n count s m m'} :
    Ran convention (entry (by_layout frodo_rows_sa_mla_mc frodo_rows_sa_dot_mc layout)) 0 []
      (table_rows_sa layout out rows stride table first n count s)
      [out.ptr, rows.ptr, stride, table.ptr + 32 * first, n, count] [] m m' →
    Step (table_rows_sa layout out rows stride table first n count s) m m'
  | squeeze_rows {form out stride states blocks rc m m'} :
    Ran convention (entry (squeeze_rows_mc form).1) (squeeze_rows_mc form).2 [(rc, round_constants)]
      (squeeze_rows form out stride states blocks) [out.ptr, stride, states.ptr, blocks, rc] [] m m' →
    Step (squeeze_rows form out stride states blocks) m m'
  | permute {a m m'} : Permuted a [] m m' → Step (kernel_permute a) m m'
  /-- Two calls, between which the caller leaves the two states alone. -/
  | permute_pair {a m m₁ m₂ m'} : Permuted a [(a + 200, 200)] m m₁ →
    u64.view ⟨a, 50⟩ m₂ = u64.view ⟨a, 50⟩ m₁ → Permuted (a + 200) [(a, 200)] m₂ m' →
    Step (kernel_permute_pair a) m m'

end Arm

end FrodoAsm
