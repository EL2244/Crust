import Gen.Verus
import Spec.Call
import Spec.X86Tables

/-!
# A routine meets its Verus contract

`meets mc frame tables c args` says of the code `mc` what Verus assumes of the function with the
contract `c`, and that a call is safe in the regions of its references. The statements below it
give, for each function, the arguments `args` that its wrapper in `../code/src/kernels/frodo/` or
`../code/src/keccak/` passes, and the tables of constants among them.
-/

namespace FrodoAsm

open Keccak Verus

/-- A table of constants: its address and its words. -/
abbrev Table := BitVec 64 × List (BitVec 64)

/-- What a call assumes of memory: the `requires` of the contract and the tables hold, and the regions
`ws` that it may write are apart from each other, from the regions that it reads and from `fixed`. -/
def ready (c : Contract) (tables : List Table) (fixed ws : List (BitVec 64 × Nat)) (mem : Memory) :
    Prop :=
  c.requires mem ∧ (∀ t ∈ tables, memory_words t.1 t.2.length mem = t.2) ∧
    ws.Pairwise no_overlap ∧
    ∀ w ∈ ws, ∀ r ∈ fixed ++ c.reads ++ tables.map fun t => (t.1, 8 * t.2.length), no_overlap r w

/-- A call returns with the `ensures` of the contract. Of memory it changes only the mutable references
and `frame` bytes below the stack pointer. One list of events serves the call from every memory, with
its stores in those regions and its loads in them, the shared references and the tables. -/
def meets (convention : Convention) (mc : List (BitVec 8)) (frame : Nat) (tables : List Table)
    (c : Contract) (args : List (BitVec 64)) : Prop :=
  ∀ (pc sp ra : BitVec 64) (mem : Memory),
    let ws := c.writes ++ [(sp - BitVec.ofNat 64 frame, frame)]
    ready c tables [(pc, mc.length), (sp, convention.pop)] ws mem →
    call_correct convention mc pc sp ra args ws (· = mem) (fun _ mem' => c.ensures mem mem') ∧
    ∃ evs, call_safe convention mc pc sp ra args
      (ws ++ c.reads ++ tables.map fun t => (t.1, 8 * t.2.length)) ws evs

namespace X86

abbrev meets := FrodoAsm.meets convention

variable (mc : List (BitVec 8))

def sample_contract : Prop :=
  ∀ [Unspecified] x table, meets mc 0 [] (sample x table) [x.ptr, table, BitVec.ofNat 64 x.len]

def aes_as_contract (form : AesForm) : Prop :=
  ∀ [Unspecified] out st rk stream scratch n blocks rate,
    meets mc 144 [] (aes_as form out st rk stream scratch n blocks rate)
      [out.ptr, st.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32]

def aes_sa_contract (form : AesForm) : Prop :=
  ∀ [Unspecified] out s rk stream scratch n blocks rate,
    meets mc 144 [] (aes_sa form out s rk stream scratch n blocks rate)
      [out.ptr, s.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32]

def sponge2_contract : Prop :=
  ∀ [Unspecified] states input out blocks rate_in rate_out table,
    meets mc 0 [(table, sponge2_table)] (sponge2 states input out blocks rate_in rate_out)
      [states, table, input.ptr, out.ptr, blocks, rate_in ||| rate_out <<< 16]

def shake_rows_contract (form : ShakeRows) (frame : Nat) : Prop :=
  ∀ [Unspecified] out seed first blocks stride rc,
    meets mc frame [(rc, round_constants)] (shake_rows form out seed first blocks stride)
      [out.ptr, seed, rc, first, blocks, stride]

def rows_as_contract (form : RowsForm) : Prop :=
  ∀ [Unspecified] out st rows n stride count,
    meets mc 0 [] (rows_as form out st rows n stride count)
      [out.ptr, st.ptr, rows.ptr, n, stride, count]

def rows_sa_contract (form : RowsForm) : Prop :=
  ∀ [Unspecified] out s first rows n stride,
    meets mc 0 [] (rows_sa form out s first rows n stride)
      [out.ptr, s.ptr + 2 * first, rows.ptr, n, stride]

def permute_contract (frame : Nat) : Prop :=
  ∀ [Unspecified] a rc, meets mc frame [(rc, round_constants)] (kernel_permute a) [a, rc]

def permute_pair_contract : Prop :=
  ∀ [Unspecified] a rc counts,
    meets mc 832 [(rc, round_constants), (counts, keccak_pair_counts)] (kernel_permute_pair a)
      [a, rc, counts]

end X86

namespace Arm

abbrev meets := FrodoAsm.meets convention

variable (mc : List (BitVec 8))

def sample_contract : Prop :=
  ∀ [Unspecified] x table, meets mc 0 [] (sample x table) [x.ptr, BitVec.ofNat 64 x.len, table]

def prepare_contract (layout : Verus.Layout) : Prop :=
  ∀ [Unspecified] table s rk n by_column,
    meets mc 0 [] (prepare layout table s rk n by_column)
      [table.ptr, s.ptr, rk, n, if by_column then 1#64 <<< 16 else 1#64]

def sa_tile_contract (layout : Verus.Layout) : Prop :=
  ∀ [Unspecified] out table rk n first states s rc,
    meets mc 464 [(rc, round_constants)] (sa_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, BitVec.ofNat 64 (states.len / 25), rc]

def as_tile_contract (layout : Verus.Layout) : Prop :=
  ∀ [Unspecified] out table rk n first states s rc,
    meets mc 464 [(rc, round_constants)] (as_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, BitVec.ofNat 64 (states.len / 25), rc]

def table_rows_as_contract (layout : Verus.Layout) (frame : Nat) : Prop :=
  ∀ [Unspecified] out rows stride table n s,
    meets mc frame [] (table_rows_as layout out rows stride table n s)
      [out.ptr, rows.ptr, stride, table.ptr, n]

def table_rows_sa_contract (layout : Verus.Layout) : Prop :=
  ∀ [Unspecified] out rows stride table first n count s,
    meets mc 0 [] (table_rows_sa layout out rows stride table first n count s)
      [out.ptr, rows.ptr, stride, table.ptr + 32 * first, n, count]

def squeeze_rows_contract (form : Squeeze) (frame : Nat) : Prop :=
  ∀ [Unspecified] out stride states blocks rc,
    meets mc frame [(rc, round_constants)] (squeeze_rows form out stride states blocks)
      [out.ptr, stride, states.ptr, blocks, rc]

def permute_contract (frame : Nat) : Prop :=
  ∀ [Unspecified] a rc, meets mc frame [(rc, round_constants)] (kernel_permute a) [a, rc]

end Arm

end FrodoAsm
