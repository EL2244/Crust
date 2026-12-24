import Spec.Contracts
import Witness.Caller
import Proof.Model.Memory

/-!
# What the contract claims give a caller

As `ArmClaims.lean`, for the statements of `Spec/Contracts.lean`: at all addresses, a call on slices
that are apart returns with the `ensures`, and keeps the caller's registers and all other memory. All
calls with these arguments and addresses have the same events, inside the slices, tables and stack.
-/

namespace FrodoAsm.Witness.ContractClaims

open Keccak Verus Caller Isa.Core

/-- The regions of tables of constants. -/
def places (tables : List Table) : List Region := tables.map fun t => (t.1, 8 * t.2.length)

/-- The `requires` and the tables hold. -/
def Holds (c : Contract) (tables : List Table) (m : Memory) : Prop :=
  c.requires m ∧ ∀ t ∈ tables, memory_words t.1 t.2.length m = t.2

def Gives (p : Cpu) (mc : List (BitVec 8)) (k : Nat) (tables : List Table) (c : Contract)
    (args : List (BitVec 64)) : Prop :=
  ∀ pc sp ra s, Call p mc args pc sp ra s → Holds c tables s.mem →
    let ws := c.writes ++ [(sp - N k, k)]
    let slot := (sp, p.pop.toNat)
    ws.Pairwise no_overlap →
    (∀ w ∈ ws, ∀ r ∈ (pc, mc.length) :: slot :: (c.reads ++ places tables), no_overlap r w) →
    Returns p ws sp ra (fun t _ => c.ensures s.mem t.mem) s ∧
      ∃ E, ∀ u, Call p mc args pc sp ra u → Returns p ws sp ra
        (fun _ es => es = E ∧ inbounds es (slot :: (ws ++ c.reads ++ places tables)) ws) u

variable {mc : List (BitVec 8)} {k : Nat} {tables : List Table} {c : Contract}
  {args : List (BitVec 64)}

theorem gives {v p} (hv : Serves v p) (pop : v.pop = p.pop.toNat) (h : meets v mc k tables c args) :
    Gives p mc k tables c args := fun pc sp ra _ call hm hw hr =>
  let ⟨value, E, safe⟩ := h pc sp ra _ ⟨hm.1, hm.2, hw, pop ▸ hr⟩
  ⟨returns_of_correct hv value call rfl, E, fun _ call => pop ▸ returns_of_safe hv safe call⟩

namespace X86

open FrodoAsm.X86

variable [Unspecified]

theorem of_sample_contract_x86 (h : sample_contract mc) (x table) :
    Gives x86 mc 0 [] (sample x table) [x.ptr, table, N x.len] :=
  gives x86_served rfl (h x table)

theorem of_aes_as_contract {form} (h : aes_as_contract mc form) (out st rk stream scratch n blocks rate) :
    Gives x86 mc 144 [] (aes_as form out st rk stream scratch n blocks rate)
      [out.ptr, st.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32] :=
  gives x86_served rfl (h out st rk stream scratch n blocks rate)

theorem of_aes_sa_contract {form} (h : aes_sa_contract mc form) (out s rk stream scratch n blocks rate) :
    Gives x86 mc 144 [] (aes_sa form out s rk stream scratch n blocks rate)
      [out.ptr, s.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32] :=
  gives x86_served rfl (h out s rk stream scratch n blocks rate)

theorem of_sponge2_contract (h : sponge2_contract mc) (states input out blocks rin rout table) :
    Gives x86 mc 0 [(table, sponge2_table)] (sponge2 states input out blocks rin rout)
      [states, table, input.ptr, out.ptr, blocks, rin ||| rout <<< 16] :=
  gives x86_served rfl (h states input out blocks rin rout table)

theorem of_shake_rows_contract {form} (h : shake_rows_contract mc form k) (out seed first blocks stride rc) :
    Gives x86 mc k [(rc, round_constants)] (shake_rows form out seed first blocks stride)
      [out.ptr, seed, rc, first, blocks, stride] :=
  gives x86_served rfl (h out seed first blocks stride rc)

theorem of_rows_as_contract {form} (h : rows_as_contract mc form) (out st rows n stride count) :
    Gives x86 mc 0 [] (rows_as form out st rows n stride count)
      [out.ptr, st.ptr, rows.ptr, n, stride, count] :=
  gives x86_served rfl (h out st rows n stride count)

theorem of_rows_sa_contract {form} (h : rows_sa_contract mc form) (out s first rows n stride) :
    Gives x86 mc 0 [] (rows_sa form out s first rows n stride)
      [out.ptr, s.ptr + 2 * first, rows.ptr, n, stride] :=
  gives x86_served rfl (h out s first rows n stride)

theorem of_permute_contract_x86 (h : permute_contract mc k) (a rc) :
    Gives x86 mc k [(rc, round_constants)] (kernel_permute a) [a, rc] :=
  gives x86_served rfl (h a rc)

theorem of_permute_pair_contract (h : permute_pair_contract mc) (a rc counts) :
    Gives x86 mc 832 [(rc, round_constants), (counts, keccak_pair_counts)] (kernel_permute_pair a)
      [a, rc, counts] :=
  gives x86_served rfl (h a rc counts)

end X86

namespace Arm

open FrodoAsm.Arm

variable [Unspecified]

theorem of_sample_contract_arm (h : sample_contract mc) (x table) :
    Gives arm mc 0 [] (sample x table) [x.ptr, N x.len, table] :=
  gives arm_served rfl (h x table)

theorem of_prepare_contract {layout} (h : prepare_contract mc layout) (table s rk n by_column) :
    Gives arm mc 0 [] (prepare layout table s rk n by_column)
      [table.ptr, s.ptr, rk, n, if by_column then 65536#64 else 1#64] :=
  gives arm_served rfl (h table s rk n by_column)

theorem of_sa_tile_contract {layout} (h : sa_tile_contract mc layout) (out table rk n first states s rc) :
    Gives arm mc 464 [(rc, round_constants)] (sa_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, N (states.len / 25), rc] :=
  gives arm_served rfl (h out table rk n first states s rc)

theorem of_as_tile_contract {layout} (h : as_tile_contract mc layout) (out table rk n first states s rc) :
    Gives arm mc 464 [(rc, round_constants)] (as_tile layout out table rk n first states s)
      [out.ptr, table.ptr, rk, n, first, states.ptr, N (states.len / 25), rc] :=
  gives arm_served rfl (h out table rk n first states s rc)

theorem of_table_rows_as_contract {layout} (h : table_rows_as_contract mc layout k) (out rows stride table n s) :
    Gives arm mc k [] (table_rows_as layout out rows stride table n s)
      [out.ptr, rows.ptr, stride, table.ptr, n] :=
  gives arm_served rfl (h out rows stride table n s)

theorem of_table_rows_sa_contract {layout} (h : table_rows_sa_contract mc layout)
    (out rows stride table first n count s) :
    Gives arm mc 0 [] (table_rows_sa layout out rows stride table first n count s)
      [out.ptr, rows.ptr, stride, table.ptr + 32 * first, n, count] :=
  gives arm_served rfl (h out rows stride table first n count s)

theorem of_squeeze_rows_contract {form} (h : squeeze_rows_contract mc form k) (out stride states blocks rc) :
    Gives arm mc k [(rc, round_constants)] (squeeze_rows form out stride states blocks)
      [out.ptr, stride, states.ptr, blocks, rc] :=
  gives arm_served rfl (h out stride states blocks rc)

theorem of_permute_contract_arm (h : permute_contract mc k) (a rc) :
    Gives arm mc k [(rc, round_constants)] (kernel_permute a) [a, rc] :=
  gives arm_served rfl (h a rc)

end Arm

/-- The region of a slice has its entries and no more. -/
theorem slice_region_entries (x : Slice) : u8.region x = (x.ptr, x.len) ∧ u64.region x = (x.ptr, x.len * 8) := by
  simp [u8.region, u64.region, Nat.mul_comm]

/-- Outside their ranges the definitions give the unspecified value at the same arguments. -/
theorem unspecified_outside_ranges [U : Unspecified] (x : Int) (s : Seq u8) :
    div x 0 = U.div_zero x ∧ mod x 0 = U.mod_zero x ∧ asNat (-2) = U.asNat (-2) ∧
      asU 8 (-1) = U.asU 8 (-1) ∧ asU 8 256 = U.asU 8 256 ∧ Seq.subrange s 2 1 = U.subrange s 2 1 ∧
      Seq.subrange s (-1) 0 = U.subrange s (-1) 0 ∧ Seq.subrange [x] 0 2 = U.subrange [x] 0 2 ∧
      Seq.index s (-1) = U.index 0 (-1) ∧ Seq.index [x] 2 = U.index 1 2 ∧ Seq.update s (-1) 0 = s := by
  simp [div, mod, asNat, asU, Seq.subrange, Seq.index, Seq.update]

end FrodoAsm.Witness.ContractClaims
