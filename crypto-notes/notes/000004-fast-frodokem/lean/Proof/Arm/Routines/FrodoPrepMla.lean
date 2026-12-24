import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoPrep

/-!
# `frodo_prep_mla`: `_CORRECT` and `_SAFE`

The routine lays out the table of the products with `MLA`.
-/

namespace FrodoAsm.Arm

open Term Prep FrodoAsm.Frodo

private theorem call : Call .Mla frodo_prep_mla_words := fun a pc ha hn => by
  refine ((loop (lay := .Mla) ha hn (top := Frodo.prep_mla.at_loop)
    (br := Frodo.prep_mla.at_to_loop) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (Seg.imp fun _ s0 s _ h => ?_)).trans
    (Seg.ret ha (by decide +kernel) a.ra)
  have hn8 : 8 * (a.n / 8) = a.n := by unfold valid_n at hn; omega
  exact ⟨(h.kept.1 30#5 (by decide)).trans h.entry.ra, h.kept, hn8 ▸ h.table, nofun⟩

theorem FRODO_PREP_MLA_SUBROUTINE_CORRECT (table s rk : BitVec 64) (n : Nat) (by_column : Bool)
    (S RK : List (BitVec 8)) (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hal : aligned 16 stackpointer)
    (hr : frodo_prep_regions table s rk n pc frodo_prep_mla_mc.length) (hs : all_small S) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_prep_mla_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [table, s, rk, BitVec.ofNat 64 n, if by_column then 65536#64 else 1#64] st ∧
        load_list s (16 * n) (st.memory) = S ∧
        load_list rk 176 (st.memory) = RK)
      (fun st => st.PC = returnaddress ∧
        holds_operand .Mla (load_list table (32 * n + 256) (st.memory)) S n ∧
        holds_terms .Mla (load_list table (32 * n + 256) (st.memory)) RK by_column n)
      (frame [(table, 32 * n + 256)]) :=
  correct call table s rk n by_column S RK pc stackpointer returnaddress hal hr hs

theorem FRODO_PREP_MLA_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (table s rk step : BitVec 64) (n pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_prep_regions table s rk n pc frodo_prep_mla_mc.length →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_prep_mla_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [table, s, rk, BitVec.ofNat 64 n, step] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of table s rk n pc returnaddress ∧
              trace_within e2 [(table, 32 * n + 256), (s, 16 * n), (rk, 176)]
                [(table, 32 * n + 256)])
          (frame [(table, 32 * n + 256)]) :=
  safe call

end FrodoAsm.Arm
