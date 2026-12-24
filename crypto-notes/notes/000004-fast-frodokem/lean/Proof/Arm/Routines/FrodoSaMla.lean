import Proof.Arm.FrodoLabels
import Proof.Arm.FrodoMla

/-!
# `frodo_sa_mla`: eight columns of `S A` from AES, beside up to two permutations

The routine leaves `is_sa_tile` and `permuted`, for a table in the layout `.Mla`.
-/

namespace FrodoAsm.Arm

open trace_event Term Fused FrodoAsm.Arm.Frodo FrodoAsm.Frodo Keccak

private abbrev kernel : Shape :=
  Mla.shape true frodo_sa_mla_words sa_mla.at_to_plain sa_mla.at_round sa_mla.at_to_round
    sa_mla.at_to_state sa_mla.at_group sa_mla.at_to_group

private theorem checked : Mla.Passes kernel sa_mla.at_return := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

theorem FRODO_SA_MLA_SUBROUTINE_CORRECT (out tab rk st rc : BitVec 64) (n first p : Nat)
    (g table keys : List (BitVec 8)) (states : List (BitVec 64)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_mla_regions out tab rk st rc (stackpointer - 464#64) n p pc
      frodo_sa_mla_mc.length)
    (hfirst : first % 8 = 0 ∧ first < n) :
    calls arm Model.Arm.at_ret
      (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_sa_mla_mc ∧
        s.PC = BitVec.ofNat 64 pc ∧
        (s.registers 31#5) = stackpointer ∧
        (s.registers 30#5) = returnaddress ∧
        passes_args [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st,
          BitVec.ofNat 64 p, rc] s ∧
        load_list tab (32 * n + 256) (s.memory) = table ∧
        load_list rk 176 (s.memory) = keys ∧
        memory_words st (25 * p) (s.memory) = states ∧
        memory_words rc 24 (s.memory) = round_constants ∧
        holds_operand .Mla table g n ∧
        holds_terms .Mla table keys false n)
      (fun s => s.PC = returnaddress ∧
        holds_operand .Mla (load_list tab (32 * n + 256) (s.memory)) g n ∧
        holds_terms .Mla (load_list tab (32 * n + 256) (s.memory)) keys false n ∧
        is_sa_tile n (aes_entry keys) first g (load_list out 128 (s.memory)) ∧
        permuted states (memory_words st (25 * p) (s.memory)))
      (frame [(stackpointer - 464#64, 464), (out, 128), (st, 200 * p)]) := by
  rintro s ⟨hc, hpc, hsp, h30, hargs, rfl, rfl, rfl, hrc, hop, hte⟩
  refine returns_with_mono (fun s' ⟨h1, _, _, h2, h3⟩ => ⟨⟨h1, ?_⟩, h2⟩)
    ((Mla.call checked ⟨out, tab, rk, st, rc, _, returnaddress, n, first, p⟩ pc
      stackpointer).choose_spec rfl hal hr (by simp only; omega) s hc hpc hsp h30 hargs)
  have ht : load_list tab (32 * n + 256) (s'.memory) = _ := h3.1.tab
  rw [ht]
  exact ⟨hop, hte, (Mla.sum_sa (m := s.memory) (m' := s'.memory)
    (a := ⟨out, tab, rk, st, rc, stackpointer - 464#64, returnaddress, n, first, p⟩) hr.dim
    hfirst.1 hfirst.2 hop hte h3.1.sums :), h3.2 hrc⟩

theorem FRODO_SA_MLA_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat →
        Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (out tab rk st rc : BitVec 64) (n first p pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_mla_regions out tab rk st rc (stackpointer - 464#64) n p pc
          frodo_sa_mla_mc.length →
        first % 8 = 0 ∧ first < n →
        calls arm Model.Arm.at_ret
          (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_sa_mla_mc ∧
            s.PC = BitVec.ofNat 64 pc ∧
            (s.registers 31#5) = stackpointer ∧
            (s.registers 30#5) = returnaddress ∧
            passes_args [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st,
              BitVec.ofNat 64 p, rc] s ∧
            s.events = e)
          (fun s => s.PC = returnaddress ∧
            ∃ e2, s.events = e2 ++ e ∧
              e2 = trace_of out tab rk st rc n first p pc stackpointer returnaddress ∧
              trace_within e2
                [(stackpointer - 464#64, 464), (out, 128), (tab, 32 * n + 256), (rk, 176),
                  (st, 200 * p), (rc, 192)]
                [(stackpointer - 464#64, 464), (out, 128), (st, 200 * p)])
          (frame [(stackpointer - 464#64, 464), (out, 128), (st, 200 * p)]) := by
  refine ⟨fun out tab rk st rc n first p pc sp ra => (Mla.call checked
    ⟨out, tab, rk, st, rc, sp - 464#64, ra, n, first, p⟩ pc sp).choose, ?_⟩
  rintro e out tab rk st rc n first p pc sp ra hal hr hfirst s ⟨hc, hpc, hsp, h30, hargs, rfl⟩
  exact returns_with_mono (fun s' ⟨h1, h2, h3, h4, _⟩ => ⟨⟨h1, _, h2, rfl, h3⟩, h4⟩)
    ((Mla.call checked ⟨out, tab, rk, st, rc, _, ra, n, first, p⟩ pc sp).choose_spec rfl hal hr
      (by simp only; omega) s hc hpc hsp h30 hargs)

end FrodoAsm.Arm
