import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoPrep

/-!
# `frodo_prep_dot`: `_CORRECT` and `_SAFE`

The routine lays out the table of the products with `SDOT`.
-/

namespace FrodoAsm.Arm

open Term Prep FrodoAsm.Frodo

/-- The region of the last block: the end of the table. -/
private def tailL : List Region := [⟨.x 0, 0, 256, true⟩]

/-- What the last block leaves: the sums, 128 times. -/
private def tailW : Want where
  xs := keptX
  qs := keptQ
  cq := [(0, 240, .opq .shl16 7 (op .uzp1h (.q 28) (.q 29)) (.c 0) (.c 0))]

private theorem lane8_low (x : BitVec 128) (l : Nat) :
    lane8 x (2 * l) = (laneS x l).setWidth 16 := by
  refine BitVec.eq_of_getLsbD_eq fun z hz => ?_
  simp [lane8, laneS, hz, show z < 32 by omega, ← Nat.mul_assoc]

private theorem call : Call .Dot frodo_prep_dot_words := fun a pc ha hn => by
  have hn8 : 8 * (a.n / 8) = a.n ∧ 256 * (a.n / 8) = 32 * a.n := by unfold valid_n at hn; omega
  have hps : Parts a.ts [(0, 32 * a.n)] tailL :=
    ⟨rfl, List.forall_mem_singleton.2 ⟨Nat.zero_lt_succ _, Nat.le_refl _, fun _ => rfl⟩,
      List.pairwise_singleton _ _⟩
  refine ((loop (lay := .Dot) ha hn (top := Frodo.prep_dot.at_loop)
    (br := Frodo.prep_dot.at_to_loop) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (Seg.block (hi := Frodo.prep_dot.at_return) (chk := tailW.ok tailL)
      ha (by decide +kernel) _ hps (fun _ s0 s _ h => ?_)
      fun _ s0 s σ s' _ h hchk haft => ?_)).trans
    (Seg.ret ha (by decide +kernel) a.ra)
  · exact ⟨h.kept.1 31#5 (by decide) ▸ h.entry.sp,
      List.forall_mem_singleton.2 ((hn8.2 ▸ h.x0).symm.trans (BitVec.add_zero _).symm)⟩
  · obtain ⟨hx, hq, -, hc, -⟩ := haft.got hchk
    have hk := kept_of_got h.kept hx hq
    refine ⟨(hk.1 30#5 (by decide)).trans h.entry.ra, hk,
      (hn8.1 ▸ h.table).kept ha hps haft (Nat.le_refl _) (by omega)
        (List.forall_mem_singleton.2 fun _ => Nat.le_refl _), fun _ k hk8 => ?_⟩
    have hcell := hc _ List.mem_cons_self
    simp only [op, T.eval, St.env, show Term.place (addrs_of a.ts [(0, 32 * a.n)]) 0 240 =
      a.table + BitVec.ofNat 64 (32 * a.n) + BitVec.ofNat 64 240 from rfl] at hcell
    have hlane := congrArg (lane8 · k) hcell
    have hsum := (h.sums rfl).2
    rw [hn8.1] at hsum
    simp only [FQ.lane8_shl16 _ _ _ _ _ hk8, FQ.lane8_uzp1h _ _ _ _ _ hk8, lane8_low,
      shiftLeft_seven] at hlane
    have hload := extract_load (N := 128) (K := 16) (n := 16) (k := 2)
      (a.table + BitVec.ofNat 64 (32 * a.n) + BitVec.ofNat 64 240) s'.mem (2 * k) rfl rfl (by omega)
    rw [show 2 * (16 * a.n + 120 + k) = 32 * a.n + 240 + 2 * k by omega, ← add_ofNat_add_ofNat,
      ← add_ofNat_add_ofNat]
    rw [← Nat.mul_assoc] at hload
    refine hload.symm.trans ((BitVec.setWidth_eq _).symm.trans (hlane.trans (congrArg _ ?_)))
    split
    · exact (hsum 0 k (by decide) (by omega)).trans (by rw [Nat.mul_zero, Nat.zero_add])
    · exact (hsum 1 (k - 4) (by decide) (by omega)).trans
        (by rw [show 4 * 1 + (k - 4) = k by omega])

theorem FRODO_PREP_DOT_SUBROUTINE_CORRECT (table s rk : BitVec 64) (n : Nat) (by_column : Bool)
    (S RK : List (BitVec 8)) (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hal : aligned 16 stackpointer)
    (hr : frodo_prep_regions table s rk n pc frodo_prep_dot_mc.length) (hs : all_small S) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_prep_dot_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [table, s, rk, BitVec.ofNat 64 n, if by_column then 65536#64 else 1#64] st ∧
        load_list s (16 * n) (st.memory) = S ∧
        load_list rk 176 (st.memory) = RK)
      (fun st => st.PC = returnaddress ∧
        holds_operand .Dot (load_list table (32 * n + 256) (st.memory)) S n ∧
        holds_terms .Dot (load_list table (32 * n + 256) (st.memory)) RK by_column n)
      (frame [(table, 32 * n + 256)]) :=
  correct call table s rk n by_column S RK pc stackpointer returnaddress hal hr hs

theorem FRODO_PREP_DOT_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (table s rk step : BitVec 64) (n pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_prep_regions table s rk n pc frodo_prep_dot_mc.length →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_prep_dot_mc ∧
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
