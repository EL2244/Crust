-- Split by tools-kernel/intree.py.
import NistP.Routines.A64.Base521.Base
import NistP.Routines.A64.Base521.Reads
import NistP.Cores.P521A64.Odd
import NistP.Arith.NetFind
import NistP.Routines.A64.Base521.Model
import NistP.Cert.Field.Cores521
import NistP.Routines.A64.Base521.MainData
import NistP.Routines.A64.Base521.Mainx0
import NistP.Routines.A64.Base521.Mainx1
import NistP.Routines.A64.Base521.Mainx2
/-! # `[k]G` on P-521, AArch64: the function `fastp521_core_base_a64_v2_large` -/
namespace NistP.Routines.A64.Base521
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Cores.P521Comb NistP.Cores
open NistP.Models.P521A64 (PickSigned)
set_option maxRecDepth 100000

theorem fn_eq (i : Nat) {f : Fn} (h : table[i]? = some (some f)) : calls.fn i = f.eval calls :=
  funext fun x => (implements i f h x).1

theorem impl (i : Nat) {f : Fn} (h : table[i]? = some (some f)) : Impl calls i f :=
  ⟨fun x => (implements i f h x).1, fun x => (implements i f h x).2.1⟩

theorem shape : code.pick.fn = pickFn 0 9 looks.length ∧ code.select.fn = selectFn ∧ P521A64.oddIs signs code.odd.fn = true := by cert_decide

/-- The first part delivers, in canonical limbs, the affine points that the teeth select. -/
theorem pick_ok : Meets P521.p (baseIn P521.n fmt521) (rowsOut looks.length) (calls.fn 10)
    fun a b => (0 < (a.getD 0 0).val ∧ (a.getD 0 0).val < P521.n) ∧ PickSigned signs looks a b := by
  rw [fn_eq 10 rfl, shape.1]
  refine pick_meets (by decide) (by rw [fn_eq 0 rfl]; exact P521A64.odd_ok shape.2.2 _) (shape.2.1 ▸ fn_eq (f := code.select.fn) 9 rfl)
    (select_sound tables_ok (fronts := fronts) (reads := reads) (backs := backs) (fun s hs => ?_) (fun s hs => ?_) fronts_ok (fun s hs => ?_) fun s hs => ?_) <;> interval_cases s <;>
    simp only [fronts, reads, backs, List.getD_cons_zero, List.getD_cons_succ]
  exacts [fn_eq 1 rfl, fn_eq 3 rfl, fn_eq 5 rfl, fn_eq 7 rfl, fn_eq 2 rfl, fn_eq 4 rfl, fn_eq 6 rfl, fn_eq 8 rfl, spread0, spread1, spread2, spread3, back0, back1, back2, back3]

theorem net_ok : checkFn params521.p sides net.2.2 (baseIn params521.n fmt521) (looseOut 3 fmt521) code.core_2.fn
    net.1 net.2.1 = true := by cert_decide
theorem progs_ok : comb.progsOk = true := by cert_decide
theorem steps_ok : ∀ τ, comb.stepsOk net.1 net.2.1 τ = true := by cert_decide

theorem stage_ok (id : Nat) (i o : Side) (h : sides[id]? = some (i, o)) : Meets P521.p i o (calls.fn id) (rel id) := by
  have e : side id = (i, o) := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    simpa [sides] using h2
  unfold side at e
  unfold rel
  split_ifs at e ⊢ <;> cases e <;> subst_vars
  · exact pick_ok.mono fun _ _ _ _ h => h.2
  · rw [fn_eq 12 rfl]; exact (first.refines calls).meets
  · rw [fn_eq 13 rfl]; exact (column.refines calls).meets
  · rw [fn_eq 14 rfl]; exact (last.refines calls).meets
  · rw [fn_eq 11 rfl]; exact (opened.refines calls).meets
  · exact fun x _ => ⟨by simp [Side.InRange], trivial⟩

theorem core_fn : CoreBase P521 fmt521 (code.core_2.fn.eval calls) := fun x hx =>
  have h := checkFn_sound net_ok stage_ok x hx
  have k := (pick_ok x hx).2.1
  ⟨h.1, Comb.sound progs_ok steps_ok
    ⟨fun _ _ h => h, fun a _ l h => (Chain.flat_eval _ a l).trans h.symm, fun a _ l h => (Chain.flat_eval _ a l).trans h.symm,
      fun a _ l h => (Chain.flat_eval _ a l).trans h.symm, fun a _ l h => (Chain.flat_eval _ a l).trans h.symm⟩ (Side.length_res ..) h.2 k.1 k.2⟩

-- CERT fastp521_core_base_a64_v2_large whole correct,constant-time,safe,abi NistP.Routines.A64.Base521.layer
/-- STATUS: `fastp521_core_base_a64_v2_large`, called by the procedure call standard of AArch64, touches only its buffers, its stack and its
tables, runs in constant time, and for every scalar `1 ≤ k < n` writes Jacobian coordinates of `[k]G` on P-521, with `Z ≠ 0` and loose limbs.
Buffers that are written overlap no other buffer. -/
theorem layer : Isa.A64.Layer prog "fastp521_core_base_a64_v2_large" code.core.sig false Shell.P521.CoreBaseJac :=
  code.core.layer (impl 0 rfl) (impl 1 rfl) (impl 2 rfl) (impl 3 rfl) (impl 4 rfl) (impl 5 rfl) (impl 6 rfl) (impl 7 rfl) (impl 8 rfl) (impl 9 rfl) (impl 10 rfl) (impl 12 rfl) (impl 11 rfl) (impl 13 rfl) (impl 14 rfl)
    (pre 16 _ rfl) (Shell.P521.coreBase core_fn)

end NistP.Routines.A64.Base521
