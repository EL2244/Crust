import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Spec.Claims.Call
import Meta.Simulate
import Meta.Instrument
/-! `Simulates` can fail, also where `LeaksOnly` holds. -/
open Aeneas Aeneas.Std Result sylvanite_core
namespace Sylvanite.Leak.Witness

/-- The division in `packed_words` shows the count. -/
theorem packed_words : ¬ Simulates (fun _ : Usize => ()) (pack.packed_words 1#u32)
    (Of.sylvanite_core.pack.packed_words.tr 1#u32) (Of.sylvanite_core.pack.packed_words.sim 1#u32) := fun h => by
  have run (n : Usize) (hn : n.val ≤ 1) : ∃ a, pack.packed_words 1#u32 n = ok a ∧
      Of.sylvanite_core.pack.packed_words.tr 1#u32 n = [.op, .op, .op, .see [(n.val + 63 : ℕ), 64]] := by
    obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists (Usize.mul_spec (x := n) (y := UScalar.cast .Usize 1#u32) (by scalar_tac))
    obtain ⟨j, ej, hj⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 63#usize) (by scalar_tac))
    obtain ⟨k, ek, -⟩ := WP.spec_imp_exists (Usize.div_spec j (y := 64#usize) (by scalar_tac))
    refine ⟨k, by simp [pack.packed_words, lift, ei, ej, ek], ?_⟩
    simp [Of.sylvanite_core.pack.packed_words.tr, Tr.seq, lift, ei, ej, Prim.HDiv.hDiv, Obs.obs, hi, hj]
  obtain ⟨a, ea, ta⟩ := run 0#usize (by simp)
  obtain ⟨b, eb, tb⟩ := run 1#usize (by simp)
  obtain ⟨F, hF⟩ := h.leaksOnly
  have := (hF _ _ ea).trans ((congrArg (F ()) (by rw [ta, tb]; rfl)).trans (hF _ _ eb).symm)
  simp [ta, tb] at this

/-- Declassifies a one-to-one function of `s`, then branches on `s`; with the trace and the simulator
that `instrument` and `simulate` give for such code. -/
def f (s : Bool) : Result Bool := sylvanite_ct.public_bool (!s) >>= fun v => if s then ok v else ok true
def t (s : Bool) : Trace := Tr.seq (Prim.sylvanite_ct.public_bool (!s)) (sylvanite_ct.public_bool (!s)) fun _ =>
  if s then Tr.arm 0 [.op] else Tr.arm 1 [.op]
def sim (s : Bool) : Sim Bool := Sim.public_bool.bind fun v =>
  if s then .arm 0 (.prim (ok v) [.op]) else .arm 1 (.prim (ok true) [.op])

theorem leaksOnly : LeaksOnly (fun _ => ()) f t :=
  ⟨fun _ p => t (p = [[0]]), fun s _ _ => by
    cases s <;> simp [t, Tr.seq, Tr.arm, pubs, Prim.sylvanite_ct.public_bool, sylvanite_ct.public_bool]⟩

theorem not_simulates : ¬ Simulates (fun _ => ()) f t sim := fun h => by
  obtain ⟨b, e⟩ := h true false false rfl (by simp [f, sylvanite_ct.public_bool])
  simp [t, sim, Tr.seq, Tr.arm, pubs, Prim.sylvanite_ct.public_bool, sylvanite_ct.public_bool, Sim.bind,
    Sim.public_bool, Sim.next, Sim.arm, Sim.onTrace, Sim.prim] at e

theorem not_simulatesTo : ¬ SimulatesTo (fun _ => ()) (fun _ => ()) f t sim := fun h => by
  obtain ⟨b, e, -⟩ := h true false false rfl (by simp [f, sylvanite_ct.public_bool])
  simp [t, sim, Tr.seq, Tr.arm, pubs, Prim.sylvanite_ct.public_bool, sylvanite_ct.public_bool, Sim.bind,
    Sim.public_bool, Sim.next, Sim.arm, Sim.onTrace, Sim.prim] at e

/-- A secret result is not found from the view. -/
theorem secret_result : ¬ SimulatesTo (fun _ : Bool => ()) id ok (fun _ => []) fun s => .prim (ok s) [] := fun h => by
  obtain ⟨b, e, rfl⟩ := h true false true rfl rfl
  simp [Sim.prim, pubs] at e

/-- A call that declassifies its secret has a simulator, and the claim refuses it if the row states no such value. -/
theorem unstated_word : let row (words) : Claim.Calls := ⟨fun _ : PUnit => Claim.Call.mk sylvanite_ct.public_bool (fun _ => ()) id
      Prim.sylvanite_ct.public_bool (fun _ => Sim.public_bool) words⟩
    (row none).ConstantTime ∧ ¬ (row (some fun _ => [])).ConstantTime :=
  ⟨fun _ => ⟨fun x _ _ _ e => ⟨x, by cases x <;> rfl, (Result.ok_injective e).symm⟩, nofun⟩,
    fun h => nomatch (h ⟨⟩).2 _ rfl true true rfl⟩

/-- Indices, shift amounts, both operands of `/` and `%`, the outcome of `?`, sizes and calls show in the trace. -/
theorem prims_show :
    (∀ (v : Slice U8), Prim.Slice.index_usize v 0#usize ≠ Prim.Slice.index_usize v 1#usize) ∧
    (∀ (v : alloc.vec.Vec U8) i, Prim.alloc.vec.Vec.index i v 0#usize (O := U8) ≠ Prim.alloc.vec.Vec.index i v 1#usize) ∧
    (∀ x : U64, Prim.HShiftLeft.hShiftLeft (γ := Result U64) x 0#u32 ≠ Prim.HShiftLeft.hShiftLeft (γ := Result U64) x 1#u32) ∧
    (∀ x : U64, Prim.HShiftRight.hShiftRight (γ := Result U64) x 0#u32 ≠ Prim.HShiftRight.hShiftRight (γ := Result U64) x 1#u32) ∧
    Prim.HMod.hMod (γ := Result U64) 0#u64 3#u64 ≠ Prim.HMod.hMod (γ := Result U64) 1#u64 3#u64 ∧
    Prim.HMod.hMod (γ := Result U64) 1#u64 2#u64 ≠ Prim.HMod.hMod (γ := Result U64) 1#u64 3#u64 ∧
    Prim.HDiv.hDiv (γ := Result U64) 0#u64 3#u64 ≠ Prim.HDiv.hDiv (γ := Result U64) 1#u64 3#u64 ∧
    Prim.HDiv.hDiv (γ := Result U64) 1#u64 2#u64 ≠ Prim.HDiv.hDiv (γ := Result U64) 1#u64 3#u64 ∧
    Prim.core.result.Result.Insts.CoreOpsTry.branch (.Ok () : core.result.Result Unit Unit) ≠
      Prim.core.result.Result.Insts.CoreOpsTry.branch (.Err () : core.result.Result Unit Unit) ∧
    Prim.alloc.vec.Vec.with_capacity U8 1 0#usize ≠ Prim.alloc.vec.Vec.with_capacity U8 1 1#usize ∧
    (∀ c (s a b : Slice U8), Prim.core.slice.Slice.copy_from_slice c s a = Prim.core.slice.Slice.copy_from_slice c s b →
      a.val.length = b.val.length) ∧
    Tr.call [] = [.call, .ret] := by
  simp +contextual [Prim.Slice.index_usize, Prim.alloc.vec.Vec.index, Prim.HShiftLeft.hShiftLeft, Prim.HShiftRight.hShiftRight, Prim.HDiv.hDiv,
    Prim.HMod.hMod, Prim.core.result.Result.Insts.CoreOpsTry.branch, Prim.alloc.vec.Vec.with_capacity,
    Prim.core.slice.Slice.copy_from_slice, Tr.call, Obs.obs]

end Sylvanite.Leak.Witness
