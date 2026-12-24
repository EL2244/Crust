import Sylvanite.Proof.Leak.Said.Tokens
import Sylvanite.Proof.Impl.Tokens.Mac
import Sylvanite.Spec.Claims.Call
import Sylvanite.Gen.Tokens.Early
/-! The row `check` of the claim ct with early.check (early.rs) in place of mac.check: the simulator finds the trace, and the row is false. -/
open Aeneas Aeneas.Std Result sylvanite_tokens sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
simulate early.check
open Of.sylvanite_tokens

noncomputable def row (words : Option (Array U8 32#usize × Slice U8 × Slice U8 → Tape)) : Claim.Calls :=
  ⟨fun (_ : PUnit) => Claim.Call.mk (fun (k, m, t) => early.check k m t) (fun (k, m, t) => (lenS m, lenS t)) id
    (fun (k, m, t) => early.check.tr Of.shake.tr k m t) (fun (k, m, t) => early.check.sim Of.shake.tr Of.shake.sim k m t) words⟩

sim_theorem simulated : SimulatesTo (X := Array U8 32#usize × Slice U8 × Slice U8) (fun (k, m, t) => (lenS m, lenS t)) id
  (fun (k, m, t) => early.check k m t) (fun (k, m, t) => early.check.tr Of.shake.tr k m t)
  (fun (k, m, t) => early.check.sim Of.shake.tr Of.shake.sim k m t)
theorem accepted : (row none).ConstantTime := fun _ => ⟨simulated, nofun⟩

/-- On the right tag, one verdict for each byte. -/
theorem bytewise (a : Slice U8) (n : ℕ) (i : Usize) (h : i.val + n = a.length) :
    ∃ xs, Iter (fun (ok, i) => early.agree_loop.body a a ok i) (true, i) xs true ∧
      (xs.flatMap fun s => pubs (early.agree_loop.body.tr a a s.1 s.2)) = List.replicate n [0] := by
  induction n generalizing i with
  | zero =>
    have c : ¬ i < a.len := by scalar_tac
    refine ⟨_, .done (by simp only [early.agree_loop.body, if_true, if_neg c]), (List.append_nil _).trans ?_⟩
    show pubs (early.agree_loop.body.tr a a true i) = _
    read_marks []; simp only [if_neg c, if_true, List.replicate_zero]
  | succ n ih =>
    have c : i < a.len := by scalar_tac
    obtain ⟨j, e, hj⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨s, f, -⟩ := WP.spec_imp_exists
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i, j⟩ a (by scalar_tac) (by scalar_tac))
    have f : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) a ⟨i, j⟩ = ok s := f
    obtain ⟨xs, it, w⟩ := ih j (by scalar_tac)
    refine ⟨_, .cont (by simp only [early.agree_loop.body, if_true, if_pos c, e, f, ct_eq_eq, bind_tc_ok, decide_true]) it, ?_⟩
    rw [List.flatMap_cons, w]
    refine congrArg (· ++ _) (?_ : pubs (early.agree_loop.body.tr a a true i) = [[0]])
    read_marks []; simp only [if_pos c, if_true, e, f, given_ok, differ]

theorem refused : ¬ (row (some fun (k, m, t) => Says.Tokens.check k m t)).ConstantTime := fun h => by
  let k := Array.repeat 32#usize 0#u8
  letI := Hashing.shake
  obtain ⟨a, e, -⟩ := WP.spec_imp_exists (Impl.Tok.mac_spec k k.to_slice)
  have e : mac.mac k k.to_slice = ok a := e
  obtain ⟨xs, it, w⟩ := bytewise a.to_slice a.to_slice.length 0#usize (by simp)
  have run : early.check k k.to_slice a.to_slice = ok true := by
    simp only [early.check, e, lift, bind_tc_ok, early.agree, decide_true]; exact it.loop
  have := (h ⟨⟩).2 _ rfl (k, k.to_slice, a.to_slice) _ run
  have t : pubs (early.check.tr Of.shake.tr k k.to_slice a.to_slice) = List.replicate a.to_slice.length [0] := by
    read_marks [early.agree_loop.body]
    simp only [e, given_ok, decide_true]; exact (each_iter it).trans w
  simp [row, t, Says.Tokens.check, e, differ] at this

end Sylvanite.Leak.Said
#print axioms Sylvanite.Leak.Said.accepted
#print axioms Sylvanite.Leak.Said.refused
