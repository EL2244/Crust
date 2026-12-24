import NistP.Cores.P384Ifma256.FlowFind
import NistP.Cores.P384Ifma256.FlowSound
import NistP.Cores.P384Ifma256.TargetSound
import NistP.Arith.Link
/-! # Lemmas for the last step -/
namespace NistP.Flow
open Isa NistP.Arith NistP.Arith.Net NistP.Arith.Glue

theorem found_sound {m N flows steps t ins res} (h : found m N flows steps t ins res = true)
    {R : Nat → List (ZMod m) → List (ZMod m) → Prop} (hR : ∀ id a b, R id a b → flowRel m flows id a b)
    {v : Nat → ZMod m} (hv : ∀ x ∈ steps, x.Holds (withPick R) v) :
    res.map (·.eval v) = t.eval ZMod.val (ins.map (·.eval v)) := by
  obtain ⟨_, h⟩ := Isa.foundOk_elim h
  split at h
  · exact realised_sound h hR hv
  · cases h

/-- A stage that acts as a chain meets the relation of the chain's flow. -/
theorem meets_chain {m i o f P} {c : Chain} (h : Refines m i o f P c.eval) (n : i.elems.length = c.nIn) :
    Meets m i o f fun a b => b = c.flow.eval ZMod.val a := fun x hx =>
  ⟨(h x hx).2.1, (h x hx).2.2.trans (Chain.flow_eval _ _ _ (by rw [Side.length_res, n])).symm⟩

/-- The relation of stage `id`: a flow, or one of the others. -/
def rel (m : Nat) (flows : List Flow) (other : Nat → List (ZMod m) → List (ZMod m) → Prop) (id : Nat) (a b : List (ZMod m)) : Prop :=
  match flows[id]? with
  | some f => b = f.eval ZMod.val a
  | none => other id a b

theorem rel_flow {m flows other} (id a b) (h : rel m flows other id a b) : flowRel m flows id a b := fun f e => by
  simpa only [rel, e] using h

theorem scalar_range {p n : Nat} (hn : n ≤ p) {d : Side} {x : List W} (h : d.InRange x) {e : Fe} {r : List Fe} (he : d.elems = e :: r)
    (hs : (e, (⟨1, n - 1⟩ : Rng)) ∈ d.sums) : 1 ≤ ((d.res p x).getD 0 0).val ∧ ((d.res p x).getD 0 0).val < n := by
  obtain ⟨a, b⟩ := h.2.1 _ hs
  simp only at a b
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e.val d.words x by omega)
  have : (d.res p x).getD 0 0 = (k : ZMod p) := by simp [Side.res, Side.vals, he, hk]
  rw [this, ZMod.val_cast_of_lt (by omega)]; omega

theorem map_var {m : Nat} (v : Nat → ZMod m) (l : List Nat) : (l.map Lin.var).map (·.eval v) = l.map v := by simp

end NistP.Flow
