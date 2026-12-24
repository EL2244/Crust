import Graupel.Trace.Proof.Calls
import Graupel.Trace.Proof.Looks
open Graupel.Proof
/-! # The copy of the first part agrees with the program -/
namespace Graupel.Trace.Same
open Graupel.Trace.Copy (gone_eq unitOf_eq cell_coeff sign_coeff)

theorem seedSum (k i) : Same (Noise.Slots.seedSum k i) (Copy.seedSum k i) := by
  unfold Copy.seedSum Noise.Slots.seedSum
  refine bind (each fun _ => ptdot ?_ zero.symm) fun _ => bind (loop (fun _ _ => bind (apply ..) fun _ => add ..) _) fun _ =>
    absorb ..
  simp only [List.map_ofFn, Function.comp_def, Constant.element]
theorem seedTrace (k i) : Same (Noise.Slots.seedTrace k i) (Copy.seedTrace k i) := by
  unfold Copy.seedTrace Noise.Slots.seedTrace
  exact bind (seedSum ..) fun _ => bind (apply ..) fun _ => bind (add ..) fun _ => rescale ..
theorem inputs : Same Noise.Slots.inputs Copy.inputs := by
  unfold Copy.inputs Noise.Slots.inputs
  exact bind (each fun _ => write rfl fun _ _ => rfl) fun k => each (seedTrace k)
theorem powers : ∀ t w, Same (Noise.Slots.powers w t) (Copy.powers w t)
  | [], _ => pure _
  | (_, _, _, _) :: t, _ => by
    unfold Copy.powers Noise.Slots.powers
    exact bind (mulSum ..) fun _ => powers t _
theorem piece (p c w j l f) : Same (Noise.Slots.piece p c w j l f) (Copy.piece p c w j l f) := by
  unfold Copy.piece Noise.Slots.piece; rw [gone_eq]
  exact bind (each fun _ => lincomb ..) fun _ => bind (lincomb ..) fun _ => mulSum ..
theorem lookUp (p c x) : Same (Noise.Slots.lookUp p c x) (Copy.lookUp p c x) := by
  unfold Copy.lookUp Noise.Slots.lookUp; rw [gone_eq]
  refine (powers ..).bind fun _ => (each fun _ => piece ..).bind fun _ => (piece ..).bind fun _ => (piece ..).bind fun _ =>
    ite ((pure _).bind fun _ => ?_) ((lincomb ..).bind fun _ => ?_) <;>
  exact (mulSum ..).bind fun _ => (piece ..).bind fun _ => mulSum ..
theorem cellWire (t x) : Same (Noise.Slots.cellWire t x) (Copy.cellWire t x) := by
  simp only [Noise.Slots.cellWire, cell_coeff]; exact lookUp ..
theorem quarter (x) : Same (Noise.Slots.quarter x) (Copy.quarter x) := by
  rw [Noise.Slots.quarter, funext sign_coeff]; exact (mul ..).bind fun _ => lookUp ..
theorem liftTable (t y) : Same (Noise.Slots.liftTable t y) (Copy.liftTable t y) := by
  unfold Copy.liftTable Noise.Slots.liftTable; rw [gone_eq]
  exact bind (widen _) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ => bind (lincomb ..) fun _ => bind (mul ..) fun _ =>
    bind (each fun _ => bind (lincomb ..) fun _ => rescale ..) fun _ => bind (rescale ..) fun _ => bind (rescale ..) fun _ =>
    bind (each fun _ => mul ..) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ =>
    bind (each fun _ => mul ..) fun _ => bind (rescale ..) fun _ => bind (rescale ..) fun _ =>
    bind (each fun _ => bind (lincomb ..) fun _ => bind (lincomb ..) fun _ => mulSum ..) fun _ => bind (mul ..) fun _ =>
    bind (mul ..) fun _ => bind (rescale ..) fun _ => bind (mulSum ..) fun _ => mulSum ..
theorem cosetProduct (c) : Same (Noise.Slots.cosetProduct c) (Copy.cosetProduct c) := by
  unfold Copy.cosetProduct Noise.Slots.cosetProduct; rw [gone_eq]
  repeat' with_reducible first
    | exact mul .. | exact apply .. | exact lincomb .. | exact rescale .. | refine bind ?_ fun _ => ?_
theorem liftSign (x) : Same (Noise.Slots.liftSign x) (Copy.liftSign x) := by
  unfold Copy.liftSign Noise.Slots.liftSign; rw [unitOf_eq]
  repeat' with_reducible first
    | exact mul .. | exact mulSum .. | exact lincomb .. | exact rescale .. | exact widen _ | exact pure _
    | refine bind ?_ fun _ => ?_
theorem signPair (u) : Same (Noise.Slots.signPair u) (Copy.signPair u) := by
  unfold Copy.signPair Noise.Slots.signPair; rw [gone_eq]
  repeat' with_reducible first
    | exact mul .. | exact mulSum .. | exact lincomb .. | exact rescale .. | exact truncate .. | exact cosetProduct _
    | exact pure _ | refine bind ?_ fun _ => ?_
end Graupel.Trace.Same
