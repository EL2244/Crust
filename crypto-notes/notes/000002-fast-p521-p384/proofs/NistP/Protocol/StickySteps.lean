import NistP.Protocol.Sticky
import NistP.Spec.Curve

/-!
# Doublings and additions are steps of the sticky zero
-/
namespace NistP.Vartime

/-- STATUS: The doubling of a `StickyOps` is a step in the sense of `sticky_run`. -/
theorem StickyOps.dbl_step {S Q A : Type*} [AddCommGroup A] (o : StickyOps S Q A) :
    StickyStep o.rel o.zero (fun s s' => s' = o.dbl s) (fun P => P + P) :=
  ⟨fun h z => h ▸ o.dbl_zero z, fun h r z z' => by subst h; exact o.dbl_exact r z z'⟩

/-- STATUS: So is its addition of a stored point. -/
theorem StickyOps.add_step {S Q A : Type*} [AddCommGroup A] (o : StickyOps S Q A) {q T} (h : o.relQ q T) :
    StickyStep o.rel o.zero (fun s s' => s' = o.add s q) (fun P => P + T) :=
  ⟨fun e z => e ▸ o.add_zero q z, fun e r z z' => by subst e; exact o.add_exact r h z z'⟩

/-- `sticky_run` on a curve: from `G`, a doubling and an addition of `G` give `3 G` if `Z` is not zero. -/
theorem sticky_run_three (C : Curve) :
    let o := jacobianOps (-3 : C.F) (C.b : C.F)
    let s := o.add (o.dbl (C.gx, C.gy, 1)) (C.gx, C.gy)
    ¬ o.zero s → o.rel s (C.G + C.G + C.G) := fun z =>
  (sticky_run (steps := [(_, _), (_, _)])
    (List.forall_mem_cons.2 ⟨(jacobianOps (-3 : C.F) (C.b : C.F)).dbl_step, List.forall_mem_cons.2
      ⟨(jacobianOps (-3 : C.F) (C.b : C.F)).add_step (q := (C.gx, C.gy)) (T := C.G) C.G_isAff, nofun⟩⟩)
    ⟨_, rfl, _, rfl, rfl⟩ z).2 C.G (by simpa [jacobianOps] using C.G_isAff)

end NistP.Vartime
