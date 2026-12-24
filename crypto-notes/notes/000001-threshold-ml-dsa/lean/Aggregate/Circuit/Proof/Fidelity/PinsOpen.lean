import Aggregate.Circuit.Proof.Fidelity.OpenPinB
import Aggregate.Circuit.Statement.Fidelity.ParameterMeaning
open Aggregate.Iop.Fidelity.Opening

namespace Aggregate.Iop.Fidelity.PinsTie

open Aggregate.Iop.Fidelity.Pins Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K)

def ScheduleStmt : Prop :=
  ∀ x ∈ classes, ∀ (each : Bool) (Z : Statement), x.Has Z → Z.ids₁ = ids₁ →
    Sized x.c.sched (x.cls each) Z ∧
    ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), (∀ n < 2 ^ 64, X.wd n = Fields.word n) →
      Fits X x.c.sched (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃

theorem schedule_all : ScheduleStmt := by
  rintro x hx each ⟨P, M, i, l, msg⟩ ⟨rfl, bm, s, rfl⟩ rfl
  have hm : (x.c, x.pins, x.tabs) ∈ [c8, c10, c12].zip pinnedClasses := by
    simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [pinnedClasses]
  exact ⟨pinned_sized _ hm { l with bm := bm } s msg (x.cls each) rfl rfl rfl,
    fun R _ _ X h => pinned_fits R X h _ hm { l with bm := bm } s msg⟩

end Aggregate.Iop.Fidelity.PinsTie
