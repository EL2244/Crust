import Shamir.Protocol.CoupleBasic
import Shamir.Protocol.Basic
/-! The offsets lie on H and in the right fields. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)

theorem fitStep : FitStep := by
  intro n G R C P D hw x c g s hx
  have lw := g.lawsH
  have mask {r} {t : Nat} {p} (e : (R.op r).products[t]? = some p) (m : p.masked = true) : hw (.mask p.name) = sum (diff R hw r p) := by
    simpa [outWire, m] using s.made r p (List.mem_of_getElem? e)
  refine ⟨fun r t i => ?_, fun r t i => ?_, fun r t => ?_, hx⟩
  · simp only [theta]
    cases e : R.op r with
    | layer ps k v u =>
      simp only [Op.draws, results, List.getElem?_map]
      cases (ordinary ps)[t]? with
      | none => simp
      | some p => cases h : R.H i <;> simp [proj_diff, diff_out lw, h]
    | draw l u =>
      simp only [Op.draws]
      cases l[t]? with
      | none => simp
      | some it =>
        cases h : R.H i
        · simp [oall_out lw h]
        · simp
    | _ => simp [Op.draws]
  · simp only [theta]
    cases e : (R.op r).products[t]? with
    | none => simp
    | some p =>
      cases m : p.masked
      · simp [m]
      · cases h : R.H i
        · simp [diff_out lw h, spread_out lw h]
        · simp [m, Subfield.proj_add, proj_diff, proj_spread, mask e m, proj_sum_diff]
  · simp only [theta]
    cases e : (R.op r).products[t]? with
    | none => simp
    | some p =>
      cases m : p.masked
      · simp [m]
      · simp only [Option.elim, m, ite_true]
        rw [sum_add, sum_spread lw, mask e m, Rep3.K.add_self]

end Faest.Shamir.Cpl
