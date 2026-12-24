import GyreHelped.Engine.Proof.CorrectJoin
import GyreHelped.Engine.Proof.Outputs
import GyreHelped.Engine.Proof.Forms
import GyreHelped.Engine.Proof.Sigma
/-! # The invariant with no luck

In a reached state with no luck every field of `Holds` holds: `Basic` (`Reached.basic`), every passed batch true (`allTrue_of`),
each kept key the run's key (`OneKey`), a run's dealings well formed once an honest helper accepted its `ρ` (`Forms`), the kept
`σᵢ` once every honest helper stands at its last echo (`Sigma`), and a passed batch's outputs and stored key (`Outputs`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

/-- **The invariant with no luck.** -/
theorem invariant : Invariant := by
  intro hS hK hC hD hN hP _ p L sl H expandA ω s hp hr hl
  have hb := hr.basic
  exact ⟨hb, allTrue_of hp hK hC hN hS hr hl, fun j r o _ ho => OneKey.helperKey_eq_keyOf hp hb ho,
    Forms.formsTrue hp hb hl, fun r hh => Sigma.sigmaTrue hp hK hN hS hP hb hl (Forms.formsTrue hp hb hl r) hh,
    Basic.outputs hp hK hC hD hS hb hl, Basic.stored hp hb⟩

/-- A holder signs under the run's key, in both settings. -/
theorem holderKey_eq_keyOf {p : Setup} {L : Layer.LockField} {sl : Key.Slots L} {H : Bytes → Out} {E : Rho → Mat}
    {ω : Table p L} {s : State p L} (hp : p.Ok) (hr : Reached H E sl ω s) {i : Fin p.N} {r : Run p}
    {key : Layer.KeyShare L p.N} {rho : Rho} {t : Vec 6 Fq}
    (hk : holderKey E sl ω s i r = some (key, rho, t)) : ((rho, E rho), t) = keyOf E ω s r := by
  have basic := hr.basic
  unfold holderKey at hk
  dsimp only at hk
  split_ifs at hk with hA hi
  · obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨-, e2, e3⟩ : _ ∧ o.rho = rho ∧ o.t = t := by simpa [Prod.ext_iff] using e
    rw [← e2, ← e3]
    exact OneKey.helperKey_eq_keyOf hp basic ho
  · obtain ⟨y, hy, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨a, ha, hz⟩ := Option.bind_eq_some_iff.1 hz
    have haJ : a ∈ p.J 1 := Finset.mem_toList.1 (List.mem_of_mem_head? ha)
    have hb := OneKey.J_honest haJ
    obtain ⟨x, hx, hz⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨w, hw, hW, o, ho⟩ := (basic.said _ _ (basic.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) a hb)).2
    obtain rfl : x = w := Option.some.inj (hx.symm.trans (Option.mem_def.1 hw))
    rw [ho] at hz
    obtain rfl : (x, o) = z := Option.some.inj hz
    obtain ⟨-, e2, e3⟩ : _ ∧ o.rho = rho ∧ o.t = t := by simpa [Prod.ext_iff] using e
    rw [← e2, ← e3]
    exact OneKey.final_eq_keyOf hp basic hx hW (Or.inl ho)

/-- **One key**: what a helper opens as `ρ` and `t`, and a holder's key, are the run's key. -/
theorem keyOpened : KeyOpened := fun _ _ _ _ _ _ _ hp hr =>
  ⟨fun _ _ _ _ _ _ _ hx hV => OneKey.opened_eq_keyOf hp hr.basic hx (by simpa using hV),
    fun _ _ _ _ _ hk => holderKey_eq_keyOf hp hr hk⟩
end GyreHelped.Engine
