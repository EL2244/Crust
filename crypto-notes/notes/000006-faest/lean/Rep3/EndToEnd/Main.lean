import Rep3.EndToEnd.Ctr
import Rep3.EndToEnd.Hybrid
import Rep3.EndToEnd.Keys
import Rep3.EndToEnd.Batch
import Rep3.EndToEnd.Fixed
import Rep3.EndToEnd.Count
import Potluck.Static.Main
import Potluck.Static.Checks
/-! The theorems of `Spec/Composition.lean`. -/
namespace Faest.Rep3.E2E

theorem toStatic (D : Scenario) (M) (h : D.Standard) : D.StaticStep M := staticStep D M h (fixedStep D M (batchStep D h))

/-- The theorems about the static game apply to `setup`. -/
theorem forAllSetups {P} (all : Static.ForAllSetups P) (D : Scenario) (h : D.Standard) {A q} (hA : Static.Bounded A q) :
    P (trio D.C) D.setup A q := by
  have few : D.setup.corrupt.length < 2 := by
    show D.corrupt.toList.length < 2
    cases D.corrupt <;> simp
  obtain ⟨C⟩ := D
  obtain ⟨s, T, b, e, lam⟩ := h
  obtain rfl : C = _ := e
  refine all s T b 3 2 1 false (by rw [lam]; decide) _ few (fun sid => ?_) A q hA
  simp only [Scenario.setup]; split
  · exact (Static.codesAreSafe s T b 3 2 1 false).2
  · exact (Static.codesAreSafe s T b 3 2 1 false).1

theorem errors_add (qp qr : Nat) : ((3 * qp + qr : Nat) : Rat) / 2 ^ 128 + ((qp + 1 : Nat) : Rat) * (170 / 2 ^ 128) ≤
    ((173 * (qp + 1) + qr : Nat) : Rat) / 2 ^ 128 := by
  simp only [Rat.natCast_add, Rat.natCast_mul]; grind

theorem chain {r u i g x a b c η : Rat} (h0 : 0 ≤ η) (h1 : u ≤ i + b) (h2 : i ≤ g) (h3 : g ≤ x + a) (h4 : a + b ≤ c) :
    r ≤ max 0 (r - (1 + η) * u) + (1 + η) * (x + c) := by
  have := Rat.mul_le_mul_of_nonneg_left (a := u) (b := x + c) (c := 1 + η) (by grind) (by grind)
  generalize (1 + η) * u = y, (1 + η) * (x + c) = z at this
  grind

theorem composes : Composes := by
  intro D M hD hR A qr qs hA strong η hη
  rw [ctrStep D M (fun job pk h => (hR job pk h).reads)]
  refine chain hη (hybridStep D M _ (by decide +kernel) hR strong A) (toStatic D M hD strong A)
    (forAllSetups Static.unforgeable D hD (forger_bounded D M hA) D.H D.prf strong) ?_
  rw [show (trio D.C).C.P.lam = 128 by obtain ⟨s, T, b, e, lam⟩ := hD; rw [e]; exact lam]
  exact errors_add D.qp qr

theorem resources : Resources := fun D M hD A _ _ hA =>
  ⟨fun strong => distinguisher_atMost D M strong A, fun pk => ((forAllSetups Static.resources D hD (forger_bounded D M hA)).1 pk).2⟩

end Faest.Rep3.E2E
