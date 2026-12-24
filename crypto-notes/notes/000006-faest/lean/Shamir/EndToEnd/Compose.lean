import Shamir.EndToEnd.Refuse
import Rep3.EndToEnd.Main
/-! The theorems of Spec/Composition.lean, from the steps. -/
namespace Faest.Shamir.E2E

theorem forAllSetups {P} (all : Static.ForAllSetups P) (D : Scenario) (h : D.Standard) {A q} (hA : Static.Bounded A q) :
    P D.G D.setup A q := by
  obtain ⟨⟨C, n, t, f, r⟩⟩ := D
  obtain ⟨⟨s, T, b, e, lam⟩, -, hn, few, -⟩ := h
  obtain rfl : C = _ := e
  refine all s T b n t f r (by rw [lam]; exact hn) _ few (fun sid => ?_) A q hA
  simp only [Scenario.setup]; split
  · exact (Static.codesAreSafe s T b n t f r).2
  · exact (Static.codesAreSafe s T b n t f r).1

theorem errors_add (qp qr : Nat) (a : Rat) : ((3 * qp + qr : Nat) : Rat) / 2 ^ 128 + (a + ((qp + 1 : Nat) : Rat) * (200 / 2 ^ 128)) ≤
    a + ((203 * (qp + 1) + qr : Nat) : Rat) / 2 ^ 128 := by
  simp only [Rat.natCast_add, Rat.natCast_mul]; grind

structure Steps : Prop where
  ctr : ∀ D : Scenario, D.CtrStep
  hybrid : ∀ (D : Scenario) M, D.HybridStep M
  static : ∀ (D : Scenario) M, D.Standard → D.StaticStep M
  count : ∀ (D : Scenario) M, D.CountStep M

theorem composes_of (S : Steps) : Composes := by
  intro D M hD hR A qr qs hA strong η hη
  rw [S.ctr D hD (fun job pk h => (hR job pk h).reads), Scenario.bound, Rat.add_assoc _ (D.advHash M strong A)]
  have h1 := S.hybrid D M hD _ (by decide +kernel) hR strong A
  rw [Rat.add_assoc] at h1
  refine Rep3.E2E.chain hη h1 (S.static D M hD strong A)
    (forAllSetups Static.unforgeable D hD (S.count D M hD A qr qs hA).1 D.H D.prf strong) ?_
  rw [show D.G.C.P.lam = 128 by obtain ⟨⟨s, T, b, e, lam⟩, -⟩ := hD; rw [e]; exact lam]
  exact errors_add D.qp qr _

theorem resources_of (S : Steps) : Resources := fun D M hD A qr qs hA =>
  ⟨(S.count D M hD A qr qs hA).2, fun pk => ((forAllSetups Static.resources D hD (S.count D M hD A qr qs hA).1).1 pk).2⟩

theorem unforgeable_of (c : Composes) (s : Secure) : Unforgeable := fun D L hD hL =>
  c (D.running L) (D.simulation L) hD fun job pk h => by
    by_cases a : L.allows job = true
    · have := s _ (D.committee L job) _ _ (D.length job) hL.1 fun ident => hL.2 job pk ident h a
      simp only [Scenario.simulation, ite_eq_left a]
      cases job <;> exact this
    · simp only [Scenario.simulation, ite_eq_right a]
      exact Refuse.realises ((D.running L).frame job) _ (by decide +kernel)

end Faest.Shamir.E2E
