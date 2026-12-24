import Moulin.Proof.Engine.WholeJoin
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Roster.FourPlan
import Moulin.Proof.Majority.Whole.Spec
import MoulinUnaided.Proof.Box.KeyingUntied
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Names.Law
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Signer.G.KeyRealAlg
open Moulin.Engine MoulinUnaided MoulinUnaided.Proof MoulinUnaided.Proof.Names
noncomputable section

namespace Moulin.Proof.Taken.Lone
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Layout
open Moulin.Engine.Maj (Curved veils Tenth)
open Moulin.Proof.Major (rules)
open scoped ENNReal
variable {G : Box.Setup} {ρ : ℕ}
theorem curve_iff {ι : Type} {k : ι → Fp} {x : Box.Party G → ι → Fp} : Curved (G := eng G) ρ k x ↔ OnCurve ρ k x := Iff.rfl
theorem curve_spots {k : Fin 5895 → Fp} {x : Box.Party G → Fin 5895 → Fp} :
    Curved (G := eng G) ρ k x ↔ OnCurve ρ (fun p => k (spotNo p)) fun j p => x j (spotNo p) :=
  ⟨fun h p => h _, fun h i => by have := h (spotAt i); simp only [Join.spotNo_at] at this; exact this⟩
theorem veils_iff (v : Named4 G) (g : CoinE) : g ∈ veils ρ v ↔ KeyReal.Hid ρ (upPoints v) (upCoin g) :=
  and_congr (not_congr curve_spots) (by simp only [upPoints, Names.said_eq]; exact curve_iff)
theorem veils_rare (v : Named4 G) : (unif CoinE).toOuterMeasure (veils ρ v) ≤ .ofReal (1 / Moulin.P ^ 3) := by
  let e : CoinE ≃ Toss := ⟨upCoin, downCoin, fun g => funext₂ fun l i => congrArg (g l) (Join.spotNo_at i), Join.up_down⟩
  have a := KeyReal.coin_chance ρ (upPoints v)
  have b : (unif CoinE).toOuterMeasure (veils ρ v) = avg (unif Toss) fun g => if KeyReal.Hid ρ (upPoints v) g then 1 else 0 := by
    rw [PMF.toOuterMeasure_apply, avg, ← e.tsum_eq]
    refine tsum_congr fun g => ?_
    simp only [Set.indicator, veils_iff, unif, PMF.uniformOfFintype_apply, Fintype.card_congr e, mul_ite, mul_one, mul_zero]
    rfl
  rw [b, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    one_div]
  exact a
theorem tenth (ok : G.Ok) (nb : ℕ) : Tenth (rules G nb) := fun a u out lay good _ hub keeps r hr => by
  have p : Passed G placing a u out := ⟨ok, Placing.placingOk _ (Whole.Parts.Layouts.valid good.2.1), lay.trans (by unfold layoutOf; rfl), good, hub, keeps⟩
  have fin {N : Named G} {Y} {v : Box.Points G} (hN : N.ρ = r) (g : N.g = upCoin a.last.g) (one : N.OneCurve Y) (y : Y = Box.said N.g (v none))
      (say : Box.Says N.ρ N.g v N.y) (e : v = upPoints (a.points u)) :
      Curved r (Engine.said a.last.g (a.zero u)) fun j => Engine.said a.last.g (a.holds u j) := by
    subst hN e y
    intro l
    obtain ⟨f, d, z, h⟩ := one l
    refine ⟨f, d, z.trans ?_, fun j hj => (h j (mem_sdiff.1 hj).1).trans ((congrFun (say j hj) l).symm.trans ?_)⟩ <;>
      rw [g] <;> exact congrFun (Names.said_eq _ _) l
  cases hk : a.t.kind with
  | make ρ =>
    obtain ⟨o, h1, ⟨t, _, e, say⟩, one, pts, -⟩ := keygenOnEngine G placing a u out ρ 0 p hk
    cases h1.symm.trans e
    exact fin (by simpa [Task.to, hk, named] using hr) rfl one (((untiedHolds G _).2.1 _ _ _ h1).2.2 _ _ t) say pts
  | batch => simp [Task.to, hk] at hr
  | hand P home no ρ =>
    obtain ⟨o, h1, ⟨t, _, e, say⟩, one, pts, -⟩ := reshareOnEngine G placing a u out P home no ρ 0 p hk
    cases h1.symm.trans e
    exact fin (by simpa [Task.to, hk, named] using hr) rfl one (((untiedHolds G _).2.2 _ _ _ h1).2.2.2 _ _ t) say pts
end Moulin.Proof.Taken.Lone
