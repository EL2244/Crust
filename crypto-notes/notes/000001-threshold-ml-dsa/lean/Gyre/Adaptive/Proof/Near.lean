import Gyre.Adaptive.Proof.Formed
import Gyre.Adaptive.Proof.Affine
import Gyre.Adaptive.Proof.Bump
import Gyre.Engine.Proof.Release
import Gyre.Engine.Proof.Other
import Gyre.Engine.Proof.Outside
/-! # What a step needs of the reduction's present coins -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup}

/-- How the real coins `ω` and the real additions `sh` stand to the inner state `u` of the reduction, at the real state `t`. -/
structure Near (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω : Coins p) (sh : PadIn p → Fq) (u : Inner p) (t : State p) :
    Prop where
  points : ∀ m r, ∀ c ∈ u.fallen, (ω.of m r).at c = (u.coins.of m r).at c
  own : ∀ n x M o, Acts t n x M → x.own = some o →
    header (rowsOf (x.task, M)) (ω.of n) o.gamma = header (rowsOf (x.task, M)) (u.coins.of n) o.gamma
  shown : ∀ n x M j, Acts t n x M → (j, (x.task, M)) ∈ t.disclosed → ω.of n = u.coins.of n
  pad : ∀ x : PadIn p, (x.2.2.2.2.1 ∈ u.fallen ∨ x.2.2.2.2.2 ∈ u.fallen) ∨
    ((x.2.2.2.2.1, x.1) ∈ t.disclosed ∨ (x.2.2.2.2.2, x.1) ∈ t.disclosed) → sh x = u.extra x
  gap : ∀ sid j x D h W, t.member sid j = some x → j ∉ u.fallen → x.view = .dealt D h :: W →
    (skeleton Γ H E sid x.view).1.front.1 = 0 → ∀ G' ⊆ D, #G' = 2 * p.f + 1 → j ∈ G' → ∀ v,
      weight G' j * (((polys Γ H E u.coins sid x.view).getD v 0).eval (point j) - ((polys Γ H E ω sid x.view).getD v 0).eval (point j)) =
        ∑ i ∈ G'.erase j, signed j i (sh (sid, x.view, G', v, min i j, max i j) - u.extra (sid, x.view, G', v, min i j, max i j))
  move : ∀ sid j x V v, t.member sid j = some x → V <+: x.view → (j, sid, .shares V v) ∈ t.said → j ∉ u.fallen →
    ((skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) → ∀ i,
      ((polys Γ H E ω sid V).getD i 0).eval (point j) = ((polys Γ H E u.coins sid V).getD i 0).eval (point j) +
        (bump u.fallen).eval (point j) * ((values Γ H E ω sid V).getD i 0 - (values Γ H E u.coins sid V).getD i 0)
  zero : ∀ sid j x V, t.member sid j = some x → V <+: x.view →
    ((skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) →
    ((skeleton Γ H E sid V).2 = false ∨ ¬ Spent g t sid ∧ ∃ k, (sid, V, k) ∈ t.first) → values Γ H E ω sid V = values Γ H E u.coins sid V
/-- Each move but a fall gets twin answers. `Good` is any set of hopeful states at which the coins are near. -/
def StepOld : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (F : Finset (Party p)) (π : Record p) (ω₁ ω₂ : Coins p)
  (k : KeyDraw) (δ : Fin N → G.Draw), Bound F → Linked G H E F π ω₁ ω₂ k δ → ∀ (sh : PadIn p → Fq) (u : Inner p), u.fallen ⊆ F →
  ∀ Good : State p → Prop, (∀ t, Good t → Hopeful Γ H E g N F π ω₁ t ∧ Near Γ H E g ω₁ sh u t) →
  ∀ mv, (∀ j, mv ≠ .fall j) → ∀ s s' z, Good s → Beside (Γ := Γ) H E g ω₁ u.coins s s' z →
    Twin (fun y y' => Good y.2.1.1 → y.1 = y'.1 ∧ y'.2.1.2 = u ∧ Beside (Γ := Γ) H E g ω₁ u.coins y.2.1.1 y'.2.1.1 y'.2.2)
      (host Γ H E mv ((s, ⟨u.fallen, ω₁, sh⟩), ())) (hostMiddle G H E g k δ mv ((s', u), z))
end Gyre.Adaptive
