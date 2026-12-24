import Refine.GlazeNamed.Statement.Own
import Refine.GlazeNamed.Proof.Own.Check
import Refine.GlazeJoined.Proof.Keys.Shape
import Refine.GlazeJoined.Proof.Keys.Starts
import Glaze.Centred.Game.Proof.Fixed.Newton
/-! # The values kappa^-1 and phi of key::shape are sharp -/
noncomputable section
namespace Refine.Glaze.Named.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Play
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Nonce (restOf)

/-- The game's text of key::shape, at the starts of the code. -/
def shapeOf (σ : Row) : Play.Shape := fun x κ =>
  let y := Spec.shape σ Start.reciprocal Start.root x κ
  (.ofFn y.1, .ofFn y.2)

theorem roomy : ∀ σ ∈ rows, let b := scaled σ.bt; let B := b * 2 ^ 64 * 2 ^ 64 / σ.fixedScale
    Steps.Roomy { checkRow σ with b := b, half := (B * B + 2 ^ 63) / 2 ^ 64 / 2 } (inverseScale σ) := by decide +kernel

theorem load_eq {σ : Row} {t x} (sp : Split σ) (h : Holding σ t x) :
    (fun e : Fin 256 => (Nonce.weighed 5 6 { t with scale := t.scale ^ 2 } t.x)[e]) = Spec.weighed σ x (Spec.flat x) (σ.D ^ 2) := by
  have pl := h.plain sp
  obtain ⟨hx, hs, h1, h2, h0⟩ := h
  have part := part_eq (t := { t with scale := t.scale ^ 2 }) hx hx
  rw [Nonce.weighed, fn_ofFn]
  funext e
  rw [Spec.weighed, Fin.sum_univ_three, add_assoc]
  simp only [Nonce.cut]
  by_cases c : σ.dev₀ = 0
  · rw [if_pos (pl.2 c), part 0 5 (univ.filter (Spec.part σ · = 0)) (by simp only [Spec.part, c]; decide),
      part 5 (5 + 6) (univ.filter (Spec.part σ · = 2)) (by simp only [Spec.part, c]; decide),
      show univ.filter (Spec.part σ · = 1) = ∅ by simp only [Spec.part, c]; decide, sum_empty, zero_mul, Int.zero_tdiv, zero_add, hs, h1, h2]
  · have c' : (σ.dev₀ ≠ 0) = True := eq_true c
    rw [if_neg (mt pl.1 c), part 0 5 (univ.filter (Spec.part σ · = 0)) (by simp only [Spec.part, c']; decide),
      part 5 (5 + 1) (univ.filter (Spec.part σ · = 1)) (by simp only [Spec.part, c']; decide),
      part (5 + 1) (5 + 6) (univ.filter (Spec.part σ · = 2)) (by simp only [Spec.part, c']; decide), hs, h1, h2, h0]

/-- **At each row of the game these values are sharp, and key::shape gives them** on each rest and kappa that the crate's check passes. -/
theorem sharp : ∀ σ ∈ rows, (shapeOf σ).Sharp σ ∧ ∀ [glaze.Ext] r d (rest : key.Rest) κ g x h, Derives r d → Prints r σ →
    Flat (rest.x.val.map ip) x → rest.scale.val = σ.D → ip κ = .ofFn (selfAdjoint h) → Listed.verdict d rest = .ok (ip κ, g) →
    key.shape r d rest κ ⦃ T => ((restOf T).inverse, (restOf T).phi) = shapeOf σ x h ⦄ := by
  refine fun σ hσ => ⟨fun x κ pass j => ?_, fun r d rest κ g x h D pr hx hs eκ ok => ?_⟩
  · simpa only [series, shapeOf, Fin.getElem_fin, Vector.getElem_ofFn] using Fixed.newtonSteps σ hσ _ _ GlazeJoined.starts x κ pass j
  obtain ⟨-, eb, -, -, -, -, eI, vars⟩ := pr.derived hσ D
  have room : Steps.Roomy (Listed.rowOf d) d.inverse_scale.val := by
    have := roomy σ hσ
    rw [← pr.fields.2.2.2.2.2.2.2.2.2.1, ← D.scale.2.2.1, eb] at this
    rw [rowOf_eq pr hσ D, eI]; exact this
  have fm := D.format.1.trans pr.fields.1
  refine spec_mono (Steps.shape_spec r GlazeJoined.answers GlazeJoined.starts room ok) fun T ⟨keeps, _⟩ => ?_
  have H : Holding σ (restOf T) x := by
    have v := keeps.variances
    obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq, varOf] at v vars
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := v
    obtain ⟨⟨d1, d2⟩, ⟨e1, e2⟩, f1, f2⟩ := vars
    simp only [Holding, restOf, keeps.copied.1, ap, Nonce.fraction, List.getElem!_cons_zero, List.getElem!_cons_succ, a1.trans d1, a2.trans d2,
      b1.trans f1, b2.trans f2, c1.trans e1, c2.trans e2, Int.toNat_natCast, hs, hx, and_self]
  have := keeps.steps
  rw [fm] at this
  change _ = GlazeJoined.newton _ _ ((Nonce.weighed 5 6 _ _)[·]) _ _ at this
  generalize restOf T = t at *
  have e : ((t.inverse[·]), (t.phi[·])) = Spec.shape σ Start.reciprocal Start.root x h := by
    refine this.trans ?_
    rw [load_eq (split_rows σ hσ) H, eκ, eI, H.2.1, Int.toNat_natCast]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  rw [shapeOf, ← e]
  exact Prod.ext (Vector.ext fun i hi => by simp) (Vector.ext fun i hi => by simp)

end Refine.Glaze.Named.Laws
