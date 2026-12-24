import GyreHelped.Engine.Proof.Carry.Key.Fields
import GyreHelped.Engine.Proof.Carry.Tools
import GyreHelped.Engine.Proof.Hide.Holds
import GyreHelped.Engine.Proof.Invariant
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Circuit.Degrees
import GyreHelped.Engine.Proof.Key.Products
/-! # The key generation's part of the bijection of a cell

The values that the bijection exchanges are batch 1's clear tape and the honest holders' keys as the helpers hold them, read at 0
through `J (h + 1)`. Generates exchanges the tape's key for the drawn key, and each honest holder's held key changes places with its
draw (`swapDraws`). Each change of these values is a one-to-one move of the table (`exists_move`), so the exchange lifts to the
middle game's draws (`exists_lift_family`), and the link follows (`keyTheta`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- The values that the bijection reads of the table: batch 1's clear tape, and the honest holders' held keys by coordinates. -/
abbrev Vals (p : Setup) (sl : Key.Slots L) := Key.Tape × ({i : Fin p.N // i ∉ p.Cs} → Fin L.ℓ → Fin sl.d → Fq)
/-- A change of the honest holders' keys, as a change of all holders' keys. -/
def extendKey (sl : Key.Slots L) (e : {i : Fin p.N // i ∉ p.Cs} → Fin L.ℓ → Fin sl.d → Fq) : Fin p.N → Fin L.ℓ → Fin sl.d → Fq :=
  fun i => if h : i ∉ p.Cs then e ⟨i, h⟩ else 0

/-- The exchange of values and draws: the map `G` on the tape and the key's draw, and each honest holder's held key with its draw. -/
def swapDraws (sl : Key.Slots L) (G : Key.Tape × Gyre.Circuit.KeyDraw ≃ Key.Tape × Gyre.Circuit.KeyDraw) (D : Type) :
    Vals p sl × (Rho × KeyDraw × (Fin p.N → Fin L.ℓ → L.F) × D) ≃ Vals p sl × (Rho × KeyDraw × (Fin p.N → Fin L.ℓ → L.F) × D) :=
  let f (G : Key.Tape × Gyre.Circuit.KeyDraw → Key.Tape × Gyre.Circuit.KeyDraw)
      (y : Vals p sl × (Rho × KeyDraw × (Fin p.N → Fin L.ℓ → L.F) × D)) :
      Vals p sl × (Rho × KeyDraw × (Fin p.N → Fin L.ℓ → L.F) × D) :=
    let g := G (y.1.1, y.2.2.1.1, y.2.2.1.2, y.2.1)
    ((g.1, fun i e => sl.coords (y.2.2.2.1 i e)), g.2.2.2, (g.2.1, g.2.2.1),
      fun i e => if h : i ∉ p.Cs then sl.elt (y.1.2 ⟨i, h⟩ e) else y.2.2.2.1 i e, y.2.2.2.2)
  have inv : ∀ G G' : Key.Tape × Gyre.Circuit.KeyDraw → Key.Tape × Gyre.Circuit.KeyDraw, (∀ z, G' (G z) = z) →
      ∀ y, f G' (f G y) = y := fun G G' h y => by
    obtain ⟨⟨t, κ⟩, ρ, ⟨a, b⟩, K, d⟩ := y
    simp only [f, Prod.mk.eta, h, Prod.mk.injEq, true_and, and_true]
    refine ⟨funext₂ fun i e => ?_, funext₂ fun i e => ?_⟩
    · rw [dif_pos i.2]
      exact sl.basis.equivFun.apply_symm_apply _
    · split_ifs
      · rfl
      · exact sl.basis.equivFun.symm_apply_apply _
  ⟨f G, f G.symm, inv G G.symm G.symm_apply_apply, inv G.symm G G.apply_symm_apply⟩

/-- **The key generation's part of the bijection of a cell**, from Hides, batch 2's hiding and the invariant with no luck. -/
theorem keyTheta_of (hH : Hide.Hides) (hP : HidesProducts)
    (hI : ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (E : Rho → Mat) (ω : Table p L) (s : State p L),
      p.Ok → Reached H E sl ω s → ¬ Lucky E sl ω s → Holds E sl ω s) : KeyTheta := by
  intro p L sl H E gp n π r hp hld hg ⟨ω₀, hr₀, _⟩ hC
  obtain ⟨U₁, pc, δ, pf, pr, pt, hc⟩ := cellShape hp hr₀ (List.mem_of_getElem? hg)
  obtain ⟨a₀, ha₀⟩ := exists_honest hp
  obtain ⟨G, hG⟩ := Key.generates.1
  choose Ψ hΨ using fun e : Vals p sl => exists_move sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e.1
    (extendKey sl e.2) δ (twoView π r U₁ pc δ pf pr pt) hH hP hp hld (twoView_echoBound hr₀) (twoView_coinBound hC)
    (twoView_coinAfter hr₀ hc) (fun i hi => dif_neg (not_not.2 hi)) ha₀
  let val : Table p L → Vals p sl := fun ω => (valOne sl π r ω, fun i => valKey sl π r ω i)
  obtain ⟨Λ, hΛ⟩ := exists_lift_family val Ψ (fun e ω => Prod.ext (valOne_moved hp (hΨ e ω).2.tape₁)
    (funext fun i => funext₂ fun a c => (valKey_moved hp (fun b hb => ((hΨ e ω).2.held b hb).1) i a c).trans
      (by rw [extendKey, dif_pos i.2]; rfl))) (swapDraws sl G (Fin n → Circuit.Draw))
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨ω, d⟩ := x
  obtain ⟨h1, h2⟩ := hΛ ω d
  have hm := hΨ ((swapDraws sl G (Fin n → Circuit.Draw) (val ω, d)).1 - val ω) ω
  rw [← h2] at hm
  refine ⟨hm.1, congrArg (·.2.2.2.2) h1, fun ω₁ ha hr ⟨b, hw⟩ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hG (valOne sl π r ω) (d.2.1.1, d.2.1.2, d.1)
  have e1 : valOne sl π r ω + ((swapDraws sl G (Fin n → Circuit.Draw) (val ω, d)).1 - val ω).1 =
      (G (valOne sl π r ω, d.2.1.1, d.2.1.2, d.1)).1 := add_sub_cancel _ _
  have C : Ctx H E sl π r U₁ pc δ pf pr pt _ _ (d.2.1.1, d.2.1.2, d.1) ω ω₁ :=
    ⟨hp, hr, hI p L sl H E ω₁ π hp hr hw.2.2.2.2, hc, hm.2.of_agree ha, by rw [e1, g1], by rw [e1, g2], fun i hi => by
      have hlt : Key.coinPlace i < Key.tapeLen := by unfold Key.coinPlace Key.tapeLen; omega
      have := g3 i hi
      rw [nth_lt _ hlt, nth_lt _ hlt] at this
      rw [nth_lt _ hlt]
      exact sub_eq_zero.2 this⟩
  exact C.keyLinked (x := (ω, d)) rfl rfl (fun i hi => dif_neg (not_not.2 hi))
    (fun i hi e c => by rw [extendKey, dif_pos hi]; rfl) hg
end GyreHelped.Engine.KeyLink

namespace GyreHelped.Engine
/-- **The key generation's part of the bijection of a cell** holds. -/
theorem keyTheta : KeyTheta :=
  KeyLink.keyTheta_of Hide.hides_holds (hidesProducts Hide.checkHalf)
    (invariant Check.sound Check.natural Circuit.natural Circuit.degrees Key.natural Key.sigma_of_products Deal.formsFit)
end GyreHelped.Engine
