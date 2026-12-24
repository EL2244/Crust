import Leaky.Mid
import Signer.WrapFacts
/-! One attempt on a fixed table shows what its view gives. -/
namespace MlDsa.Signer.Leaky.S
open Lean.Grind Classical Spec Sd Sd.Fc
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf tab polysQ)
open Sig.Polys Sig.Encode
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

/-- Attempts that show the same. -/
structure Same (a b : Pass × Events) : Prop where
  shown : a.2 = b.2
  stops : a.1.stops = b.1.stops
  sig : a.1.sig = b.1.sig
theorem same_of {p p' : Pass} {w w' : Bytes} {fz fz' fr fr' : List Bool} (h1 : p.ct = p'.ct) (h2 : p.full = p'.full) (h3 : p.okZ = p'.okZ)
    (h4 : p.okR = p'.okR) (ew : w = w') (ez : fz = fz') (er : fr = fr')
    (h5 : p.okZ = true → p.okR = true → p.okH = p'.okH ∧ (∀ n < 1792, p.z n = p'.z n) ∧ ∀ i < 8, ∀ j < 256, p.h i j = p'.h i j) :
    Same (p, shows p w fz fr) (p', shows p' w' fz' fr') := by
  have e := passEq_of h1 h2 h3 h4 h5
  refine ⟨?_, e.stops, e.sig⟩
  subst ew ez er
  show shows p w fz fr = shows p' w fz fr
  unfold shows
  rw [← h1, ← h3, ← h4]
  split
  · next c =>
    obtain ⟨-, a, b⟩ := h5 (Bool.and_eq_true_iff.1 c).1 (Bool.and_eq_true_iff.1 c).2
    unfold Pass.rest
    rw [packed_on 20 524288 7 a, tab_on (g := fun n => (p'.h (n / 256) (n % 256)).toNat) fun n hn => by rw [b _ (by omega) _ (by omega)]]
  · rfl
attribute [local irreducible] tab
variable {E : Env} {ρ : Rho} {s : Nat → Int}
theorem pass_core {s' t' y' y : Nat → Int} (e1 : ∀ n < 3840, s' n = s n) (e2 : ∀ n < 2048, t' n = t0f (keyAt E ρ s) n)
    (e3 : ∀ n < 1792, y' n = y n) (μ : Bytes) (Y : Y) :
    let c := toq (E.chal Y)
    let z := cent fun l => polysQ y' l + c * polysQ s' l
    let r := fun i => matVec (E.xa ρ) (polysQ y') i - c * polysQ s' (7 + i)
    let ct₀ := fun i => c * polysQ t' i
    let p : Pass := ⟨(bytesOf Y).take 64, full E Y, !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
    Same (p, shows p (high (matVec (E.xa ρ) (polysQ y'))) (failZ 0 z) (failR r))
      (loudOf E (keyAt E ρ s) (realView (E.xa ρ) E.chal s { μ } y Y)) := by
  intro c z r ct₀ p₀
  let p := fun l => polysQ y l + c * polysQ s l
  let r' := fun i => commitment (E.xa ρ) { μ } y i - c * polysQ s (7 + i)
  have ey : ∀ l < 7, polysQ y' l = polysQ y l := fun l hl => polysQ_on (n := 7) e3 hl
  have ez : ∀ n < 1792, z n = cent p n := fun n hn => congrArg (Sig.cmod · 8380417)
    (flat_on (n := 7) (fun l hl => by rw [ey l hl, polysQ_on (n := 15) e1 (by omega)]) hn)
  have er : ∀ i < 8, r i = r' i := fun i hi => by
    show _ - _ = commitment _ _ _ _ - _
    rw [commitment_bare, matVec_on _ ey, polysQ_on (n := 15) e1 (by omega)]
  have fz : failZ 0 z = failZ 0 (cent p) := tab_on fun n hn => by rw [ez n hn]
  have fr : failR r = failR r' := tab_on fun n hn => by rw [flat_on (n := 8) er hn]
  have ew : high (matVec (E.xa ρ) (polysQ y')) = high (commitment (E.xa ρ) { μ } y) :=
    high_on fun i _ => by rw [commitment_bare, matVec_on _ ey]
  refine same_of rfl rfl (congrArg (! ·.or) fz) (congrArg (! ·.or) fr) ew fz fr fun a b => ?_
  have v : (realView (E.xa ρ) E.chal s { μ } y Y).z = some (tab 1792 (cent p)) := by
    rw [real_eq, view_z]
    refine if_neg ?_
    show ¬ ((failZ 0 (cent p)).or || (failR r').or) = true
    rw [← fz, ← fr]
    simp only [p₀, Bool.not_eq_true'] at a b
    rw [a, b]; decide
  let zz := fun n => (((realView (E.xa ρ) E.chal s { μ } y Y).z.getD []).getD n 0 : Int)
  have ezz : ∀ n < 1792, zz n = cent p n := fun n hn => by
    show ((_ : Option (List Int)).getD []).getD n 0 = _
    rw [v]; exact Orc.getD_tab _ _ hn
  have rr : ∀ i < 8, r i = matVec (E.xa ρ) (polysQ zz) i - c * polys (tOf (E.xa ρ) s) i := fun i hi => by
    rw [back_eq (y := polysQ y) _ s (fun l hl => by rw [polysQ_on (n := 7) ezz hl, polysQ_cent]) hi, er i hi]
    show commitment _ _ _ _ - _ = _
    rw [commitment_bare]
  have tt : ∀ i < 8, ct₀ i = c * polysQ (t0f (keyAt E ρ s)) i := fun i hi => congrArg (c * ·) (polysQ_on (n := 8) e2 hi)
  exact ⟨decide_eq_decide.2 (hintOk_on tt rr), fun n hn => by
    dsimp only [p₀]; rw [passOf_z, ez n hn, v]; exact (Orc.getD_tab _ _ hn).symm, fun i hi j _ => hint_on tt rr hi j⟩
end MlDsa.Signer.Leaky.S
