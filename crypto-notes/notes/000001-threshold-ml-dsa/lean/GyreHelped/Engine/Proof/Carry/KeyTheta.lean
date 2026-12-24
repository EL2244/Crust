import GyreHelped.Engine.Proof.Carry.Plan
/-! # The key generation's part of the link, as a statement

The bijection of a cell (`ThetaExists`) is made of one part for key generation of the planted run and one part for each signing
batch of the planted run that hands off lanes. This file states the key generation's part: a bijection of the middle game's
draws that moves only the planted run's key generation (its streams, its holders' keys and its helpers' blinds) and the key's
draws (the seed, the secret and the honest holders' keys), under which every table that agrees with the moved one on those
places, and reaches the cell with a win, is linked to the draws in all that key generation touches (`KeyLinked`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- Two tables agree at the places of run `r`'s key generation: its streams, its holders' keys and its helpers' blinds. -/
structure KeyAgree (r : Run p) (ω ω' : Table p L) : Prop where
  streams : ∀ (k : Fin 8) (a b : Role p) (y : Fin p.len), ω.1 (r, .inr (), k, a, b, y) = ω'.1 (r, .inr (), k, a, b, y)
  keys : ∀ i e, ω.2.1 (r, i, e) = ω'.2.1 (r, i, e)
  blinds : ∀ a e, ω.2.2 (r, a, e) = ω'.2.2 (r, a, e)
/-- Two tables agree outside run `r`'s key generation. -/
structure KeyOff (r : Run p) (ω ω' : Table p L) : Prop where
  streams : ∀ sl : Slot p, ¬ (sl.1 = r ∧ sl.2.1 = .inr ()) → ω.1 sl = ω'.1 sl
  keys : ∀ r' i e, r' ≠ r → ω.2.1 (r', i, e) = ω'.2.1 (r', i, e)
  blinds : ∀ r' a e, r' ≠ r → ω.2.2 (r', a, e) = ω'.2.2 (r', a, e)

section Link
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- **The key generation's part of the link** of the game's table `ω₁` and the simulator's draws `x`, for the planted run `r` of
the cell `π`: the fields of `Linked` that key generation decides, and the levels that the tags of the hand-off read. -/
structure KeyLinked (gp n : ℕ) (π : State p L) (r : Run p) (ω₁ : Table p L) (x : Draws p L n) : Prop where
  /-- Each move of a process of the planted run's key generation gives the same answer and state on both tables. -/
  procs : ∀ s mv n', Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → mv.proc = some (.inr n') →
    s.procRun (.inr n') = some r →
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω₁ mv s)
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (planting gp (x.pk expandA) x.1) x.1 mv s)
  /-- The helpers' keys have one public part on both tables. -/
  helperPub : ∀ s j, Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π →
    (helperKey expandA sl ω₁ s j r).map (fun o => (o.rho, o.t)) = (helperKey expandA sl x.1 s j r).map (fun o => (o.rho, o.t))
  /-- The holders' keys: the same public part, the planted key, and shares that differ by the planted secret's share less the
  simulator's own. -/
  holders : ∀ s i, Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π →
    (holderKey expandA sl ω₁ s i r).map (·.2) = (holderKey expandA sl x.1 s i r).map (·.2) ∧
    ((∃ y ∈ s.takes, y.2.1.rid.run = r) → ∀ k₁ k₂ pub₁ pub₂, holderKey expandA sl ω₁ s i r = some (k₁, pub₁) →
      holderKey expandA sl x.1 s i r = some (k₂, pub₂) → pub₁ = ((x.pk expandA).1.1, (x.pk expandA).2) ∧
      k₁ = k₂ + Bare.vanishing p.Cs' (Layer.point i) •
        ((modq x.2.2.1.secret.1, fun i' => Layer.sigma L (expandA x.2.1) x.2.2.1.secret (namedK expandA sl x s r i')) -
          ownSecret expandA sl x.1 s r))
  /-- The honest holders' own keys: the draw's less the gap between what the simulator's helpers hold and the holder's own key,
  once a label of the run is taken. -/
  keys : ∀ s i l, Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → i ∉ p.Cs → l ∈ p.levels →
    (∃ y ∈ s.takes, y.2.1.rid.run = r) →
    ω₁.key r i = x.2.2.2.1 i - (heldKey expandA sl x.1 s r l i 0 - x.1.key r i)
  /-- The levels of each holder's key at the honest helpers differ by a polynomial of the level's degree that is zero at the
  corrupt helpers and whose lanes are the change from the simulator's held key to the named one. -/
  levels : ∀ l ∈ p.levels, ∀ i, ∃ P : Fin L.ℓ → Fin sl.d → Fq[X], (∀ e c, (P e c).natDegree ≤ l + p.h - 1) ∧
    (∀ e c, ∀ b ∈ p.Ch, (P e c).eval (helperPt b) = 0) ∧
    (∀ (s' : Fin l) e, sl.elt (fun c => (P e c).eval (lanePt s')) =
      namedK expandA sl x π r i e - heldKey expandA sl x.1 π r l i 0 e) ∧
    ∀ b, b ∉ p.Ch → ∀ o₁ o₂, helperKey expandA sl ω₁ π b r = some o₁ → helperKey expandA sl x.1 π b r = some o₂ →
      ∀ e c, o₁.levels l i e c = o₂.levels l i e c + (P e c).eval (helperPt b)
  /-- The planted run's key is the planted key. -/
  keyIs : keyOf expandA ω₁ π r = x.pk expandA
end Link

/-- **The key generation's part of the bijection of a cell.** For a cell that some table reaches with a win, and its planted run
`r`, a bijection of the draws that moves only `r`'s key generation and the key's draws, under which every table that agrees with
the moved one on `r`'s key generation and reaches the cell with a win is linked in all that key generation decides. -/
def KeyTheta : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (gp n : ℕ) (π : State p L) (r : Run p), p.Ok → L.ℓ * sl.d ≤ 3124 → π.born[gp]? = some r →
    (∃ ω, Reached H expandA sl ω π ∧ ∃ b, WonAt H expandA sl gp n ω (b, π)) → KeyCoinsAgree π →
  ∃ Λ : Draws p L n ≃ Draws p L n, ∀ x, KeyOff r (Λ x).1 x.1 ∧ (Λ x).2.2.2.2 = x.2.2.2.2 ∧
    ∀ ω₁, KeyAgree r ω₁ (Λ x).1 → Reached H expandA sl ω₁ π → (∃ b, WonAt H expandA sl gp n ω₁ (b, π)) →
      KeyLinked H expandA sl gp n π r ω₁ x
end GyreHelped.Engine
