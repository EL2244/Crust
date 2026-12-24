import Sylvanite.Spec.Passwords.LimitClaims
import Sylvanite.Spec.Passwords.HardenNames
/-! The claims against a malicious service when the web server keeps ledgers, as in LimitClaims. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Limit

/-- What the adversary knows of the books of `oblivious`; `live` says which calls are open. -/
structure Known where
  live : List Bool := []
  jobs : List (Sides × Bool) := []
  (opened stored : List Sides := [])
  unknown : List (Bytes × Bytes) := []

namespace Known
variable (w : Known)
def begin (v : Sides) (enrols : Bool) (a : Except Err Bytes) : Known :=
  { w with live := w.live ++ [a.isOk], jobs := w.jobs ++ [(v, enrols)] }
/-- Calls that the game refuses take no number. -/
def note : ∀ q : Blind, q.Ans → Known
  | .load .., _ => w
  | .enrol _ a pw secret, r => if secret.1.length ≠ secret.2.length then w else w.begin (a, pw) true r
  | .verify _ (.inl i) pw, r => w.stored[i]?.elim w fun v =>
    if (pw.1 = v.2.1) ≠ (pw.2 = v.2.2) then w else w.begin (v.1, pw) false r
  | .verify _ (.inr a) pw, r => if ∃ u ∈ w.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then w else
    begin { w with unknown := a :: w.unknown } (a, pw) false r
  | .rekey _ i, r => w.opened[i]?.elim w (w.begin · true r)
  | .finish j _, r => let t := { w with live := w.live.set j false }
    match r, w.jobs[j]? with
    | .ok _, some (v, true) => { t with stored := w.stored ++ [v] }
    | .ok _, some (v, false) => { t with opened := w.opened ++ [v] }
    | _, _ => t
end Known

variable (r : Rate) (u t₀ t₁ : ℕ)

/-- Without a unit the reply is not read and the call stays open. -/
def blindFront : Front Blind Blind.Ans (Timed Blind u t₀ t₁) (·.1.Ans) where
  ω := Known × (Fin u → Limit.Ledger)
  init := ({}, fun _ _ => 0)
  step
    | (.finish j resp, l, now), (w, L) => match w.live.getD j false, reserve r now (L l) 0 with
      | false, _ => pure (.error .malformed, w, L)
      | true, .error e => pure (.error e, w, L)
      | true, .ok L' => (fun a => (a, w.note (.finish j resp) a, Function.update L l (settle r L' 0 (bad a)))) <$>
        Comp.ask (R := Blind.Ans) (.finish j resp)
    | (q, _), (w, L) => (fun a => (a, w.note q a, L)) <$> Comp.ask (R := Blind.Ans) q

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (shape : Bytes → Option Shape) (o : Oprf M Leak)
  (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞)

/-- `Oblivious`, `Unveiled` and `Binding` behind the ledgers. -/
structure Blinded : Prop where
  oblivious : ∀ A b T, o.Covers (Blind.weights.timed u t₀ t₁) b T A →
    let G := oblivious shape; let A := (blindFront r u t₀ t₁).adv A
    adv (Γ (G false) A) (Γ (G true) A) ≤
      o.at' Blind.weights b T (G false) A + o.at' Blind.weights b T (G true) A + δ (work b)
  unveiled : ∀ d A b T, d.length = 32 → o.Covers (Blind.weights.timed u t₀ t₁) b T A →
    Calls A (Sum.elim (·.1.renames) fun _ => 0) 0 →
    let G := unveiled shape d; let A := (blindFront r u t₀ t₁).adv A
    adv (Γ (G false) A) (Γ (G true) A) ≤
      o.at' Blind.weights b T (G false) A + o.at' Blind.weights b T (G true) A + δ (work b)
  binding : ∀ A b, (Rogue.weights.timed u t₀ t₁).Bounds A b →
    Γ (binding shape) ((rogueFront r u t₀ t₁).adv A) true ≤ δ (work b)

end Sylvanite.Pw.Harden
