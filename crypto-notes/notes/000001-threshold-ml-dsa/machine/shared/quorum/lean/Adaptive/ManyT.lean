import Adaptive.Many
/-! The strong form in the game with a clock. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y Mat Sis)

variable {Q σ : Type} (m : Machine Q σ) (C : Clock)
noncomputable def stepMT (W : Num → Com) (s : World σ × Time × Reqs) (c : Timed Q) : Prog Q Y (Ans × World σ × Time × Reqs) :=
  (stepT m W C (s.1, s.2.1) c).map fun r => (r.1, r.2.1, r.2.2, c.cmd.toList.flatMap (begins s.1 · r.2.1) ++ s.2.2)
/-- As wonM, where Calm may stand in the place of the premise on sessions. -/
noncomputable def wonMT (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (ok : Many → State σ Reqs → Prop) (o : Many)
    (s : State σ (Time × Reqs)) : Prog Q Y Bool :=
  if s.2.1.flag then .ret true
  else if (Calm s.1 C s.2.2.1 ∨ ¬ s.2.1.NoGood s.1) ∧ s.2.1.Born m o.1.nat ∧ o.2.2.Nodup ∧ ok o (s.1, s.2.1, s.2.2.2) then
    (o.2.2.mapM fun x => verify o.1.nat o.2.1.nat x.nat).map (·.all (· != some false))
  else .ret false
/-- The three claims for the chances x ok. -/
def Three (x : (Many → State Lang.Store Reqs → Prop) → Rat) (B : RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) (z : Size) (ν : Nat)
    (γ : Rat) : Prop :=
  BoundsM (x (More (z.n + 1))) B.1 z ν γ ∧ Bounds (x (More 1)) 0 B.2.1 z ν γ ∧ BelowS (x fun o _ => Twin o) B.2.2 z ν γ
def StrongTA (code : Entry → Lang.Proc)
    (red : (Num → Com) → Clock → AdvA (Timed XQ) Many → Size → RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → Three (fun ok => chance (adaptive Timed.cmd (stepMT (codeMachine code) C))
    (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A) (red W C A z) z ν γ
end Threshold.Moulin
