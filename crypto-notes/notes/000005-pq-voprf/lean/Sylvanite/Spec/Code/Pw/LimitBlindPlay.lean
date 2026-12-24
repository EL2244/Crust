import Sylvanite.Spec.Code.Pw.LimitRaidPlay
import Sylvanite.Spec.Passwords.LimitBlind
/-! The game `oblivious` of HardenPlay with the second steps of code/pw/src/limit.rs. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Sylvanite.Pw.Harden

variable [sylvanite_core.Hasher] {η K St SK T : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
  (J : limit.Ledger T) (rate : quota.Rate) (zero : T) (u t₀ t₁ : ℕ) (b : Bool)

def backStep : ∀ q : Timed Blind u t₀ t₁, HardenPlay.Back K St × (Fin u → T) →
    Run η (q.1.Ans × HardenPlay.Back K St × (Fin u → T))
  | (.finish j resp, c), (s, L) => (fun o => (o.1.map fun _ => (), (match o.1, s.book.jobs[j]? with
      | .ok r, some (v, true) => { s with shop := o.2.1, book.stored := s.book.stored ++ [(r, v)] }
      | .ok _, some (v, false) => { s with shop := o.2.1, book.opened := s.book.opened ++ [v] }
      | _, _ => { s with shop := o.2.1 }), o.2.2)) <$> shopStep I ans J rate u t₀ t₁ (.finish j resp, c) (s.shop, L)
  | (q, _), (s, L) => (fun o => (o.1, o.2, L)) <$> s.step I ans b q

/-- The decoy secret is drawn, or it is `d`. -/
noncomputable def blind (d : Option Bytes) : CodeGame η (Timed Blind u t₀ t₁) (·.1.Ans) Bool :=
  let g := HardenPlay.oblivious I ans b
  { σ := HardenPlay.Back K St × (Fin u → T)
    init := (·, fun _ => zero) <$> d.elim g.init fun d => pure { book := { decoy := d } }
    step := fun q s => .pure (backStep I ans J rate u t₀ t₁ b q s)
    tick := fun _ s => s
    judge := fun b' _ => b'
    small := fun q => g.small q.1 ∧ q.2.2.1 < 2 ^ 64
    refuse := fun q => g.refuse q.1 }

end Sylvanite.Impl.Pw.LimitPlay
