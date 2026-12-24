import Sylvanite.Proof.Math.Passwords.Crowd.Cast
import Sylvanite.Proof.Math.Passwords.RaidCostGame
/-!
Lemmas for hardening with several victims: for sites with the same keys, the client steps, beginnings and finishes of
a site are bisimilar (`Apart`) to those of its share with another, and sending relates back through `Keeps`.
-/
namespace Sylvanite.Pw.Raid
open Final Harden
open Sylvanite.Comp hiding pure
variable {n : ℕ} {K St SK α γ : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-! ### The steps and the shared part -/
namespace Site
variable (u s : Site K St SK)

abbrev Apart (o o' : γ × Site K St SK) : Prop := o.1 = o'.1 ∧ o'.2 = share u o.2 ∧ share s o.2 = o.2

theorem begin_share (h : u.keys = s.keys) (c f) : Bis (Apart u s) (s.begin c f) ((share u s).begin c f) := by
  obtain ⟨_, _⟩ := u
  cases h
  refine (Bis.refl _).bind ?_
  rintro (_ | ⟨_, _, _⟩) _ rfl <;> exact .pure ⟨rfl, rfl, rfl⟩

theorem finish_share (job r x) : Bis (Apart u s) (s.finish job r x) ((share u s).finish job r x) := by
  obtain ⟨_, _, _, _ | _ | _⟩ := job <;> exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩

def _root_.Sylvanite.Pw.Raid.Op.client : Op → Prop
  | .draw _ | .enrol .. | .verify .. | .rekey .. | .again .. | .steal _ => True
  | _ => False

theorem client_share [Channel] (h : u.keys = s.keys) (r r' b) (q : Op) (hq : q.client) :
    Bis (Apart u s) (step shape r b q s) (step shape r' b q (share u s)) := by
  cases q <;> try exact hq.elim
  case draw =>
    simp only [step, show (share u s).pw = s.pw from rfl]
    split
    exacts [.pure ⟨rfl, rfl, rfl⟩, Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩]
  case enrol | verify | rekey => exact begin_share u s h ..
  case again _ i _ =>
    simp only [step, show (share u s).made = s.made from rfl]
    cases s.made[i]?
    exacts [.pure ⟨rfl, rfl, rfl⟩, begin_share u s h ..]
  case steal i =>
    simp only [step, show (share u s).made = s.made from rfl]
    cases s.made[i]? <;> exact .pure ⟨rfl, rfl, rfl⟩

/-- The keys, their secrets and the corrupt keys are as before. -/
def Keeps (s' : Site K St SK) : Prop := s'.keys = s.keys ∧ s'.secrets = s.secrets ∧ s'.corrupt = s.corrupt

theorem send_share (t m net) : Bis (fun o o' => o.1 = o'.1 ∧ o.2 = share o'.2 s ∧ o'.2 = share o'.2 u ∧ u.Keeps o'.2)
    ((share u s).send shape rates t m net) (u.send shape rates t m net) := by
  refine (Bis.refl _).bind ?_
  rintro ⟨_ | _, _⟩ _ rfl <;> exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Site

end Sylvanite.Pw.Raid
