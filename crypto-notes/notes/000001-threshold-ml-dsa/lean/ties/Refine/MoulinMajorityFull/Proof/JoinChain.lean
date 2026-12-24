import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.LocalRulesReplay
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} {α β D O E : Type} (k : Kit G) (X : Tables)

theorem next_host (p : Prog Query Query.Ans α) : ∀ (h : Host) (made : List Answer) (out left : Option (Option Bytes)),
    match next X p ⟨[], some h, made, out, left, false⟩ with | .stop _ => False | _ => True := by
  induction p with
  | ret a => intro h made out left; trivial
  | draw p k ih => intro h made out left; exact ih _ h made out left
  | ask q k ih =>
    intro h made out left
    cases q with
    | fn g => exact ih _ h made out left
    | ora z => exact ih _ h made out left
    | trade m => trivial
    | leave m => exact ih () h made out (some m)
    | spent => trivial
    | fresh pu => exact ih _ _ _ out left
    | lacks a => exact ih _ _ _ out left
    | create a x => exact ih _ _ _ out left
    | filled e => exact ih _ _ _ out left
    | dec ct => exact ih _ _ _ out left

theorem upto_waits_left (p : Prog Query Query.Ans α) : ∀ (l : Line),
    match upto X p l with | (.waits _ _, l') => l'.left = none | _ => True := by
  induction p with
  | ret a => intro l; trivial
  | draw p k' ih => intro l; exact ih _ l
  | ask q k' ih =>
    intro l
    obtain ⟨past, host, made, out, left, stopped⟩ := l
    cases q with
    | fn g => exact ih _ _
    | ora z => exact ih _ _
    | spent => trivial
    | leave m' => cases stopped <;> exact ih () _
    | trade m' =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · rfl
        · cases a <;> first | exact ih _ _ | trivial
      · trivial
    | fresh pu =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | trivial | exact ih _ _
        · cases a <;> first | trivial | exact ih _ _
      · trivial
    | lacks a' =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | trivial | exact ih _ _
        · cases a <;> first | trivial | exact ih _ _
      · trivial
    | create a' x =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | trivial | exact ih _ _
        · cases a <;> first | trivial | exact ih _ _
      · trivial
    | filled e =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | trivial | exact ih _ _
        · cases a <;> first | trivial | exact ih _ _
      · trivial
    | dec ct =>
      cases stopped
      · rcases past with _ | ⟨a, rest⟩
        · cases host <;> first | trivial | exact ih _ _
        · cases a <;> first | trivial | exact ih _ _
      · trivial

def ChainAt (P : Prg (β × Here G)) (c : Chain D) (p : Paused G β) : Prop :=
  ∃ m l₀, upto X P.run (Line.start c.tape none) = (.waits m p.prog, l₀)

end Refine.MoulinMajorityFull
