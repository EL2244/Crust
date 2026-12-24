import Sylvanite.Spec.Math.Passwords.WebRaid.HallDefs
import Sylvanite.Proof.Math.Passwords.Crowd.RaidMain
/-!
The raid with a look at the opened data key: the state `Hall`, its step, the game `hall`, the wins `guessed` and
`caught`, and the weights of its adversaries.
-/
namespace Sylvanite.Pw.Web
open Final Harden
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-- `stop` is written once: `some none` when an expected key is wrong, or the site at the first forgery. `slipped`: a
check on the bytes of a record that was made opened to another key. -/
structure Hall (K St SK : Type) where
  site : Raid.Site K St SK := {}
  stop : Option (Option (Raid.Site K St SK)) := none
  slipped : Bool := false

namespace Hall
variable (s : Hall K St SK)
def truth : Bytes := (s.site.opened.getLast?.map (·.secret)).getD zeros
def told (loud : Bool) (x : Option Bytes) : Bytes := if loud then s.truth else x.getD zeros
def note (x : Option Bytes) : Hall K St SK :=
  { s with stop := s.stop.or (x.elim (some (some s.site)) fun k => if k = s.truth then none else some none) }

/-- The record that call `q` finishes a check on. -/
def checked : Raid.Op → Option Bytes
  | .deliver j _ | .reply j _ => s.site.jobs[j]?.join.bind fun job => match job.kind with
    | .named r _ => r
    | .own i .. => s.site.made[i]?.map (·.record)
    | .set _ => none
  | _ => none

noncomputable def step (loud : Bool) : ∀ q : Loud, Hall K St SK → Hon K St SK (q.Ans × Hall K St SK)
  | .call q, s => (fun o => (o.1, { s with
      site := o.2
      slipped := s.slipped || (o.2.opened.drop s.site.opened.length).any fun y =>
        s.site.made.any fun m => s.checked q = some m.record ∧ m.secret ≠ y.secret })) <$>
      Raid.Site.step shape rates false q s.site
  | .look x, s => pure (s.told loud x, s.note x)
  | .keep c a x, s => (fun o => (o.1, if o.1.isOk then note { s with site := o.2 } x else { s with site := o.2 })) <$>
      Raid.Site.step shape rates false (.enrol c a (pad (s.told loud x)) (pad (s.told loud x))) s.site
end Hall

noncomputable def hall (loud : Bool) (win : ∀ {K St SK}, α → Hall K St SK → Prop) : Game Loud Loud.Ans α where
  σ := Hall
  init := pure {}
  step := Hall.step shape rates loud
  tick _ s := s
  judge a s := by classical exact decide (win a s)

def guessed (g : ℕ) (p : ENNReal) {K St SK} (x : Bytes) (s : Hall K St SK) : Prop :=
  s.site.pw.map Prod.snd = some x ∧ s.site.Fair false g (g + 1) p ∧ s.stop = none
def caught (g : ℕ) (p : ENNReal) {K St SK} (_ : Unit) (s : Hall K St SK) : Prop := ∃ t, s.stop = some (some t) ∧ t.forged ∧ t.Fair false g g p

/-- The bounds of an adversary of the hall: looks are free. -/
def Loud.weights : Weights Loud :=
  let f (w : Raid.Op → ℕ) (k : ℕ) : Loud → ℕ | .call q => w q | .look _ => 0 | .keep .. => k
  { Raid.Op.weights with
    key := f Raid.Op.weights.key 0, theft := f Raid.Op.weights.theft 0, own := f Raid.Op.weights.own 1, call := f (fun _ => 1) 1 }

end Sylvanite.Pw.Web
