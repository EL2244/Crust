import Sylvanite.Spec.Passwords.YardSealed
import Sylvanite.Spec.Math.Passwords.Yard.Defs
import Sylvanite.Spec.Math.Passwords.Sealed.Alike
/-! The layers that play the game of YardSealed over the raid. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (tenant : Bytes) (tested : Bytes → Bool)

def Errand.key (e : Errand St) : Option Bytes := match e.task with | .set _ r => some r.secret | _ => none
def Ways.fresh (w w' : Ways K St) : List Bytes := (w'.jobs.drop w.jobs.length).filterMap (·.bind Errand.key)
/-- The renewal sets a password that the layer knows. -/
def known (n : Bytes × Option Bytes × Bytes × Option (Opened ⊕ ℕ)) : Bool := n.2.2.2.elim n.2.1.isSome Sum.isLeft

/-- Enrolments seal `f k` in place of `k` in the world `false` of the raid. -/
def aim (f : Bytes → Bytes) : ∀ a : Act Loud K St SK, Acts Loud Loud.Ans K St SK (a.Ans Loud.Ans)
  | .game (.call (.enrol c a _ k)) => Acts.game (Loud.call (.enrol c a (if (f k).length = k.length then f k else k) k))
  | a => Comp.ask a

def steer (twin : Bool) (f : Bytes → Bytes) (p : Acts Loud Loud.Ans K St SK α) : Acts Loud Loud.Ans K St SK α :=
  if twin then p.subst (aim f) else p

def Veil.other (v : Veil) (k : Bytes) : Bytes := (v.pairs.lookup k).getD k

/-- As `veiled`. With `twin`, the second key of each pair goes into the raid beside the first. -/
noncomputable def Ways.veiled (real twin : Bool) : ∀ q : Op, Ways K St × Veil →
    Acts Loud Loud.Ans K St SK (q.Ans × Ways K St × Veil)
  | .enrol c d a pw, (w, v) => do
    let x ← Acts.own (Comp.ask (R := Call.Ans) (.rand 32))
    let test := pw = none ∧ tested a
    let (o, w') ← steer twin (fun k => if test then x else k) (w.step shape tenant (.enrol c d a pw))
    pure (o, w', if test then { v with pairs := v.pairs ++ (w.fresh w').map (·, x) } else { v with plain := w.fresh w' ++ v.plain })
  | .renew c d i, (w, v) => (fun o => (o.1, o.2, { v with
      plain := ((w.renewals[i]?.join.filter known).toList.map (·.2.2.1)) ++ v.plain })) <$>
      steer twin v.other (w.step shape tenant (.renew c d i))
  | .answer d j src clash, (w, v) => (fun o =>
      ((o.1.1, o.1.2.map (Prod.map (Except.map (v.hide real)) id)), o.2, { v with
        plain := (if w.jobs[j]?.join.any (·.number = none) then (Out.key o.1.2).toList else []) ++ v.plain })) <$>
      w.step shape tenant (.answer d j src clash)
  | q, (w, v) => (fun o => (o.1, o.2, v)) <$> w.step shape tenant q

noncomputable def veiling (real twin : Bool) : Cast Loud Loud.Ans Op Op.Ans where
  ω K St _ := Ways K St × Veil
  init := ({}, {})
  step := Ways.veiled shape tenant tested real twin

open Classical in
/-- The adversary of the raid. It also returns whether the veil is whole and no forgery has stopped it. -/
noncomputable def swapper {Leak} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
    {α} (tenant : Bytes) (tested : Bytes → Bool) (A : Adv M Leak Op Op.Ans α) : Adv M Leak Raid.Op Raid.Op.Ans (α × Bool) :=
  (fun o => (o.1.1, o.1.2 && !o.2)) <$>
    quiet.full ((fun o => (o.1, decide o.2.2.Whole)) <$> (veiling shape tenant tested true true).full T hard A)

end Sylvanite.Pw.Yard
