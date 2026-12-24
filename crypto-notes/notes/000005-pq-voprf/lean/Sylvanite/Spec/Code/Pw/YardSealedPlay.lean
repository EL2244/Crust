import Sylvanite.Spec.Code.Pw.YardPlay
import Sylvanite.Spec.Passwords.YardSealed
/-! The game of Spec/Passwords/YardSealed, line by line, with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard
variable [Pw.Raid.Channel]
variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
  (rates : Array quota.Rate 2#usize) (tenant : Bytes) (tested : Bytes → Bool) (real : Bool)

def State.drawn (s t : State K St SK) : List Bytes := (t.jobs.drop s.jobs.length).filterMap fun
  | some (.Set _ k _, _) => some (bV k)
  | _ => none

noncomputable def veiled : ∀ q : Op, State K St SK × Veil → PMF (Run η (q.Ans × State K St SK × Veil))
  | .enrol c d a pw, (s, v) => (s.step I ans rates tenant (.enrol c d a pw)).map fun r => do
    let x : Bytes ← fun h => some (ans (.rand 32) h)
    let (o, t) ← r
    pure (o, t, if pw = none ∧ tested a then { v with pairs := v.pairs ++ (s.drawn t).map (·, x) }
      else { v with plain := s.drawn t ++ v.plain })
  | .renew c d i, (s, v) => (s.step I ans rates tenant (.renew c d i)).map ((fun o => (o.1, o.2, { v with
      plain := ((s.renewals[i]?.join.filter (!·.2)).toList.map (bV ·.1.secret)) ++ v.plain })) <$> ·)
  | .answer d j src clash, (s, v) => (s.step I ans rates tenant (.answer d j src clash)).map ((fun o =>
      ((o.1.1, o.1.2.map (Prod.map (Except.map (v.hide real)) id)), o.2, { v with
        plain := (if s.jobs[j]?.join.any (·.2.mark = .other) then (Out.key o.1.2).toList else []) ++ v.plain })) <$> ·)
  | q, (s, v) => (s.step I ans rates tenant q).map ((fun o => (o.1, o.2, v)) <$> ·)

/-- The verdict reads the book, `first` and the veil. -/
noncomputable def kept {α} (judge : α → Raid.Site K St SK → Option (Raid.Site K St SK) → Veil → Bool) :
    CodeGame η Op Op.Ans α :=
  { yard I ans rates tenant fun (_ : α) _ _ => false with
    σ := State K St SK × Veil
    init := pure ({}, {})
    step := veiled I ans rates tenant tested real
    tick := fun _ s => s
    judge := fun a s => judge a s.1.site.view s.1.first s.2 }

end Sylvanite.Impl.Pw.YardPlay
