import Model.AM.WithC
import Model.AM.Eng
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel

inductive EQ
  | run (q : EngQ)
  | expose (i : Id)
/-- The state after the exposure of i. -/
def expo (s : ES) (i : Id) : ES := (s.1.addC i, wipe (s.1.addC i).C s.2.1, release s.1.C s.2.1 s.2.2 i)
def projTo (C' : Id → Bool) (s : ES) : ES :=
  ({ s.1 with C := C' }, wipe C' s.2.1,
   { join := fun j => if C' j then none else (s.2.2.join j).map fun J => { J with known :=
        ⟨fun l a b n => if C' a || C' b then (view s.1.C s.2.1 j J).s.p l a b n else J.known.p l a b n,
         fun l a b n => if C' a || C' b then (view s.1.C s.2.1 j J).s.q l a b n else J.known.q l a b n⟩ }
     tr := fun j => if C' j then [] else s.2.2.tr j
     dead := fun j => !C' j && s.2.2.dead j
     tags := s.2.2.tags.filter fun g => !C' g.i })
def BadAt (s : ES) (x : RunIn) : Prop :=
  if s.1.kind = .reshare then PR.badR s.1 s.2.1 s.2.2 x else if s.1.pk then PP.bad s.1 s.2.1 s.2.2 x else PE.bad s.1 s.2.1 s.2.2 x
/-- The state after a step, from its answer. -/
noncomputable def adv (R : Par) (t : RunSt) : RunIn → RunOut → RunSt
  | .join i J, .msg m => { t with join := upd t.join i (some J), tr := upd t.tr i [], tags := R.newTags J i [] m ++ t.tags }
  | .reply i y, o => match t.join i, o with
    | some J, .msg m => { t with tr := upd t.tr i (t.tr i ++ [y]), tags := R.newTags J i (t.tr i ++ [y]) m ++ t.tags }
    | some _, .pass .. => { t with tr := upd t.tr i (t.tr i ++ [y]) }
    | some _, _ => if t.dead i ∨ R.stop i ≤ (t.tr i).length then t else { t with dead := upd t.dead i true }
    | none, _ => t
  | .fin i, .disclose _ => { t with dead := upd t.dead i true }
  | _, _ => t
def Hon (R : Par) (t : RunSt) : Prop := ∀ j J, t.join j = some J → R.C j = false
def StmtAdv : Prop := ∀ (R : Par) ω t x, (R.step ω t x).2 = adv R t x (R.step ω t x).1
def StmtRel : Prop := ∀ (R : Par) ω t i, R.C i = false → PE.Inv R ω t →
  PE.Inv (R.addC i) ω (release R.C ω t i) ∧ PE.Inv (R.addC i) (expo (R, ω, t) i).2.1 (expo (R, ω, t) i).2.2
def StmtOut : Prop := ∀ (R : Par) ω t c0, R.Ok → R.kind ≠ .reshare → StructKB R t c0 → ConsAll R ω t →
  (∀ n, Cons ptP R.f (R.hon R.S) fun j => (R.outAt ω t c0 j).p n) ∧ ∀ n, Cons ptQ R.f (R.hon R.S) fun j => (R.outAt ω t c0 j).q n

end E2E.AD
