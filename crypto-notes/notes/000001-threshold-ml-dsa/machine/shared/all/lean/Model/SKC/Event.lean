import Model.Cons
import Model.RO.RGame
namespace E2E.SKC
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

/-- An honest process of the run rid has sent view tags on y. For a stored name y this is the echo stored, so rid wrote y. -/
def Wrote (s : RWorld K) (rid y : Y) : Prop := ∃ hd i r, .tagged hd rid i r y ∈ s.log
/-- Where stored shares come from. Each name was written in a run, and each key was born in a key generation. A resharing keeps the
key of a share that is stored under the old name. One name, and all names that one run wrote, have one key and one share at each
party. -/
structure Descent (s : RWorld K) : Prop where
  run : ∀ p, ∀ d ∈ s.disk p, (∃ rid, Wrote s rid d.name) ∧ RBorn s d.key
  old : ∀ p, ∀ d ∈ s.disk p, ∀ y, d.old = some y → ∃ p', ∃ d' ∈ s.disk p', d'.name = y ∧ d'.key = d.key
  one : ∀ p p', ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p', (d.name = d'.name ∨ ∃ rid, Wrote s rid d.name ∧ Wrote s rid d'.name) →
    d.key = d'.key ∧ d.old = d'.old ∧ (p = p' → d.share = d'.share)
/-- X gives one secret to all names that one run wrote, and a resharing keeps it. So a key generation with all sharings that descend
from it has one secret. -/
def OneSecret (s : RWorld K) (X : Y → Nat → Int) : Prop :=
  ∀ p, ∀ d ∈ s.disk p, (∀ y, d.old = some y → X d.name = X y) ∧
    ∀ p', ∀ d' ∈ s.disk p', ∀ rid, Wrote s rid d.name → Wrote s rid d'.name → X d.name = X d'.name
/-- proofs/moulin-majority.md, section 3: for each key there is one secret s such that, for each reported sharing, the shares lie on one
sharing of degree f of s and Γ modulo P and of s_1 modulo q, and s passes the key test with t = Ā s, for the shares on real disks, in
any image. A party has its mark once it has output its report. -/
def RConsistent (U : Setup) (E : Env) (s : RWorld K) : Prop :=
  Descent s ∧ ∃ X : Y → Nat → Int, OneSecret s X ∧
    ∀ p y, (p, y) ∈ s.marks → Short (X y) ∧ rowL.KeyTest (X y) ∧ ∃ (k : Key) (fam : Id → Sec),
      tOf (E.xa k.ρ) (X y) = k.t ∧ FitS (U.com p.1).f (U.good p.1) fam (keySec (X y)) ∧ (∃ d ∈ s.disk p, d.name = y) ∧
      ∀ i ∈ U.good p.1, ∀ d ∈ s.disk (atId p.1 i), d.name = y → d.key = k ∧ d.share.sec = fam i
/-- proofs/moulin-majority.md, section 3: for each reported sharing, every honest party of its committee stored a share. Disks keep all
that was ever written. -/
def AllStored (U : Setup) (s : RWorld K) : Prop :=
  ∀ p y, (p, y) ∈ s.marks → ∀ i ∈ U.good p.1, ∃ d ∈ s.disk (atId p.1 i), d.name = y
noncomputable def rbroken (U : Setup) (E : Env) (_ : Unit) (s : RWorld K) : BP K Bool :=
  .ret (decide (¬ (RConsistent U E s ∧ AllStored U s)))

end E2E.SKC
