import Model.RO.RGame
import Model.Cons
/-! Shares that honest holders send in a phase. -/
namespace E2E
open MM Fields Classical Skel

/-- Phase number, step and shares of an entry: all values v, or the first value of part 0. -/
def What.share : What → Vec → Option (Nat × Nat × List FP)
  | .v _ I _, u => some (phNo I, 1, u.p)
  | .row _ I _, u => some (phNo I, 2, u.p.take 1)
  | _, _ => none
/-- The lists in F come from honest holders, have one length, and lie on polynomials of degree f. -/
def OnLine (R : Par) (F : Id → List FP → Prop) : Prop := ∃ (n : Nat) (fam : Nat → Id → FP) (x : Nat → FP),
  (∀ t, Fit ptP R.f (R.hon R.S) (fam t) (x t)) ∧ ∀ j l, F j l → j ∈ R.hon R.S ∧ l = tab n (fam · j)
def FitSaid (U : Setup) (s : World) : Prop := ∀ (n : Nat) r p a, s.runs[n]? = some r →
  OnLine (U.par r.hd) fun j l => ∃ w v, s.Said n j w v ∧ w.share v = some (p, a, l)
noncomputable def unfit (U : Setup) {α : Type} (_ : Env) (_ : α) (s : World) : Prog VQ VA Bool := .ret (decide ¬ (FitSaid U s ∧ Rooted s))

namespace RO
variable {K : Kem1}
/-- Replies to phases, and the entries that come back, with process and phase. -/
def RAns.ent : RAns K → Vec | .msg m .. => m.ent | _ => .nil
def replay : List (Nat × Nat × RReply × Bytes × Nat) → Prog (RCmd K) (RAns K) (List (Nat × Nat × Vec))
  | [] => .ret []
  | x :: l => .ask (.phase x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun a => (replay l).map ((x.1, x.2.1, a.ent) :: ·)
/-- Batches on one name have one key, and the entries of distinct processes fit. -/
def RFit (U : Setup) (s : RWorld K) (o : List (Nat × Nat × Vec)) : Prop :=
  (∀ P ∈ s.procs, ∀ Q ∈ s.procs, P.hd.kind = .batch → Q.hd.kind = .batch → P.name = Q.name → P.hd.kh = Q.hd.kh) ∧
  ((o.map (·.1)).Nodup → ∀ hd rid p a, OnLine (U.par hd) fun j l => ∃ e ∈ o, e.2.2.p ≠ [] ∧ ∃ P φ, s.procs[e.1]? = some P ∧ P.hd = hd ∧
    P.rid = some rid ∧ P.i = j ∧ P.phases[e.2.1]? = some φ ∧ phNo φ.I = p ∧ φ.r = a + 1 ∧ l = if a = 1 then e.2.2.p else e.2.2.p.take 1)
noncomputable def runfit (U : Setup) (_ : Env) (o : List (Nat × Nat × Vec)) (s : RWorld K) : BP K Bool := .ret (decide ¬ RFit U s o)
end RO
end E2E
