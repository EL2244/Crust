import Model.PH.Shut
/-! The shares that ready holders keep. -/
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Kem1}

/-- A living process of the batch hd in the run rid has taken the last reply. -/
def Up (U : Setup) (hd : Head) (rid : Y) (P : RProc K) : Prop :=
  P.dead = false ∧ P.hd = hd ∧ hd.kind = .batch ∧ P.rid = some rid ∧ ∃ cs, P.cs = some cs ∧ cs.length = (U.par hd).k + 9
/-- fam shares the values a of the ideal batch on the draw d, and kf shares x with its Γ modulo P. -/
structure Truth (R : Par) (x : Nat → Int) (d : BatchDraw) (live : Nat → Bool) (a ka : Sec) (fam kf : Id → Sec) : Prop where
  key : Short x ∧ rowL.KeyTest x ∧ FitS R.f (R.hon R.S) kf ka ∧ ∀ n, ka.p n = (keySec x).p n
  out : FitS R.f (R.hon R.S) fam a ∧ ∀ n, n < pv → a.p n = (newB R.f 32 live R.inX (fun _ => 0) (fun _ => 0) d).p n
  mask : ∀ t s, (d.nonceKit t).r s < 16291530649
def RReady (U : Setup) (s : RWorld K) : Prop := ∀ hd rid, (∃ P ∈ s.procs, Up U hd rid P) →
  ∃ x d live a ka fam kf, Truth (U.par hd) x d live a ka fam kf ∧ ∀ P ∈ s.procs, Up U hd rid P →
    P.i ∈ (U.par hd).hon (U.par hd).S ∧ (∀ n, n < pv → P.out.p n = (fam P.i).p n) ∧ P.out.q = (fam P.i).q ∧ P.share.sec = kf P.i ∧
    (∀ cs t, P.cs = some cs → ((U.par hd).cand cs t).isSome = live t) ∧ P.st = tab 2816 (fun n => (x n : FP) - (d.sh n : FP)) ∧
    ∀ Q ∈ s.procs, Up U hd rid Q → Q.i ≠ P.i → ∀ p n, p < 32 → n < 60 → ownAt P.out p Q.i n = farAt Q.out p P.i n
noncomputable def runready (U : Setup) {α : Type} (_ : Env) (_ : α) (s : RWorld K) : BP K Bool := .ret (decide ¬ RReady U s)
end E2E.RO
