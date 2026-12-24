import Model.PH.Ready
/-! The shares that ready holders keep, tied to the key and to the commitments. -/
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Kem1}

/-- wh is Ā ŷ for each nonce. -/
def Commits (A : Mat) (a : Sec) (wh : List Fq) : Prop :=
  ∀ c m, c < 32 → m < 2048 → wh.getD (2048 * c + m) 0 = (abar A (polyQ a.q (3840 * c)) (m / 256)).coeff (m % 256)
/-- The clauses of RReady on the process P. -/
def Sits (U : Setup) (s : RWorld K) (hd : Head) (rid : Y) (x : Nat → Int) (d : BatchDraw) (live : Nat → Bool) (fam kf : Id → Sec) (P : RProc K) : Prop :=
  P.i ∈ (U.par hd).hon (U.par hd).S ∧ (∀ n, n < pv → P.out.p n = (fam P.i).p n) ∧ P.out.q = (fam P.i).q ∧ P.share.sec = kf P.i ∧
    (∀ cs t, P.cs = some cs → ((U.par hd).cand cs t).isSome = live t) ∧ P.st = tab 3840 (fun n => (x n : FP) - (d.sh n : FP)) ∧
    ∀ Q ∈ s.procs, Up U hd rid Q → Q.i ≠ P.i → ∀ p n, p < 32 → n < 60 → ownAt P.out p Q.i n = farAt Q.out p P.i n
/-- As RReady, and the shares modulo q, t and the commitments belong to the same values. -/
def RTied (U : Setup) (E : Env) (s : RWorld K) : Prop := ∀ hd rid, (∃ P ∈ s.procs, Up U hd rid P) →
  ∃ k x d live a fam kf, hd.kh = some k ∧ k.t = tOf (E.xa k.ρ) x ∧ Truth (U.par hd) x d live a (keySec x) fam kf ∧
    ∀ P ∈ s.procs, Up U hd rid P → Sits U s hd rid x d live fam kf P ∧ Commits (E.xa k.ρ) a P.wh
noncomputable def runtied (U : Setup) {α : Type} (E : Env) (_ : α) (s : RWorld K) : BP K Bool := .ret (decide ¬ RTied U E s)
end E2E.RO
