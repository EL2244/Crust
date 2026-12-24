import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Final.Simulator
import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Final.Password
import Sylvanite.Spec.Final.RedOne
/-!
The interface between the generic reductions and a concrete scheme: the laws that a scheme and its simulated client
obey under a fixed function, bounds on the hash queries of each call, and the zero and KDF core statements.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type}

namespace Scheme
variable (S : Scheme Q R Leak) (X : S.ClientSim) (M : Model Q R)

/-- Honest keys and the simulated client under `H`. `reply` is the answer to a simulated request,
and `again` the answer to a request that repeats one with a known response; both are public. -/
structure HonestLaws (reply : X.St → Comp Q R Bytes)
    (again : (pk tag req resp : Bytes) → Comp Q R (Leak × Option Bytes)) (H : ∀ q, R q) : Prop where
  names : X.Names H
  consistent : S.Consistent H
  loads : ∀ s ∈ S.seed.support, ∀ l sk pk, May H (S.keyGen s) (l, some (sk, pk)) →
    ∃ l' ck, Gives H (S.validate pk (some (S.ref sk))) (l', some ck) ∧ S.cref ck = S.ref sk
  answer : ∀ s ∈ S.seed.support, ∀ l sk pk, May H (S.keyGen s) (l, some (sk, pk)) →
    ∀ l' ck, Gives H (S.validate pk (some (S.ref sk))) (l', some ck) → ∀ t lens l₁ req st,
    May H (X.start ck t lens) (l₁, some (req, st)) → ∃ resp, Gives H (reply st) resp ∧
      (∀ req', S.reqId req' = S.reqId req →
        (S.blindEval sk t req').eval H = (again pk t req' resp).eval H) ∧
      (∀ o, May H (S.blindEval sk t req) o → o.2 = some resp) ∧
      ∀ o, May H (X.finish st resp) o → o.1.2 = some (lens.map fun _ => X.one)
  /-- An accepted response has one deviation for each input. -/
  devs : ∀ ck t lens l req st, May H (X.start ck t lens) (l, some (req, st)) → ∀ resp l' d st',
    May H (X.finish st resp) ((l', some d), st') → d.length = lens.length
  once : ∀ st resp o st', May H (X.finish st resp) (o, st') → ∀ resp' o' st'',
    May H (X.finish st' resp') (o', st'') → o'.2 = none

/-- Direct evaluation and its last query under `H`. -/
structure LastLaws (L : S.Last) (H : ∀ q, R q) : Prop where
  name : ∀ ref, ∃ nm, Gives H (L.name ref) nm
  point : ∀ sk t x, ∃ o, Gives H (L.point sk t x) o ∧
    (∀ q nm, o = some q → Gives H (L.name (S.ref sk)) nm → L.parse q = some (nm, t, x)) ∧
    ∃ l l' ok, Gives H (S.evaluate sk t x) (l, o.map fun q => L.out q (H q)) ∧
      Gives H (L.permit (S.ref sk) t x.length) (l', ok) ∧ (o.isSome → ok) ∧
      (ok = o.isSome → l' = l) ∧ ∀ y, ∃ l'', Gives H (S.verify sk t x y)
        (l'', decide (o.map (fun q => L.out q (H q)) = some y)) ∧
        (ok = o.isSome → Gives H (L.verdict (S.ref sk) t x.length y.length
          (decide (o.map (fun q => L.out q (H q)) = some y))) l'')

/-- Bounds on the hash queries of each call. -/
structure Costs (cKey cLoad cBlind cEval cFin cVal : ℕ) : Prop where
  derive : ∀ m l, (S.derive m l).QBound 1
  keyGen : ∀ s, (S.keyGen s).QBound cKey
  upkeep : ∀ k, (S.upkeep k).QBound cKey
  validate : ∀ pk r, (S.validate pk r).QBound cLoad
  shorten : ∀ pk, (S.shorten pk).QBound cLoad
  stored : ∀ sh r, (S.stored sh r).QBound cLoad
  blind : ∀ k t xs, (S.blind k t xs).QBound cBlind
  start : ∀ k t l, (X.start k t l).QBound cBlind
  blindEval : ∀ k t r, (S.blindEval k t r).QBound cEval
  finalize : ∀ st r, (S.finalize st r).QBound cFin
  finish : ∀ st r, (X.finish st r).QBound cFin
  evaluate : ∀ k t x, (S.evaluate k t x).QBound cVal
  verify : ∀ k t x y, (S.verify k t x y).QBound cVal
  xfn : ∀ k d t x, (X.fn k d t x).QBound cVal
  fn : ∀ pk r t x, (S.fn pk r t x).QBound (cLoad + cVal)

/-- The key is valid under the reference and permits the tag, yet its function has no value at one of the points. -/
def undefined (L : S.Last) (c : (Bytes × Bytes) × List (Bytes × Bytes)) : Comp Q R Bool := do
  let (_, some ck) ← S.validate c.1.1 (some c.1.2) | pure false
  (!·) <$> every (c.2.map fun tx => do
    let (_, ok) ← L.permit (S.cref ck) tx.1 tx.2.length
    (fun y => !ok || y.isSome) <$> S.fn c.1.1 (S.cref ck) tx.1 tx.2)

/-- An adversary with at most `qH` hash queries that names at most `u` keys and `n` points in all names an
`undefined` point with probability at most `ε qH u n`. -/
def ZeroCore (L : S.Last) (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : M.Adv Empty Empty.elim (List ((Bytes × Bytes) × List (Bytes × Bytes)))) qH u n,
    Hashes A qH →
    Pr (M.run (do
      let (cs, _) ← serve (σ := Unit) (fun q => q.elim) A ()
      if cs.length ≤ u ∧ (cs.map (·.2.length)).sum ≤ n then
        hon (every (cs.map fun c => (!·) <$> S.undefined L c)) else pure true)) (· = false)
      ≤ ε qH u n

/-- Derived seeds are as good as fresh ones. -/
def KdfCore (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : M.Adv Srv (Srv.Ans Leak) α) qH u, Hashes A qH → Calls A Srv.wKey u →
    Close (ε qH u) (S.real A) (S.fresh.real A)

end Scheme
end Sylvanite.Final
