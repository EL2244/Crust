import Sylvanite.Spec.Final.Server
/-!
Pseudorandomness against malicious clients: the POPRF game with many keys, corruption and watched
sessions. In the ideal world outputs come from a random function, and a simulator answers
everything else, hash queries included.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- What the simulator is asked. It sees no input or output of an honest party, only lengths
and verdicts. -/
inductive SimQ
  | key (src : Option (ℕ × Bytes))
  | corrupt (i : ℕ)
  | upkeep (i : ℕ)
  /-- Whether a request is answered, and then the answer. -/
  | accept (i : ℕ) (tag req : Bytes)
  | respond (i : ℕ) (tag req : Bytes)
  /-- Whether a direct evaluation returns a value. -/
  | permit (i : ℕ) (tag : Bytes) (len : ℕ)
  /-- The leakage of a test with the given verdict. -/
  | verdict (i : ℕ) (tag : Bytes) (len outLen : ℕ) (b : Bool)
  /-- The request, the response, and whether the client returns outputs. -/
  | session (i : ℕ) (tag : Bytes) (lens : List ℕ)
  | start (i : ℕ) (tag : Bytes) (lens : List ℕ)
  | finish (j : ℕ) (resp : Bytes)

abbrev SimQ.Ans (Leak : Type) : SimQ → Type
  | .key _ => List Leak × Option (Bytes × Bytes)
  | .corrupt _ => Option Bytes
  | .upkeep _ => List Leak × Option Bytes
  | .accept .. => List Leak × Bool
  | .respond .. => Bytes
  | .permit .. => List Leak × Bool
  | .verdict .. => List Leak
  | .session .. => List Leak × Option Bytes × Option Bytes × Bool
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Bool

/-- A simulator for adversaries of the model `M`. It runs in a model `M'` of its own, and its one
game oracle is the limited access to the random function. -/
structure Simulator {Q R Q' R'} (M : Model Q R) (M' : Model Q' R') (Leak : Type) where
  σ : Type
  init : σ
  step : ∀ q : (M.E ⊕ Q) ⊕ SimQ, σ →
    M'.Adv Triple (fun _ => Option Bytes) (SumR (SumR M.RE R) (SimQ.Ans Leak) q × σ)

/-- The random function, the points that the simulator has paid for, and whether it was ever
refused. -/
structure Fn where
  table : Log Triple fun _ => Bytes := []
  used : List Triple := []
  refused : Bool := false

namespace Scheme
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak) {α : Type}

noncomputable def rand (p : Triple) (f : Fn) : PMF (Bytes × Fn) :=
  (ro (fun _ => S.out) p f.table).map fun o => (o.1, { f with table := o.2 })

/-- `nOut` points for each counted request under that key and tag; any point of a corrupt key. -/
noncomputable def limited (b : Book) (p : Triple) (f : Fn) : Comp Q' R' (Option Bytes × Fn) :=
  if p.1 ∈ b.corrupt ∨ p ∈ f.used then Prod.map some id <$> Comp.coin (S.rand p f)
  else if (f.used.countP fun u => (u.1, u.2.1) = (p.1, p.2.1)) < b.cnt p.1 p.2.1 * S.nOut then
    Prod.map some id <$> Comp.coin (S.rand p { f with used := p :: f.used })
  else pure (none, { f with refused := true })

/-- One step of the simulator under the book `b`. -/
noncomputable def simStep (b : Book) (q : (M.E ⊕ Q) ⊕ SimQ) (s : X.σ × Fn) :
    M'.Prog (SumR (SumR M.RE R) (SimQ.Ans Leak) q × (X.σ × Fn)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> serve (S.limited b) (X.step q s.1) s.2

/-- The values of the random function at `(i, tag, x)` for each `x`. -/
noncomputable def rands (i : ℕ) (t : Bytes) : List Bytes → Fn → PMF (List Bytes × Fn)
  | [], f => PMF.pure ([], f)
  | x :: xs, f => (S.rand (i, t, x) f).bind fun o => (rands i t xs o.2).map (Prod.map (o.1 :: ·) id)

/-- The answer to a call, under the book `b` of the calls before it. -/
noncomputable def idealCall (b : Book) : ∀ q : Srv, X.σ × Fn → M'.Prog (q.Ans Leak × (X.σ × Fn))
  | .key src, s => S.simStep X b (.inr (.key src)) s
  | .corrupt i, s => S.simStep X (S.note b (.corrupt i) none) (.inr (.corrupt i)) s
  | .upkeep i, s => S.simStep X b (.inr (.upkeep i)) s
  | .start i t xs, s => S.simStep X b (.inr (.start i t (xs.map List.length))) s
  | .finish j resp, s => S.simStep X b (.inr (.finish j resp)) s
  | .eval i t req, s => do
    let ((l, ok), s) ← S.simStep X b (.inr (.accept i t req)) s
    if !ok then pure ((l, none), s) else
    (fun o => ((l, some o.1), o.2)) <$>
      S.simStep X (b.answer (i, t, S.reqId req)) (.inr (.respond i t req)) s
  | .value i t x, s => do
    let ((l, ok), s) ← S.simStep X b (.inr (.permit i t x.length)) s
    if !ok then pure ((l, none), s) else
    (fun o => ((l, some o.1), s.1, o.2)) <$> Comp.coin (S.rand (i, t, x) s.2)
  | .check i t x y, s => do
    let ((_, ok), s) ← S.simStep X b (.inr (.permit i t x.length)) s
    let (y', f) ← Comp.coin (S.rand (i, t, x) s.2)
    let v := ok && decide (y' = y)
    (fun o => ((o.1, v), o.2)) <$> S.simStep X b (.inr (.verdict i t x.length y.length v)) (s.1, f)
  | .session i t xs shown, s => do
    let ((l, req, resp, ok), s) ← S.simStep X b (.inr (.session i t (xs.map List.length))) s
    if !(ok && shown) then pure ((l, req, resp, none), s) else
    (fun o => ((l, req, resp, some o.1), s.1, o.2)) <$> Comp.coin (S.rands i t xs s.2)

noncomputable def idealStep : ∀ q : (M.E ⊕ Q) ⊕ Srv, Book × X.σ × Fn →
    M'.Prog (SumR (SumR M.RE R) (Srv.Ans Leak) q × (Book × X.σ × Fn))
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> S.simStep X s.1 (.inl q) s.2
  | .inr q, s => (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> S.idealCall X s.1 q s.2

/-- The output of `A` in the ideal world. -/
noncomputable def ideal (A : M.Adv Srv (Srv.Ans Leak) α) : PMF α :=
  M'.run (Prod.fst <$> A.sim (S.idealStep X) ({}, X.init, {}))

noncomputable def poprfAdv (A : M.Adv Srv (Srv.Ans Leak) Bool) : ℝ≥0∞ := adv (S.real A) (S.ideal X A)

end Scheme
end Sylvanite.Final
