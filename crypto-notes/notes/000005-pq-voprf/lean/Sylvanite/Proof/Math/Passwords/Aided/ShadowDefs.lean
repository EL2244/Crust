import Sylvanite.Proof.Math.Passwords.Aided.Defs
/-! The simulator that runs `X` behind a copy of the functionality, in which the layer's sessions are kept too. -/
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} [IsEmpty W.M.E]
  (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

abbrev Buyer (W : World Bytes H O) := W.M.Adv Triple fun _ => Option O

/-- The copy `f` has no inputs; `xs` holds those of the layer's sessions. `ks` and `js` give the copy's numbers of the
keys and sessions of the functionality outside. -/
structure Back where
  t : X.σ
  f : Uc.Fn := {}
  log : List Leak := []
  xs : List (ℕ × Bytes) := []
  (ks js : List ℕ := [])
  job : Option Job := none
  done : Job.Done := .inr (.inl none)
  count : ℕ := 0

namespace Back

def outer (q : (W.M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple) :=
  Comp.ask (R := SumR (SumR W.M.RE (SumR H fun _ => O)) fun _ : Triple => Option O) q

/-- As `access`: what the copy allows is passed on. -/
def allow : ∀ q : (W.M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple, Uc.Fn →
    Buyer W (SumR (SumR W.M.RE (SumR H fun _ => O)) (fun _ => Option O) q × Uc.Fn)
  | .inl (.inl e), _ => isEmptyElim e
  | .inl (.inr (.inl q)), f => (·, f) <$> outer (.inl (.inr (.inl q)))
  | .inl (.inr (.inr p)), f => if f.locked p then pure (W.blank, f) else (·, f) <$> outer (.inl (.inr (.inr p)))
  | .inr (i, t, x), f => match f.spend i t 1 with
    | some g => (·, g) <$> outer (.inr (i, t, x))
    | none => pure (none, f)

variable {X} (b : Back X)

/-- One step of `X`. -/
def ask (q : (M.E ⊕ Bytes) ⊕ Uc.SimQ) : Buyer W (SumR (SumR M.RE H) (Uc.SimQ.Ans Leak) q × Back X) :=
  (fun o => (o.1.1, { b with t := o.1.2, f := o.2 })) <$> (X.step q b.t).sim allow b.f

def load (ld : Load) : Buyer W ((List Leak × Option Bytes) × Back X) :=
  (fun o : (List Leak × Option Bytes) × Back X =>
    let r := o.1.2.filter fun r => (o.2.f.wanted ld).all (· = r)
    ((o.1.1, r), { o.2 with
      log := o.1.1 ++ o.2.log, f.held := o.2.f.held ++ [r], f.named := naming ld r ++ o.2.f.named })) <$>
    b.ask (.inr (.load ld))

def start (k : ℕ) (tag : Bytes) (lens : List ℕ) : Buyer W ((List Leak × Option Bytes) × Back X) :=
  match b.f.held[k]?.join with
  | none => pure (([], none), { b with f.sessions := b.f.sessions ++ [none] })
  | some ref => (fun o : (List Leak × Option Bytes) × Back X =>
    let req := o.1.2.filter fun req => o.2.f.fresh S.reqId ref tag req ∧ lens.length = S.nOut
    ((o.1.1, req), { o.2 with
      log := o.1.1 ++ o.2.log
      f.sessions := o.2.f.sessions ++ [req.map (⟨ref, tag, ·, lens.map fun _ => [], true⟩)] })) <$>
    b.ask (.inr (.start b.f.sessions.length k tag lens))

/-- Closes session `j`. Gives the leakage and, unless the response is refused, the choice of `X`, the tag and the
functions. -/
def shut (j : ℕ) (resp : Bytes) :
    Buyer W ((List Leak × Option (Option (List (Option Bytes)) × Bytes × List Index)) × Back X) :=
  match b.f.sessions[j]?.join with
  | none => pure (([], none), b)
  | some s => (fun o : (List Leak × Option (List (Option Bytes))) × Back X =>
    let f := { o.2.f with sessions := o.2.f.sessions.set j (some { s with isOpen := false }) }
    match if s.isOpen then f.settle S.reqId ver s resp o.1.2 else none with
    | none => ((o.1.1, none), { o.2 with log := o.1.1 ++ o.2.log, f := { f with rejected := f.rejected + 1 } })
    | some (is, f) => ((o.1.1, some (o.1.2, s.tag, is)), { o.2 with log := o.1.1 ++ o.2.log, f })) <$>
    b.ask (.inr (.finish j resp))

/-- The value at a point: bought for an honest key, read for any other. -/
def value : Point → Buyer W O
  | (.own i, t, x) => (·.getD W.blank) <$> outer (.inr (i, t, x))
  | p => outer (.inl (.inr (.inr p)))

def fin (j : ℕ) (resp : Bytes) : Buyer W (Option Bytes × Back X) :=
  match b.xs.lookup j with
  | none => pure (none, b)
  | some x => do
    let o ← b.shut S ver j resp
    match o.1.2.bind fun y => y.2.2.head?.map (·, y.2.1, x) with
    | none => pure (none, o.2)
    | some p => (fun y => (some (W.bytes y), o.2)) <$> value p

def work : Job → Buyer W (Job.Done × Back X)
  | .hash s => (fun y => (.inl y, b)) <$> outer (.inl (.inr (.inl (domain ++ s))))
  | .load pk r => (fun o => (.inr (.inl (o.1.2.map fun _ => b.f.held.length)), o.2)) <$> b.load (.full pk (some r))
  | .start k t x => (fun o => (.inr (.inr (o.1.2.map (·, b.f.sessions.length))),
      { o.2 with xs := (b.f.sessions.length, x) :: o.2.xs })) <$> b.start S k t [x.length]

def view : Peek Leak :=
  ⟨b.log, b.count, if b.f.held.getLast?.join.isSome then some (b.f.held.length - 1) else none, b.done⟩

def step : ∀ q : ((aided M Leak).E ⊕ Bytes) ⊕ Uc.SimQ, Back X →
    Buyer W (SumR (SumR (aided M Leak).RE H) (Uc.SimQ.Ans Leak) q × Back X)
  | .inl (.inl (.inl e)), b => b.ask (.inl (.inl e))
  | .inl (.inr q), b => b.ask (.inl (.inr q))
  | .inl (.inl (.inr (.arm j))), b => pure ((), { b with job := some j })
  | .inl (.inl (.inr .peek)), b => pure (b.view, b)
  | .inl (.inl (.inr (.idle _))), b => pure ((), b)
  | .inl (.inl (.inr (.fin j r))), b => b.fin S ver j r
  | .inr (.key src), b => (fun o : (List Leak × Option (Bytes × Bytes)) × Back X =>
    let f := o.2.f
    let k := o.1.2.filter fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none
    ((o.1.1, k), { o.2 with
      log := o.1.1 ++ o.2.log, count := o.2.count + 1
      f := { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named } })) <$> b.ask (.inr (.key src))
  | .inr (.corrupt i), b => ask { b with f.corrupt := i :: b.f.corrupt } (.inr (.corrupt i))
  | .inr (.accept i t r), b => (fun o : (List Leak × Bool) × Back X =>
    (o.1, { o.2 with log := o.1.1 ++ o.2.log, count := o.2.count + 1 })) <$> b.ask (.inr (.accept i t r))
  | .inr (.respond i t r), b => (fun o : Bytes × Back X =>
    (o.1, { o.2 with f.answers := ((i, t, r), o.1) :: o.2.f.answers })) <$>
      ask { b with f := b.f.grant S.reqId S.nOut i t r } (.inr (.respond i t r))
  | .inr (.load ld), b => match b.job with
    | none => (fun o => (o.1, { o.2 with ks := b.ks ++ [b.f.held.length], count := b.count + 1 })) <$> b.load ld
    | some j => (fun o => (([], none), { o.2 with ks := b.ks ++ [0], job := none, done := o.1 })) <$> b.work S j
  | .inr (.start _ k t lens), b => (fun o => (o.1, { o.2 with
      js := b.js ++ [b.f.sessions.length], count := b.count + 1 })) <$> b.start S (b.ks.getD k 0) t lens
  | .inr (.finish j r), b => (fun o => ((o.1.1, o.1.2.bind (·.1)), { o.2 with count := b.count + 1 })) <$>
      b.shut S ver (b.js.getD j 0) r
  | .inr (.upkeep i), b => b.ask (.inr (.upkeep i))
  | .inr (.permit i t n), b => b.ask (.inr (.permit i t n))
  | .inr (.verdict i t n m v), b => b.ask (.inr (.verdict i t n m v))
end Back

@[reducible] def behind : Simulator (aided M Leak) W Leak := ⟨Back X, { t := X.init }, Back.step S ver⟩

end Sylvanite.Pw
