import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Uc.Bound
import Sylvanite.Spec.Uc.Simulator
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Proof.Math.Oracle.Sim
/-! The laws and cores on which the simulation theorem rests, and the first hybrid of its proof. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak N : Type}

/-! ### Renaming entries of a random oracle, and the laws and costs of the scheme -/

/-- A query, or a query whose output part is filed under a name. -/
inductive RQ (Q N : Type)
  | plain (q : Q)
  | named (q : Q) (n : N)

abbrev RProg (Q N A : Type) := Comp (RQ Q N) fun _ => A

/-- Names are ignored. -/
def RQ.semA : RQ Q N → Comp Q (fun _ => A) A
  | .plain q => Comp.ask q
  | .named q _ => Comp.ask q

/-- The output part comes from a second oracle, at the name. -/
def RQ.semB {Rest : Type} (split : A ≃ O × Rest) :
    RQ Q N → Comp (Q ⊕ N) (SumR (fun _ => A) fun _ => O) A
  | .plain q => Comp.ask (Q := Q ⊕ N) (R := SumR (fun _ => A) fun _ => O) (.inl q)
  | .named q n => do
    let a ← Comp.ask (Q := Q ⊕ N) (R := SumR (fun _ => A) fun _ => O) (.inl q)
    let y ← Comp.ask (Q := Q ⊕ N) (R := SumR (fun _ => A) fun _ => O) (.inr n)
    pure (split.symm (y, (split a).2))

/-- Queries and names do not correspond one to one. -/
def Clash (u : List (RQ Q N)) : Prop :=
  (∃ q n, .plain q ∈ u ∧ .named q n ∈ u) ∨
    ∃ q n q' n', .named q n ∈ u ∧ .named q' n' ∈ u ∧ ¬ (q = q' ↔ n = n')

/-- The program with the list of its queries. -/
def traced {α} (c : RProg Q N A α) : RProg Q N A (α × List (RQ Q N)) :=
  c.sim (fun x u => (·, x :: u) <$> Comp.ask x) []

variable [DecidableEq Q] [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)

variable {P} (U : Aux P) (bytes : O → Bytes)

/-- `sk` was generated with public key `pk`. -/
def Made (S : Scheme Q (fun _ => A) Leak) (H : Q → A) (sk : S.SK) (pk : Bytes) : Prop :=
  ∃ s ∈ S.seed.support, ∃ l, May H (S.keyGen s) (l, some (sk, pk))

/-- Facts that do not depend on the hash function. -/
structure Static (free : Q → Prop) : Prop where
  bytes_inj : Function.Injective bytes
  enc_inj : Function.Injective P.enc
  dev_one : ∀ d, P.dev d = 1 ↔ d = C.one
  last_read : ∀ q a, P.read q = some a → P.last a = q
  out : ∀ q a, P.out q a = bytes (P.split a).1
  free : ∀ q, free q → P.read q = none ∧ P.keep q = false
  keep : ∀ q, P.keep q → P.read q = none
  /-- Fresh inputs have acceptable lengths. -/
  nonce : ∀ ys : List O, ys.length = S.nOut → U.okLens (ys.map fun y => (bytes y).length)

open Classical in
/-- No query of `c` is in `p`. -/
def Avoids {α} (c : Comp Q (fun _ => A) α) (p : Q → Prop) : Prop :=
  c.Cost (fun q => if p q then 1 else 0) 0

/-- Only the last step of an evaluation asks a last query, and symbols need no kept query. -/
structure Apart : Prop where
  derive : ∀ m l, Avoids (S.derive m l) (P.read · ≠ none)
  keyGen : ∀ s, Avoids (S.keyGen s) (P.read · ≠ none)
  upkeep : ∀ k, Avoids (S.upkeep k) (P.read · ≠ none)
  blindEval : ∀ k t r, Avoids (S.blindEval k t r) (P.read · ≠ none)
  again : ∀ pk t r a, Avoids (U.again pk t r a) (P.read · ≠ none)
  validate : ∀ pk r, Avoids (S.validate pk r) (P.read · ≠ none)
  stored : ∀ sh r, Avoids (S.stored sh r) (P.read · ≠ none)
  blind : ∀ k t xs, Avoids (S.blind k t xs) (P.read · ≠ none)
  start : ∀ k t l, Avoids (C.start k t l) (P.read · ≠ none)
  finish : ∀ st r, Avoids (C.finish st r) (P.read · ≠ none)
  permit : ∀ r t n, Avoids (P.permit r t n) (P.read · ≠ none)
  verdict : ∀ r t n m b, Avoids (P.verdict r t n m b) (P.read · ≠ none)
  extract : ∀ L pk ck, Avoids (P.extract L pk ck) (P.read · ≠ none)
  symbol : ∀ k r t x, Avoids (P.symbol k r t x) fun q => P.read q ≠ none ∨ P.keep q

/-- The laws under a fixed hash function. -/
structure Laws (H : Q → A) : Prop where
  key : S.KeyLaws H
  honest : S.HonestLaws C U.reply U.again H
  last : S.LastLaws P.toLast H
  derive : ∀ m ∈ S.master.support, ∀ l, ∃ s ∈ S.seed.support, Gives H (S.derive m l) s
  symbol : ∀ k r t x, ∃ o, Gives H (P.symbol k r t x) o ∧ ∀ c, o = some c →
    c ≠ 0 ∧ ∀ v, P.read (P.last (r, t, x, v)) = some (r, t, x, v)
  point : ∀ sk t x o, Gives H (P.symbol (P.key sk) (S.ref sk) t x) o →
    Gives H (P.point sk t x) (o.map fun c => P.last (S.ref sk, t, x, c))
  fn : ∀ ck d t x o, Gives H (P.symbol (U.keyOf ck) (S.cref ck) t x) o → Gives H (C.fn ck d t x)
    (o.map fun c => bytes (P.split (H (P.last (S.cref ck, t, x, P.dev d * c)))).1)
  keyOf : ∀ sk pk l ck, Made S H sk pk → Gives H (S.validate pk (some (S.ref sk))) (l, some ck) →
    U.keyOf ck = P.key sk
  /-- A loaded key has the reference asked for, and its public key alone determines it. -/
  pinned : ∀ pk r l ck, Gives H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  pinnedShort : ∀ sh r l ck, Gives H (S.stored sh r) (l, some ck) → S.cref ck = r
  unpinned : ∀ pk r l ck, Gives H (S.validate pk r) (l, some ck) →
    ∃ l', Gives H (S.validate pk none) (l', some ck)
  repinned : ∀ pk r l ck, Gives H (S.validate pk r) (l, some ck) →
    ∃ l', Gives H (S.validate pk (some (S.cref ck))) (l', some ck)
  start : ∀ ck t lens l o, May H (C.start ck t lens) (l, some o) → lens.length = S.nOut ∧
    U.okLens lens ∧ ∀ n ∈ lens, ∃ l', Gives H (P.permit (S.cref ck) t n) (l', true)
  relen : ∀ ck t lens lens', U.okLens lens → U.okLens lens' → (C.start ck t lens).eval H =
    ((C.start ck t lens').eval H).map (Prod.map (U.relen lens) (Option.map (Prod.map id (U.setLens lens))))
  relenFin : ∀ st lens r, (C.finish (U.setLens lens st) r).eval H =
    ((C.finish st r).eval H).map (Prod.map (Prod.map (U.relenFin lens) id) (U.setLens lens))
  /-- The deviations are those from the honest response, which is the only one without any. -/
  ratio : ∀ ck t lens l req st, May H (C.start ck t lens) (l, some (req, st)) → ∀ a, Gives H (U.reply st) a →
    ∀ r l' d st', May H (C.finish st r) ((l', some d), st') →
      d.map P.dev = U.ratio r a ∧ ((∀ e ∈ d, e = C.one) → r = a)
  dev_ne : ∀ ck t lens l req st, May H (C.start ck t lens) (l, some (req, st)) →
    ∀ r l' d st', May H (C.finish st r) ((l', some d), st') → ∀ e ∈ d, P.dev e ≠ 0
  again : ∀ pk t r a l b, May H (U.again pk t r a) (l, some b) → b = a
  /-- Correctness of the real client under an honest key. -/
  correct : ∀ sk pk l ck, Made S H sk pk → Gives H (S.validate pk (some (S.ref sk))) (l, some ck) →
    ∀ t xs l₁ req st, May H (S.blind ck t xs) (l₁, some (req, st)) →
    (∀ o, May H (S.blindEval sk t req) o → o.2.isSome) ∧
    ∀ req' l₂ a, S.reqId req' = S.reqId req → May H (S.blindEval sk t req') (l₂, some a) →
    ∀ ys, List.Forall₂ (fun x y => ∃ l₃, Gives H (S.evaluate sk t x) (l₃, some y)) xs ys →
    ∀ o, May H (S.finalize st a) o → o.1.2 = some ys

/-- Bounds on the hash queries of the further programs. -/
structure MoreCosts (cLoad cEval cVal cExt : ℕ) : Prop where
  symbol : ∀ k r t x, (P.symbol k r t x).QBound cVal
  permit : ∀ r t n, (P.permit r t n).QBound cVal
  verdict : ∀ r t n m b, (P.verdict r t n m b).QBound cVal
  again : ∀ pk t r a, (U.again pk t r a).QBound (cLoad + cEval)
  extract : ∀ L pk ck, (P.extract L pk ck).QBound cExt

variable [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

/-! ### The first hybrid

It answers like real servers and simulated clients, keeps the functionality's books without acting
on them, and files each last query under the point that the simulator would read. -/

structure Flags where
  /-- A filter of the functionality on keys would act, or a forced verdict would differ. -/
  odd : Prop := False
  /-- A session's prefix is not new. -/
  reused : Prop := False
  /-- A deviation was accepted in a verifiable suite. -/
  dev : Prop := False
  /-- A session finished at an input where the function has no value, or in a direct evaluation `permit` did not
  tell whether it has one. -/
  zero : Prop := False
  /-- A ticket was missing. -/
  refused : Prop := False

def Flags.Any (g : Flags) : Prop := g.odd ∨ g.reused ∨ g.dev ∨ g.zero ∨ g.refused

structure Hyb (C : S.ClientSim) where
  f : Fn := {}
  cks : List (Option S.CK) := []
  sessions : ℕ → Option (S.CK × C.St) := fun _ => none
  bought : List Triple := []
  /-- The accepted responses with a deviation under honest references. -/
  mauled : ℕ := 0
  flags : Flags := {}

variable (P) in
/-- Programs of the hybrid: hash queries, the world of keys, and named queries. -/
abbrev HProg := (Rom Q A).Adv (KQ ⊕ Q × Point) (SumR (KQ.Ans P) fun _ => A)

variable (P) in
noncomputable def kq (q : KQ) : HProg P (q.Ans P) := call (RG := SumR (KQ.Ans P) fun _ => A) (.inl q)
variable (P) in
noncomputable def named (q : Q) (n : Point) : HProg P A := call (RG := SumR (KQ.Ans P) fun _ => A) (.inr (q, n))
variable (P) in
noncomputable def plain {α} (c : Comp Q (fun _ => A) α) : HProg P α := alone (hon c)

/-- The output at the symbol `δ c`, if the function has a value. -/
noncomputable def output (k : P.Key) (ref t x : Bytes) (δ : F) (n : Index) : HProg P (Option Bytes) := do
  let some c ← plain P (P.symbol k ref t x) | pure none
  (fun a => some (bytes (P.split a).1)) <$> named P (P.last (ref, t, x, δ * c)) (n, t, x)

variable (P) in
noncomputable def hybHash (q : Q) (s : Hyb C) : HProg P (A × Hyb C) := do
  let some (ref, t, x, v) := P.read q | (·, s) <$> plain P (Comp.ask q)
  let (i, k) ← kq P (.probe ref)
  let some k := k | (·, s) <$> plain P (Comp.ask q)
  let some c ← plain P (P.symbol k ref t x) | (·, s) <$> plain P (Comp.ask q)
  match i, P.label (v / c) with
  | some i, none =>
    let s : Hyb C := if (i, t, x) ∈ s.bought then s else
      match s.f.spend i t 1 with
      | some f => { s with f := f, bought := (i, t, x) :: s.bought }
      | none => { s with flags.refused := True }
    (·, s) <$> named P q (.own i, t, x)
  | _, l => (·, s) <$> named P q (.other ref l, t, x)

/-- A direct evaluation: the leakage that `permit` gives, and the value. -/
noncomputable def hybValue (sk : S.SK) (i : ℕ) (t x : Bytes) (s : Hyb C) :
    HProg P ((Leak × Option Bytes) × Hyb C) := do
  let (l, ok) ← plain P (P.permit (S.ref sk) t x.length)
  let y ← output bytes (P.key sk) (S.ref sk) t x 1 (.own i)
  pure ((l, y), { s with flags.zero := s.flags.zero ∨ ok ≠ y.isSome })

noncomputable def hybCall {free : Q → Prop} (verifiable : Bool) (lim : ℕ∞) :
    ∀ q : Call free, Hyb C → HProg P (q.Ans (fun _ => A) Leak × Hyb C)
  | .hash q _, s => (·, s) <$> plain P (Comp.ask q)
  | .key src, s => (fun r => (r, { s with
      f.keys := s.f.keys ++ [r.2.map Prod.snd], f.named := r.2.toList ++ s.f.named
      flags.odd := s.flags.odd ∨ ∃ k ∈ r.2,
        some k.2 ∈ s.f.keys ∨ some k.2 ∈ s.f.held ∨ s.f.named.lookup k.1 ≠ none })) <$>
      kq P (.srv (.key src))
  | .corrupt i, s => (fun r => (r, if s.f.keys[i]?.join = none then s else
      { s with f.corrupt := i :: s.f.corrupt })) <$> kq P (.srv (.corrupt i))
  | .upkeep i, s => (·, s) <$> kq P (.srv (.upkeep i))
  | .eval i t req, s => (fun r => (r, r.2.elim s fun resp =>
      let f := s.f.grant S.reqId S.nOut i t req
      { s with f := { f with answers := ((i, t, req), resp) :: f.answers } })) <$>
      kq P (.srv (.eval i t req))
  | .value i t x, s => do
    let some (sk, _) := (← kq P .keys)[i]?.join | pure (([], none), s)
    Prod.map (Prod.map ([·]) id) id <$> hybValue bytes sk i t x s
  | .check i t x y, s => do
    let some (sk, _) := (← kq P .keys)[i]?.join | pure (([], false), s)
    let ((_, y'), s) ← hybValue bytes sk i t x s
    let b := decide (y' = some y)
    (fun l => (([l], b), s)) <$> plain P (P.verdict (S.ref sk) t x.length y.length b)
  | .cli (.load ld), s => (fun r => (r.1, { s with
      f.held := s.f.held ++ [r.1.2], f.named := naming ld r.1.2 ++ s.f.named, cks := s.cks ++ [r.2]
      flags.odd := s.flags.odd ∨ ∃ k ∈ r.1.2, ∃ w ∈ s.f.wanted ld, w ≠ k })) <$> kq P (.load ld)
  | .cli (.start k t xs), s =>
    match s.cks[k]?.join with
    | none => pure (([], none), { s with f.sessions := s.f.sessions ++ [none] })
    | some ck => (fun o => (([o.1], o.2.map Prod.fst), { s with
        f.sessions := s.f.sessions ++ [o.2.map fun r => ⟨S.cref ck, t, r.1, xs, true⟩]
        sessions := Function.update s.sessions s.f.sessions.length (o.2.map fun r => (ck, r.2))
        flags.reused := s.flags.reused ∨ ∃ r ∈ o.2, ¬ s.f.fresh S.reqId (S.cref ck) t r.1 })) <$>
        plain P (C.start ck t (xs.map List.length))
  | .cli (.finish j resp), s =>
    match s.f.sessions[j]?.join, s.sessions j with
    | some e, some (ck, st) => if lim ≤ s.f.rejected then pure (([], none), s) else do
      let ((l, d), st) ← plain P (C.finish st resp)
      let f := { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      let s : Hyb C := { s with f := f, sessions := Function.update s.sessions j (some (ck, st)) }
      let ls := d.map (·.map fun d => P.label (P.dev d))
      let forced := e.isOpen ∧ ∃ i ∈ f.owner e.ref, ((i, e.tag, e.req), resp) ∈ f.answers
      let s : Hyb C := { s with
        flags.odd := s.flags.odd ∨ (forced ∧ ls ≠ some (e.inputs.map fun _ => none)) }
      let some d := d | pure (([l], none), { s with f.rejected := f.rejected + 1 })
      let ys ← (e.inputs.zip d).mapM fun xd =>
        output bytes (U.keyOf ck) e.ref e.tag xd.1 (P.dev xd.2) (f.index e.ref (P.label (P.dev xd.2)))
      let g := f.settle S.reqId verifiable e resp ls
      let dev := verifiable ∧ ∃ a ∈ d, a ≠ C.one
      pure (([l], some (ys.map (·.getD []))), { s with
        f := g.elim f Prod.snd
        mauled := s.mauled + if (f.owner e.ref).isSome ∧ ∃ a ∈ d, P.dev a ≠ 1 then 1 else 0
        flags.dev := s.flags.dev ∨ dev
        flags.zero := s.flags.zero ∨ none ∈ ys
        flags.refused := s.flags.refused ∨ (g = none ∧ ¬ dev) })
    | _, _ => pure (([], none), s)

/-- The environment in the hybrid. -/
noncomputable def hyb {free : Q → Prop} (verifiable : Bool) (lim : ℕ∞) {α}
    (Z : Env (Rom Q A) free Leak α) : HProg P (α × Hyb C) :=
  Z.sim (fun
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => hybHash P q s
    | .inr q, s => hybCall U bytes verifiable lim q s) {}

/-- The world of keys answers a program of the hybrid; named queries are passed on. -/
noncomputable def closeStep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point), Keys P × P.L →
    RProg Q Point A (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) q × (Keys P × P.L))
  | .inl q, s => (keyStep U (.inl q) s).subst fun q => Comp.ask (RQ.plain q)
  | .inr (.inl q), s => (keyStep U (.inr q) s).subst fun q => Comp.ask (RQ.plain q)
  | .inr (.inr (q, n)), s => (·, s) <$> Comp.ask (RQ.named q n)

/-- The result, the states and the trace. -/
abbrev Run (P : Shape S C O F) (α : Type) := ((α × Hyb C) × (Keys P × P.L)) × List (RQ Q Point)

noncomputable def closed {free : Q → Prop} (verifiable : Bool) (lim : ℕ∞) {α}
    (Z : Env (Rom Q A) free Leak α) : RProg Q Point A (Run P α) :=
  traced ((hyb U bytes verifiable lim Z).sim (closeStep U) ({}, []))

/-- The hybrid with one random oracle. -/
noncomputable def hybA {free : Q → Prop} (verifiable : Bool) (lim : ℕ∞) {α}
    (Z : Env (Rom Q A) free Leak α) : PMF (Run P α) :=
  (Rom Q A).run (hon ((closed U bytes verifiable lim Z).subst RQ.semA))

/-- The hybrid with outputs read at the points. -/
noncomputable def hybB {free : Q → Prop} (verifiable : Bool) (lim : ℕ∞) {α}
    (Z : Env (Rom Q A) free Leak α) : PMF (Run P α) :=
  (World.rom Q (fun _ => A) bytes).M.run
    (hon ((closed U bytes verifiable lim Z).subst (RQ.semB P.split)))

/-- A flag is up, the keys are not bound to their references, or the trace has a clash. -/
def Run.Bad {α} (o : Run P α) : Prop := o.1.1.2.flags.Any ∨ o.1.2.1.Bad ∨ Clash o.2

variable (S C) in
/-- Real and simulated clients, for all environments and limits. -/
def SimFull (ε : (qH qL qS qF : ℕ) → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (Z : Scheme.Env (Rom Q A) Leak α) lim qH qL qS qF, Scheme.EnvBound Z qH qL qS qF →
    Close (ε qH qL qS qF) (S.withClients lim Z) ((S.simulated C false).withClients lim Z)

variable (S C) in
def DevFull (lim : ℕ∞) (ε : (qH qL qS qF : ℕ) → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (Z : Scheme.Env (Rom Q A) Leak α) qH qL qS qF, Scheme.EnvBound Z qH qL qS qF →
    S.devAdv C false lim Z ≤ ε qH qL qS qF

/-- Everything that holds of the scheme without a probability. -/
structure Setting (free : Q → Prop) (cKey cLoad cBlind cEval cFin cVal cExt : ℕ) : Prop where
  static : Static U bytes free
  apart : Apart U
  laws : ∀ H, Laws U bytes H
  costs : S.Costs C cKey cLoad cBlind cEval cFin cVal
  more : MoreCosts U cLoad cEval cVal cExt

end Sylvanite.Final.Uc
