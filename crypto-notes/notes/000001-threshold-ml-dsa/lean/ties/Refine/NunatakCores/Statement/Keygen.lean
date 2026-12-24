import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Statement.Roots
import Refine.NunatakCores.Statement.KeyHost
/-! # Key generation: a holder

A holder is a machine over the engine's target. It halts where the
engine halts, or where it would read a vector that is not there. The claims on its calls hold wherever it does not halt, and Safe says
that no message makes it halt for lack of a vector. -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort)
open seed_engine.program (Plan)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA ntt)
open Refine.Mldsa (vq AllRed used)

/-! ## A holder -/
/-- The salt and the plan until the request comes, the engine's state, and the points of s₁ and s₂ as transforms. -/
structure Holder where
  waiting : Option (seed_engine.name.Salt × Plan)
  run : Option Party
  s₁ : Vector Rq 5
  s₂ : Vector Rq 6
/-- The code g holds x on the plan P. -/
structure Stands (g : keygen.Keygen) (P : Plan) (x : Holder) : Prop where
  plan : Planned g.profile g.terms P g.layout ∧ g.me.val < g.terms.n.val
  waiting : g.waiting = x.waiting ∧ ∀ w ∈ x.waiting, w.2 = P ∧ x.run = none
  run : Option.Rel Runs g.run x.run ∧ ∀ y ∈ x.run, y.plan = P
  s₁ : g.s1.val.length = 5 ∧ AllRed g.s1.val 5 ∧ vq g.s1.val 5 = x.s₁
  s₂ : g.s2.val.length = 6 ∧ AllRed g.s2.val 6 ∧ vq g.s2.val 6 = x.s₂
/-- The parts of the state that no step changes. -/
def Keeps (g g' : keygen.Keygen) : Prop :=
  g'.profile = g.profile ∧ g'.terms = g.terms ∧ g'.me = g.me ∧ g'.setup = g.setup ∧ g'.layout = g.layout ∧ g'.fresh = g.fresh
/-- An answer or a refusal, and the next state. -/
abbrev Turn (α : Type) := Except Abort α × Holder

section
variable (aes : Cipher) (k : Keys) (N : Names) (x : Holder)
/-- The one formed request with these bytes. -/
def request (b : Bytes) : Option seed_engine.name.Request :=
  if h : ∃ r, Formed r ∧ requestBytes r = b then some h.choose else none
/-- The request, whose body and held are empty. -/
def join (s : seed_engine.name.Salt) (P : Plan) (b : Bytes) : Turn Bytes :=
  match request b with
  | none => (.error .Malformed, x)
  | some r => if r.body.val ≠ [] then (.error .Order, x) else match start k s r [] P with
    | .error e => (.error e, x)
    | .ok a => (.ok a.2, { x with run := some a.1 })
/-- After the cubes: s₁, s₂ and the elements ⟨8 s₁, -16 s₂⟩. -/
def parts (y : Party) : Halts (Turn Party) := do
  let read (v : Vec) := v.qs.map ZMod.val
  need ((y.mem.points N.a.val).There ∧ (y.mem.points N.squares.val).There ∧ (y.mem.publics N.cubes.val).There ∧
    y.MayGive N.scaled.val .F 256)
  pure (match trits (read (y.mem.points N.a.val)) (read (y.mem.points N.squares.val)) (read (y.mem.publics N.cubes.val)) 5632 with
    | .error e => (.error e, x)
    | .ok l =>
      let s₁ := (polys 5 (coefficients l)).map ntt
      let s₂ := (polys 6 ((coefficients l).drop 1280)).map ntt
      (.ok (y.give N.scaled.val (.f ((List.range 256).map (scaledF s₁ s₂)))), { x with s₁, s₂ }))
/-- After ρ: the points of A s₁ + s₂. The public test fails if ExpandA runs out of bytes. -/
def side (y : Party) : Halts (Turn Party) := do
  need ((y.mem.publics N.rho.val).There ∧ y.MayGive N.side.val .Residue 1536)
  pure (match expandA ml65 real used (seed (y.mem.publics N.rho.val)) with
    | none => (.error .Test, x)
    | some A => (.ok (y.give N.side.val (.q (image A x.s₁ x.s₂))), x))
/-- A reply, the values that the next round needs, and the next message. -/
def round (y : Party) (b : Bytes) : Halts (Turn Bytes) := do
  let a ← y.take aes k b
  match a.1 with
  | .error e => pure (.error e, x)
  | .ok _ => do
    let c ← if a.2.done = 2 then parts N x a.2 else if a.2.done = 3 then side N x a.2 else pure (.ok a.2, x)
    match c.1 with
    | .error e => pure (.error e, c.2)
    | .ok y => do
      let d ← y.send aes k
      pure (d.1, { c.2 with run := some d.2 })
/-- Each refusal ends the run for good. -/
def ends (a : Turn Bytes) : Turn Bytes := match a.1 with
  | .ok _ => a
  | .error _ => (a.1, { a.2 with run := none })
/-- One step. It refuses other keys than those of the start. -/
def step (setup : Bytes) (b : Bytes) : Halts (Turn Bytes) :=
  let x' := { x with waiting := none, run := none }
  ends <$> if Seal.delta k ≠ setup then pure (.error .Order, x') else match x.waiting, x.run with
    | some w, _ => pure (join k x' w.1 w.2 b)
    | none, some y => round aes k N x' y b
    | none, none => pure (.error .Order, x')
/-- All that a share takes is there, and holder j knows its own tag keys alone. -/
def Ready (j : ℕ) (m : Mem) : Prop := Opened N m.publics ∧ (∀ w ∈ N.sigmas, (m.points w.val).There) ∧
  ∀ v ∈ N.tags.zipIdx, ∀ w ∈ v.1.1 :: v.1.2, (m.points w.val).There ∧ ((m.values w.val).There ↔ v.2 = j)
/-- The reply to Verdict: the last digest and the memory at a pass. -/
def finish (j : ℕ) (b : Bytes) : Halts (Except Abort (Bytes × Mem)) :=
  match x.run with
  | none => pure (.error .Order)
  | some y => match (y.finish b).1 with
    | .error e => pure (.error e)
    | .ok last => do
      need (Ready N j (y.finish b).2.mem)
      pure (if expandA ml65 real used (seed ((y.finish b).2.mem.publics N.rho.val)) = none then .error .Test
        else .ok (last, (y.finish b).2.mem))
end
/-- The share at a pass. Its origin is a run, and it keeps the digest of itself and of the digest of keys that new has kept. -/
structure Gives (g : keygen.Keygen) (x : Holder) (a : Bytes × Mem) (sh : key.Share) : Prop where
  fit : FitShare sh ∧ sh.me = g.me ∧ sh.origin = .Run ∧ bytes sh.setup.val = boundOf sh (bytes g.setup.val)
  group : IsGroup g.profile g.terms a.1 (a.2.publics g.layout.rho.val) (a.2.publics g.layout.t.2.val) sh.group
  key : vq sh.s1.val 5 = x.s₁ ∧ vq sh.s2.val 6 = x.s₂
  own : ∀ v ∈ (names g.layout).tags[g.me.val]?,
    elsF sh.tag.val = (a.2.values v.1.val).fs ∧ elsK sh.bit_tag.val = v.2.flatMap fun w => (a.2.values w.val).ks
  tags : elsF sh.tags.val = ((names g.layout).tags.flatMap fun v => (a.2.points v.1.val).fs) ∧
    elsK sh.bit_tags.val = ((names g.layout).tags.flatMap fun v => v.2.flatMap fun w => (a.2.points w.val).ks) ∧
    elsF sh.sigmas.val = (names g.layout).sigmas.flatMap fun w => (a.2.points w.val).fs
  lasting : bytes sh.own.val = ownKey (bytes g.fresh.val) (bytes sh.group.kid.val) g.me.val (vectors sh)

/-! ## Claims -/
/-- **The program.** It passes exactly on a row and terms that serve it, and its plan keeps the rules of the engine. It lies on fields
but for its guards, a plain plan has none, those of a sealed plan are all holders, and each plan takes the keys of its form. -/
def Programs [nunatak_cores.Ext] : Prop := Words64 → ∀ p t,
  (keygen.program p t ⦃ r => match r with
    | .Ok a => Planned p t a.1 a.2
    | .Err e => e = .Order ∧ ¬ (Row p ∧ Serves t p) ⦄) ∧
  ∀ P L, Planned p t P L → RunOk P ∧ FlowOk P ∧ (if p.sealed then GuardedFields P else OnFields P) ∧
    guards P = (if p.sealed then 2 ^ p.n.val - 1 else 0) ∧ ∀ k : Keys, p.sealed = k.«seal».isSome → GuardedAs P k

/-- **The start.** It refuses keys of another dealer or other holders than the caller names by their public keys, sealed keys and a sealed profile. The first 64 fresh bytes give the salt, which names the
set-up of the keys just if they are not all zero, and the others are kept for k_j. -/
def Starts [nunatak_cores.Ext] : Prop := Words64 → ∀ p k o h (fresh : Array U8 96#usize), Either k → FewKeys h → keygen.Keygen.new p (k, o, h) fresh ⦃ r => match r with
  | .Ok a => OnRecord k o h ∧ k.«seal» = none ∧ p.sealed = false ∧ ∃ P s, Stands a.1 P ⟨some (s, P), none, polys 5 [], polys 6 []⟩ ∧ a.1.profile = p ∧ a.1.terms = k.terms ∧ a.1.me = k.me ∧
      bytes a.1.setup.val = sealOf k ∧ bytes a.1.fresh.val = (bytes fresh.val).drop 64 ∧ bytes s.kid.val = standIn p k.terms ∧
      (s.setup = k.«name» ↔ ∃ x ∈ fresh.val.take 64, x.val ≠ 0) ∧ s.print = none ∧ a.2.val = s.bytes.val ∧ bytes s.bytes.val =
        digest "seed-engine/salt" ((bytes fresh.val).take 64 ++ standIn p k.terms ++ bytes k.«name».val ++ le 1 k.me.val)
  | .Err e => e = .Order ∧ ¬ (OnRecord k o h ∧ k.«seal» = none ∧ p.sealed = false ∧ Row p ∧ Serves k.terms p) ⦄

/-- **Steps and the pass** read all bytes as the machine does. -/
def Steps : Prop := Words64 → ∀ (X : nunatak_cores.Ext) aes, Aes X.toExt aes → Aligns X.toExt → ∀ g P x, Stands g P x →
  keygen.Keygen.waits_for_verdict g ⦃ r => (r = true ↔ ∃ y ∈ x.run, y.stage = .Verdict) ⦄ ∧ ∀ b : Slice U8,
  (∀ k e x', Either k → step aes k (names g.layout) x (bytes g.setup.val) (bytes b.val) = .ok (e, x') →
    keygen.Keygen.step g k b ⦃ r g' => Matches Same r e ∧ Keeps g g' ∧ Stands g' P x' ⦄) ∧
  ∀ e, finish (names g.layout) x g.me.val (bytes b.val) = .ok e →
    keygen.Keygen.finish g b ⦃ r => Matches (fun sh a => Gives g x a sh) r e ⦄

/-- The states that holder j reaches from its start, on any messages and keys. Keys with the digest of the start and another number than
j, which would be a collision of H', are left out. -/
inductive Arrives (aes : Cipher) (N : Names) (setup : Bytes) (j : ℕ) (x₀ : Holder) : Holder → Prop
  | start : Arrives aes N setup j x₀ x₀
  | step x k (b : Slice U8) a : Arrives aes N setup j x₀ x → Either k → (Seal.delta k = setup → k.me.val = j) →
      step aes k N x setup (bytes b.val) = .ok a → Arrives aes N setup j x₀ a.2
/-- **No panic.** A holder that has started finds all that it reads. So its calls return on all bytes, if the streams of the engine
hold enough good strings. -/
def Safe : Prop := Words64 → ∀ (_ : nunatak_cores.Ext) aes g P x₀ x, Stands g P x₀ → x₀.run = none →
  Arrives aes (names g.layout) (bytes g.setup.val) g.me.val x₀ x → ∀ b : Slice U8,
    (∀ k, Either k → step aes k (names g.layout) x (bytes g.setup.val) (bytes b.val) ≠ .error .missing) ∧
    finish (names g.layout) x g.me.val (bytes b.val) ≠ .error .missing

end Refine.NunatakCores.Keygen
