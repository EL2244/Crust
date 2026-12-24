import Gyre.Party.Bridge.Proof.Defs
import Gyre.Party.Bridge.Proof.DeliverLaws
/-! # The relation between the game with drawn secrets and the translator, move by move -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset MeasureTheory
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In)

variable {p : Setup} (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
abbrev TState (p : Setup) (κ : Fixed) := Gyre.Keyed.Typed.State p (prims κ)
abbrev TBook (p : Setup) (κ : Fixed) := Book p.N (prims κ)
/-- The seeds of the service from the seeds of the game with drawn secrets: identity keys from the first 32 bytes of each
identity seed, link keys from the link seeds, and the link of each party to each from its coins. -/
def seedsOf (ids kem : Fin p.N → Seed) (coins : Fin p.N → Fin p.N → Seed32) (u : Fin p.N → Fin p.N → Key) : Seeds p.N (prims κ) :=
  ⟨fun i => κ.keygen ((List.ofFn (ids i)).take 32), fun i => (κ.kemKey (List.ofFn (kem i)), List.ofFn (kem i)),
    fun i l => (prims κ).wrap (κ.kemKey (List.ofFn (kem l))) (bitsOf (coins i l)), u⟩
/-- A move of the translator against the parties with typed inputs on fixed tables, from a desk, a state and a book. -/
def rightMove (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (mv : Party.Move) (d : Desk p) (s : TState p κ) (b : TBook p κ) :
    PMF (((mv.Reply × Desk p) × TState p κ) × TBook p κ) :=
  lawWith (fixedN gt (realSvc z))
    ((((answerM κ wd H E Ends z.public mv).run d).via (onTable κ gp)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) s) b
/-- The public part of a running member, as the translator keeps it. -/
structure RunMirror (r : Run) (u : Pub p) : Prop where
  (D : u.D = r.members) (view : u.view = r.view) (locked : u.locked = r.locked) (shown : u.shown = r.shown) (vote : u.vote = r.vote)
/-- A member, its shade and its typed process, in the vault `v` of the game with drawn secrets. -/
structure ProcMirror (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (c : Committee) (v : Drawn.Vault p) (x : Drawn.Proc p) (y : Shade p)
    (t : Gyre.Keyed.Typed.Proc p (prims κ)) : Prop where
  base : Base gt gp c x.member t
  phased : ∀ R, Phased gt H E (Drawn.oracles κ (glued κ wd gt gp) c v x.party x.wallet R) x.member x.wallet t
  shaded : Shaded gt gp False y.n x.member x.wallet y t
  task : ∃ held, x.member.task = x.job.task c wd held ∧ ∀ name B w, x.job = .sign name B w → ∃ s ∈ held, s.name = name
  party : y.me = x.party ∧ num y.party = x.party ∧ t.party = y.party ∧ x.member.me = x.party
  job : y.job = x.job ∧ y.task = x.member.task ∧ t.job = typedJob x.member.task
  name : y.name = x.member.task.name (seen κ gt gp) ∧ t.task = digestOf y.name
  past : (∀ b, x.member.phase ≠ .hello b) → ∃ b ∈ t.batch, b.sid = digestOf x.member.batch.sid
  fresh : x.member.stored = none ∧ ∀ b, x.member.phase = .hello b → x.member.log = []
/-- The record as the translator gives it to the parties with typed inputs. -/
def recOf (O : Oracles) (c : Committee) : Gyre.Keyed.Typed.Record p (prims κ) :=
  ⟨fun j => ((show (prims κ).sig.PK from c.keys.getD j.val []), (show (prims κ).kem.EK from c.linkKey (num j))), c.purpose O,
    fun j => some (show (prims κ).sig.Sig from (c.links.getD j.val []).drop kemBytes), digestOf (c.name O)⟩
/-- A stored share and its typed form. -/
def ShareMirror (O : Oracles) (c : Option Committee) (k : ℕ × Share) (k' : Gyre.Keyed.Typed.Share p) : Prop :=
  num k'.party = k.1 ∧ k'.party ∉ p.C ∧ k.2.sharing.name = digestBytes k'.name ∧ k'.rho = k.2.sharing.rho ∧ k'.t = k.2.sharing.t ∧ k'.s1 = k.2.s1 ∧
    k.2.party = k.1 ∧ k.2.wide = wd ∧ ∃ c' ∈ c, k.2.committee = c'.name O
/-- The typed share that a name finds. -/
def _root_.Gyre.Keyed.Typed.State.stored' (s : TState p κ) (k : ℕ × Share) : Option (Gyre.Keyed.Typed.Share p) :=
  (Drawn.party p k.1).bind fun j => s.stored j (digestOf k.2.sharing.name)
/-- A job in its typed form. -/
def jobOf : Job → Gyre.Keyed.Typed.Job | .keygen => .keygen | .sign name B w => .sign (digestOf name) (w - 1) B
/-- The identity keys of the service come from the identity seeds. -/
def Rooted (ids : Fin p.N → Seed) (z : Seeds p.N (prims κ)) : Prop := ∀ j, z.id j = κ.keygen ((List.ofFn (ids j)).take 32)
/-- The game with drawn secrets and the translator beside the parties with typed inputs. -/
structure Mirror (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ)) (x : Drawn.State p)
    (d : Desk p) (s : TState p κ) (b : TBook p κ) : Prop where
  linked : d.linked = x.linked ∧ ∀ j, j ∈ s.linked ↔ num j ∈ x.linked
  record : d.record = x.record ∧ (x.record = none ↔ s.record = none)
  procs : d.procs = x.procs.length ∧ d.shades.length = x.procs.length ∧ s.procs.length = x.procs.length
  each : ∀ (n : ℕ), ∀ c ∈ x.record, ∀ lp ∈ x.procs[n]?, ∃ sh ∈ d.shades[n]?, ∃ tp ∈ s.procs[n]?, sh.n = n ∧ ProcMirror κ H E gt gp c x.vault lp sh tp
  disk : d.disk = x.disk.map fun k => (k.1, k.2.sharing.name, k.2.sharing.rho, k.2.sharing.t)
  approved : ∀ j r m, (j, r, m) ∈ s.approved → (num j, r, m) ∈ x.approved
  forged : s.forged = false
  empty : x.record = none → x.procs = []
  shares : ∀ k ∈ x.disk, ∃ k' ∈ s.disk, k'.name = digestOf k.2.sharing.name ∧ k'.rho = k.2.sharing.rho ∧ k'.t = k.2.sharing.t
  keys : d.twin = false → ∀ k ∈ s.disk, ∀ k' ∈ s.disk, k.name = k'.name → k.rho = k'.rho ∧ k.t = k'.t
  first : ∃ l : List (Job × Bytes × Bytes × ℕ), l.Nodup ∧ (∀ e ∈ l, e ∈ x.opens) ∧ List.Forall₂ (fun e e' =>
    (e.1 = .keygen ↔ e'.1 = .keygen) ∧ e.2.1 = digestOf e'.2.1 ∧ e.2.2.1 = digestOf e'.2.2.1 ∧ e.2.2.2 = e'.2.2.2 ∧ e.1 = jobOf e'.1) s.first l
  seeds : ∀ j, z.kem j = (κ.kemKey (List.ofFn (x.vault.kem j)), List.ofFn (x.vault.kem j)) ∧
    ∀ l ∉ p.C, z.link j l = (prims κ).wrap (z.kem l).1 (bitsOf (x.vault.coins j l))
  typed : ∀ c ∈ x.record, s.record = some (recOf κ (seen κ gt gp) c) ∧ c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧
    ∀ j ∉ p.C, c.keys.getD j.val [] = (z.id j).1
  book : (x.record = none → b.enrolled = fun _ => none) ∧ ∀ c ∈ x.record, ∀ l ∈ p.C, (∀ j ∉ p.C, (z.kem j).1 ≠ c.linkKey (num l)) →
    b.enrolled l = some (c.keys.getD l.val [], c.linkKey (num l)) ∧
    b.links l = some fun i => (prims κ).wrap (c.linkKey (num l)) (bitsOf (x.vault.coins i l))
  ground : x.procs ≠ [] → ∀ c ∈ x.record, Ground gt gp z x.vault c (recOf κ (seen κ gt gp) c) b
  held : ∀ k ∈ x.disk, ∃ k' ∈ s.stored' κ k, ShareMirror (seen κ gt gp) x.record k k'
  opened : ∀ l u, disclosed d l u = (Drawn.opened x l u).map List.ofFn
  signs : ∀ y ∈ x.procs, ∀ name B w, y.job = .sign name B w → ∃ h ∈ x.stored y.party name, y.member.task.sharing = some h.sharing
  kept : (∀ a ∈ s.disk, (4 :: (List.ofFn a.rho ++ pack (List.ofFn a.t)), keyName (seen κ gt gp) a.rho a.t) ∈ d.kept ∧
    ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName (seen κ gt gp) a.rho a.t, digestBytes a.name) ∈ d.kept) ∧
    (d.twin = false → ∀ e ∈ d.kept, ∀ e' ∈ d.kept, e.2 = e'.2 → e.1 = e'.1)
  taken : ∀ a ∈ s.disk, Ends a.rho → ∃ k ∈ x.disk, k.1 = num a.party
/-- One move of the adversary on bytes keeps the relation, or two texts with one digest appear, or a false link key passes, or two
processes of a party deal under one name. The coins of the move's
signatures are one fresh function of the digest on the left, and draws of the service on the right. -/
def MoveMirrors (mv : Party.Move) : Prop := ∀ (gt : (x : In p (prims κ)) → x.Out) gp ids (z : Seeds p.N (prims κ)) (x : Drawn.State p) d s b,
  Rooted κ ids z → Mirror κ H E Ends gt gp z x d s b →
  Coupled (fun l r => ((r.1.1.2.twin ∨ r.1.2.forged) ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror κ H E Ends gt gp z l.2 r.1.1.2 r.1.2 r.2)) 1 0
    (Env.closed.law (Drawn.answer κ (glued κ wd gt gp) H E Ends wd ids mv x)) (rightMove κ H E Ends gt gp z mv d s b)
/-- At the start the relation holds, on the seeds that the game with drawn secrets gives the service. -/
def Starts : Prop := ∀ (p : Setup) κ H E Ends (gt : (x : In p (prims κ)) → x.Out) gp ids kem coins u,
  Mirror (p := p) κ H E Ends gt gp (seedsOf κ ids kem coins u) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩ .empty ⟨∅, none, [], [], [], [], false⟩ .empty
/-- The seeds of the service are those that the game with drawn secrets gives it. -/
def Seeded : Prop := ∀ (p : Setup) κ (F : Seeds p.N (prims κ) → ℝ≥0∞),
  mean (Env.closed.law (Gyre.Keyed.seeds (prims κ))) F =
    mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin p.N → Seed)) fun kem => mean (unif (Fin p.N → Fin p.N → Seed32)) fun coins =>
      mean (unif (Fin p.N → Fin p.N → Key)) fun u => F (seedsOf κ ids kem coins u)
/-- At the end, a win of the game with drawn secrets is a win against the parties with typed inputs, or a twin. -/
def Wins : Prop := ∀ (p : Setup) κ H E Ends (gt : (x : In p (prims κ)) → x.Out) gp z (x : Drawn.State p) d s b (NG N : ℕ) (y : Bytes × Bytes × Sig),
  Mirror (p := p) κ H E Ends gt gp z x d s b → x.Clash ∨ (∃ h ∈ x.disk.find? (·.2.sharing.name = y.1), let k := h.2.sharing
    Gyre.Keyed.Typed.Accepts H E k.rho k.t y.2.1 y.2.2 ∧ #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), y.2.1) ∈ x.approved} < p.T ∧
      x.born.length ≤ NG ∧ (x.opens.map (·.2.2.2)).sum ≤ N) →
  Gyre.Keyed.Typed.Won H E NG N (digestOf y.1, y.2.1, y.2.2) s ∨ Twin κ s ∨ d.twin
/-- The translator's run against the parties with typed inputs, with its desk in view. -/
def tRun (gp : Table) (z : Seeds p.N (prims κ)) (𝒜 : Party.Adversary) :
    Gyre.Keyed.Typed.Code p (prims κ) (((Bytes × Bytes × Sig) × Desk p) × TState p κ) :=
  ((inner κ wd H E Ends 𝒜 z.public).via (onTable κ gp)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public)
    ⟨∅, none, [], [], [], [], false⟩
/-- On fixed typed and private tables, the game with drawn secrets wins no more often than the translator, or a twin appears. -/
def CouplesD : Prop := ∀ (p : Setup) κ H E Ends (𝒜 : Party.Adversary) (NG N Q a F G : ℕ) (gt : (x : In p (prims κ)) → x.Out) (gp : Table),
  p.Ok → CodedFor wd p → Sizes κ → Bounded 𝒜 Q a F G →
  mean (Env.closed.law (Drawn.run (p := p) κ H E Ends (glued κ wd gt gp) NG N 𝒜)) (fun r => Common.ind r) ≤
    mean (Env.closed.law (Gyre.Keyed.seeds (prims κ))) fun z => mean (lawWith (fixedN gt (realSvc z)) (tRun κ H E Ends gp z 𝒜) .empty)
      fun r => Common.ind (Gyre.Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin)
end Gyre.Party.Bridge
