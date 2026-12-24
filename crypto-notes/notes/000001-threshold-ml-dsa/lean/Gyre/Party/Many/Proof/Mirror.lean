import Gyre.Party.Many.Proof.LinksDefs
import Gyre.Party.Many.Proof.DeliverLaws
import Gyre.Party.Many.Proof.Gifted
/-! # The relation between the game with drawn secrets and the translator, move by move -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Held Mark)
open Gyre.Party.Bridge (Width wd su Seed32 bitsOf bytesOf digestOf digestBytes mat Sizes)
open Gyre.Party.Drawn (Wallet)

variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (v : Locks p K)
/-- A process of the game with drawn secrets. -/
abbrev LProc (p : Setup) := Proc p (Member × Wallet p)
/-- A member, its shade and its typed process. -/
structure ProcMirror (pub : Public p.N (primitives p κ K)) (σ : Records.Typed.Drawn p (primitives p κ K)) (q : LProc p) (y : Shade p)
    (t : TProc p κ K) : Prop where
  base : Base gt gp pub q.record q.slot q.member.1 t
  phased : ∀ R, Phased gt H E (ora κ gt gp v q.record q.slot q.member.2 R) q.member.1 q.member.2 t
  shaded : Shaded gt gp False y.n q.member.1 q.member.2 y t
  slot : Slotted σ q.slot t
  task : ∃ held, q.member.1.task = q.job.task q.record wd held ∧ q.job.name = held.map (·.name)
  party : t.party = q.party ∧ y.job = q.job
  fresh : q.member.1.stored = none ∧ ∀ b, q.member.1.phase = .hello b → q.member.1.log = []
/-- What the translator keeps of a stored share. -/
def Entry.shade (k : Entry p Share) : Entry p Sharing := ⟨k.party, k.slot, k.held.sharing, k.record, [], True⟩
/-- A stored share and its typed form. -/
structure ShareMirror (pub : Public p.N (primitives p κ K)) (σ : Records.Typed.Drawn p (primitives p κ K)) (k : Entry p Share)
    (k' : Held p (primitives p κ K) × Vec 5 Fq) : Prop where
  party : k'.1.party = k.party ∧ k.party ∉ p.C ∧ k.party ∈ k'.1.record.com.members ∧ k.held.party = num k'.1.record.com k.party
  key : k.held.sharing = ⟨k'.1.rho, k'.1.t, digestBytes k'.1.name⟩ ∧ k.held.s1 = k'.2 ∧ k.held.wide = wd
  record : Seated gt gp pub k.record k'.1.record
  names : k.record.purpose (seen κ gt gp) = digestBytes k'.1.purpose ∧ k.record.name (seen κ gt gp) = digestBytes k'.1.committee ∧
    k.held.committee = k.record.name (seen κ gt gp)
  slot : ∃ e ∈ σ[k.slot]?, e.1 = k.party ∧ e.2.1 = k'.1.purpose
  root : k.root = digestBytes k'.1.root ∧ (k.fit ↔ k'.1.fit)
/-- A job in its typed form. -/
def jobOf : Job → Records.Typed.Job
  | .keygen n => .keygen (byte n.1, byte n.2) | .sign name B w => .sign (digestOf name) (w - 1) B
  | .reshare name _ n => .reshare (digestOf name) (byte n.1, byte n.2)
/-- The text `u` of kind `k` is kept with its digest. -/
def Kept (l : List (Bytes × Bytes)) (k : ℕ) (u : Bytes) : Prop := (byte k :: u, (seen κ gt gp).digest k u) ∈ l
/-- The texts behind the purpose and the name of a record are kept. -/
def Filed (l : List (Bytes × Bytes)) (c : Committee) : Prop :=
  Kept gt gp l 1 (purposeText c) ∧ Kept gt gp l 2 (c.purpose (seen κ gt gp) ++ c.all.flatMap c.linkKey)
/-- The texts behind the name of a typed share and the name of its key are kept. -/
def Titled (l : List (Bytes × Bytes)) (a : Held p (primitives p κ K)) : Prop := Kept gt gp l 4 (List.ofFn a.rho ++ pack (List.ofFn a.t)) ∧
  ∃ text : Bytes, text.length = 128 ∧ (5 :: text ++ keyName (seen κ gt gp) a.rho a.t, digestBytes a.name) ∈ l
/-- Kept texts with one digest are equal. -/
def Distinct (l : List (Bytes × Bytes)) : Prop := ∀ e ∈ l, ∀ e' ∈ l, e.2 = e'.2 → e.1 = e'.1
/-- The records that a process names. -/
def Proc.named (q : LProc p) : List Committee := q.record :: q.member.1.task.target.toList
/-- The record names none of the keys `ek` of the slots from `n` on. -/
def Known (K : ℕ) (ek : Fin K → Bytes) (n : ℕ) (c : Committee) : Prop := ∀ a : Fin K, n ≤ a.val → ∀ i ∈ c.all, c.linkKey i ≠ ek a
/-- The records that a move names in a task, if they have the sizes that a join asks for. -/
def Move.named : Move p → List Committee
  | .join _ c job => (c :: (job.task c false none).target.toList).filter (Formed p ·)
  | _ => []
variable (κ) in
/-- The move names the link key of slot `a` before that key is shown. -/
def Early (kem : Fin K → Seed) (a : Fin K) (mv : Move p) (x : Drawn.State p) : Prop :=
  x.seeds.length ≤ a.val ∧ ∃ c ∈ mv.named, ∃ i ∈ c.all, c.linkKey i = κ.kemKey (List.ofFn (kem a))
/-- The game with drawn secrets and the translator beside the parties with typed inputs. -/
structure Mirror (z : Seeds p.N (primitives p κ K)) (x : Drawn.State p) (d : Desk p) (s : TS p κ K) (b : Book p.N (primitives p κ K)) : Prop where
  seeds : d.seeds = s.seeds.map (fun e => (e.1, digestBytes e.2.1, (show Bytes from e.2.2.2))) ∧ x.seeds = d.seeds.map fun e => (e.1, e.2.1)
  slots : Slots z s.seeds
  shown : ∀ a : Fin K, a.val < s.seeds.length → a ∈ b.shown
  procs : d.shades.length = x.procs.length ∧ s.procs.length = x.procs.length
  each : ∀ (n : ℕ), ∀ q ∈ x.procs[n]?, ∃ y ∈ d.shades[n]?, ∃ t ∈ s.procs[n]?, y.n = n ∧ ProcMirror H E gt gp v z.public s.seeds q y t
  disk : d.disk = x.disk.map Entry.shade ∧ d.gone = x.gone
  shares : List.Forall₂ (ShareMirror gt gp z.public s.seeds) x.disk (s.disk.filter fun k => Ends k.1.rho)
  once : ∀ i : ℕ, ∀ h ∈ x.disk[i]?, i ∉ x.gone → ∀ k < i, ∀ h' ∈ x.disk[k]?, h'.party = h.party → h'.held.sharing.name ≠ h.held.sharing.name
  sound : ∀ k ∈ s.disk, k.1.record.com.Ok ∧ (k.1.fit → k.1.record.com.Fit)
  approved : ∀ j r k m, (j, r, k, m) ∈ s.approved → j ∉ p.C ∧ Ends k.1 ∧ (j, digestBytes r, k, m) ∈ x.approved
  signs : ∀ q ∈ x.procs, ∀ a ∈ q.member.1.task.sharing, ∃ h ∈ x.disk, h.held.sharing = a
  first : ∃ l : List (Job × Bytes × Bytes × ℕ), l.Nodup ∧ (∀ e ∈ l, e ∈ x.opened Drawn.log) ∧ List.Forall₂ (fun (e : Mark) e' =>
    e.job = jobOf e'.1 ∧ e.sid = digestOf e'.2.1 ∧ e.V = digestOf e'.2.2.1 ∧ e.count = e'.2.2.2)
    (s.first.filter fun e => !(e.job matches .reshare ..)) l
  counts : ∀ e ∈ s.first, ((e.job matches .reshare ..) → e.count = 0) ∧ (e.breaks → x.Broken Drawn.log (digestBytes e.root))
  breaks : ∀ n : ℕ, ∀ t ∈ s.procs[n]?, Breaks t.duty → (n, digestBytes t.duty.root) ∈ x.leaving
  opened : ∀ l u, disclosed d l u = (Drawn.opened κ v.ids x l u).map List.ofFn
  kept : (∀ a ∈ s.disk, Titled gt gp d.kept a.1) ∧ (d.twin = false → Distinct d.kept)
  filed : (∀ k ∈ x.disk, Filed gt gp d.kept k.record) ∧ ∀ q ∈ x.procs, Filed gt gp d.kept q.record ∧
    ∀ c ∈ q.named, ∀ i ∈ c.all, Kept gt gp d.kept 9 (c.linkKey i)
  known : ∀ q ∈ x.procs, ∀ c ∈ q.named, Known K (fun a => (z.kem a).1) s.seeds.length c
variable (κ K) (dec : Decoder)
/-- A move of the adversary on bytes that names no link key early keeps the relation, or two texts with one digest appear, or two processes deal
under one name and number. The coins of the move's signatures are one fresh function of the digest on the left, and draws of the service on the right. -/
def MoveMirrors (mv : Move p) : Prop := ∀ (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) (x : Drawn.State p) d s b,
  Rooted gt gp v z → Mirror H E Ends gt gp v z.toSeeds x d s b → (¬ ∃ a, Early κ v.kem a mv x) → d.twin = false → ¬ Twin κ s →
  Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2 r.2)) 1 0
    (Env.closed.law (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault mv x)) (rightMove κ H E Ends gt gp z mv d s b)
/-- The same beside the parties with a mark, where the move may also set the mark. -/
def MoveMarks (mv : Move p) : Prop := ∀ (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) (x : Drawn.State p) d s m b,
  Rooted gt gp v z → Mirror H E Ends gt gp v z.toSeeds x d s b → (¬ ∃ a, Early κ v.kem a mv x) → d.twin = false → ¬ Twin κ s →
  Coupled (fun l r => (r.1.1.2.twin ∨ Twin κ r.1.2.1 ∨ r.1.2.2) ∨ (l.1 = r.1.1.1 ∧ Mirror H E Ends gt gp v z.toSeeds l.2 r.1.1.2 r.1.2.1 r.2)) 1 0
    (Env.closed.law (Drawn.answer κ K v.ids (glued κ wd gt gp) H E Ends dec wd v.toVault mv x)) (markedMove κ H E Ends gt gp z mv d (s, m) b)
/-- At the start the relation holds. -/
def Starts : Prop := ∀ (p : Setup) κ K H E Ends (gt : (x : In p (primitives p κ K)) → x.Out) gp v z,
  Mirror (p := p) H E Ends gt gp v z ⟨[], [], [], [], [], []⟩ .empty ⟨[], [], [], [], []⟩ .empty
/-- At the end, a win of the game with drawn secrets is a win against the parties with typed inputs, or a twin. -/
def Wins : Prop := ∀ (p : Setup) κ K H E Ends (gt : (x : In p (primitives p κ K)) → x.Out) gp v (z : Ring p (primitives p κ K)) (x : Drawn.State p) d s b
  (NG N : ℕ) (y : Bytes × Bytes × Sig), Rooted gt gp v z → Mirror (p := p) H E Ends gt gp v z.toSeeds x d s b →
  Drawn.Clash x ∨ (∃ h ∈ x.disk.find? (·.held.sharing.name = y.1), Records.Typed.Accepts H E h.held.sharing.rho h.held.sharing.t y.2.1 y.2.2 ∧
    x.Open κ v.ids (seen κ gt gp) (·.sharing) Drawn.log NG N h y.2.1) →
  Records.Typed.Won H E NG N (digestOf y.1, y.2.1, y.2.2) s ∨ Twin κ s ∨ d.twin
end Gyre.Party.Many
