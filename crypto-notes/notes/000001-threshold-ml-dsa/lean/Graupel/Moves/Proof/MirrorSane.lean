import Graupel.Adaptive.Whole.Proof.MirrorFrame
import Graupel.Moves.Proof.Plan
import Graupel.Moves.Proof.StoreRare
/-! # Across resharing: the players over the hidden stores at fixed tables, and what holds of their state -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (go)
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open Graupel.Reshare.AfterKeygen (machines title)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-! ## The game at fixed tables -/
/-- The stores with their ledger. -/
abbrev Shelf (L : Line) (kem : Kem) := Vault L kem × List (Mark L kem.CT)
section
variable (T : (z : Spot L kem.CT) → z.Ans) (O : (z : Oracles) → z.Ans)
/-- The answers of the hidden stores, and of the oracles beside them. -/
def shelf (x : Door L kem) (s : Shelf L kem) : x.Reply × Shelf L kem :=
  let r := eval T (stores F (tabled call) x s.1); (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)
def beneath : (x : Door L kem ⊕ Oracles) → Shelf L kem → Two Door.Reply Oracles.Ans x × Shelf L kem
  | .inl x, s => shelf F T x s
  | .inr z, s => (O z, s)
/-- The players with the stores and the ledger. -/
structure Left where (g : Players F) (v : Vault L kem) (l : List (Mark L kem.CT))
/-- One move after the change. -/
def left (x : Move (scheme F)) (s : Left F) : PMF (x.Reply × Left F) :=
  (lawWith (fun y t => .pure (beneath F T O y t)) (playing F Tamper.Release.Opens x s.g) (s.v, s.l)).map fun r => (r.1.1, ⟨r.1.2, r.2.1, r.2.2⟩)
end
/-- No rare event and no clash so far. -/
def Clean (l : List (Mark L kem.CT)) : Prop := ¬ Ever l Steady.Rare ∧ ¬ Ever l Clash
variable {F}
def Left.Calm (s : Left F) : Prop := s.g.trace.Alive F s.g.handle ∧ Clean s.l
/-- The state at the change, from the state before it. -/
structure Left.First (s : Left F) : Prop where
  core : ∃ x, s.g.core = machines F s.g.log.pub.2 s.g.log.pub.1 (F.hash (title s.g.handle s.g.log.pub.1)) x
  trace : s.g.trace = ⟨[title s.g.handle s.g.log.pub.1], []⟩
  marks : s.g.marks = .start
  log : ∀ e ∈ s.g.log.events, ∃ i, e = .corrupt i
  fallen : ∀ i, i ∈ s.v.fallen ↔ s.g.log.Corrupt i
  ring : s.v.ring = s.v.start ∧ ∀ i r k, (s.v.ring i).sent r k = none
  pairs : ∀ a b, (s.v.ring (0, a)).held b = (s.v.ring (0, b)).held a
  names : (s.v.dest = fun _ _ _ => none) ∧ (s.v.link = fun _ _ _ => none) ∧ (s.v.origin = fun _ => none) ∧ s.v.inner = fun _ => none
  asked : ∀ e ∈ s.v.log, ∃ k x, e = .asked k x
  ledger : ∀ e ∈ s.l, (∃ y ∈ s.v.log, e = .event y) ∨ ∃ i ∈ s.v.fallen, e = .fell i
  events : (∀ y ∈ s.v.log, .event y ∈ s.l) ∧ ∀ i ∈ s.v.fallen, .fell i ∈ s.l

/-! ## Chains of hashed inputs -/
section
variable (F) (H : List (Hashed E L))
/-- tid names the request q. -/
def Requested (tid : Digest) (q : Request L) : Prop := ∃ ek ek' : Seat L → kem.EK,
  let a : Hashed E L := .inr (roster ek q.old); let b : Hashed E L := .inr (roster ek' q.new)
  let x : Hashed E L := .inr (.task q.handle (F.hash a) (F.hash b) q.signers)
  a ∈ H ∧ b ∈ H ∧ x ∈ H ∧ tid = F.hash x
/-- name is the name of a sharing in committee c, which was dealt or which the run o made. -/
def Named (first : Hashed E L) (c : L.Place) (o : Option Digest) (name : Digest) : Prop :=
  match o with
  | none => c = 0 ∧ first ∈ H ∧ name = F.hash first
  | some rid => ∃ tid q u x lists pub T N, Requested F H tid q ∧ q.new = c ∧ .inr (.run tid u) ∈ H ∧ rid = F.hash (.inr (.run tid u)) ∧
      let view := F.hash (.inr (.view rid x)); let handle := F.hash (.inr (.handle view lists))
      .inr (.view rid x) ∈ H ∧ .inr (.handle view lists) ∈ H ∧ .inr (.group pub T N handle) ∈ H ∧ name = F.hash (.inr (.group pub T N handle))
end

/-! ## Runs of resharing -/
/-- What a machine fixed in one of its runs: the role, the name of the request, the nonce, the name of the run and the view. -/
structure Trail (L : Line) where (o : Role L) (tid nonce : Digest) (rid view : Option Digest)
abbrev Ghost (L : Line) := Seat L → ℕ → Option (Trail L)
/-- The trails after a step of s that leaves run r at this stage. -/
def Ghost.after (Γ : Ghost L) (s : Seat L) (r : ℕ) (x : Stage L) : Ghost L := update Γ s (update (Γ s) r (match x with
  | .greeted o tid n => some ⟨o, tid, n, none, none⟩
  | .joined _ rid => (Γ s r).map fun y => { y with rid := some rid }
  | .weighed _ _ view .. => (Γ s r).map fun y => { y with view := some view }
  | _ => Γ s r))
/-- The trails after a move, where g is the state after it. -/
def Ghost.moved (Γ : Ghost L) (g : Players F) : (x : Move (scheme F)) → x.Reply → Ghost L
  | .step s r _, some _ => Γ.after s r ((g.core s).runs r)
  | _, _ => Γ
def Ghost.Grows (Γ Γ' : Ghost L) : Prop := ∀ s r, ∀ y ∈ Γ s r, ∃ y' ∈ Γ' s r,
  y'.o = y.o ∧ y'.tid = y.tid ∧ y'.nonce = y.nonce ∧ (∀ d ∈ y.rid, d ∈ y'.rid) ∧ ∀ d ∈ y.view, d ∈ y'.view
/-- The stage agrees with the trail. -/
def Fits (y : Option (Trail L)) : Stage L → Prop
  | .idle => True
  | .greeted o tid n => y = some ⟨o, tid, n, none, none⟩
  | .joined o rid => ∃ tid n, y = some ⟨o, tid, n, some rid, none⟩
  | .added o rid .. => 128 ≤ o.me.val ∧ ∃ tid n, y = some ⟨o, tid, n, some rid, none⟩
  | .weighed o rid view .. | .listed o rid view .. => 128 ≤ o.me.val ∧ ∃ tid n, y = some ⟨o, tid, n, some rid, some view⟩
/-- The name of a run in which a new party has added its points. -/
def later : Stage L → Option Digest | .added _ d .. | .weighed _ d .. | .listed _ d .. => some d | _ => none
/-- The share comes from a run that does not move a sharing of the key. -/
def _root_.Graupel.Reshare.Moves.Vault.Outer (v : Vault L kem) (o : Option Digest) : Prop := ∃ rid ∈ o, v.inner rid = some false
/-- What holds of the players and the stores while the trace is alive and the ledger is clean. -/
structure Sane (Γ : Ghost L) (s : Left F) : Prop where
  seat : ∀ i, (s.g.core i).seat = i ∧ (s.g.core i).table = s.g.log.pub.1
  share : ∀ i, ∀ p ∈ (s.g.core i).held, ∃ name x, p.secrets = ⟨i.2, L.t i.1, L.n i.1, s.g.log.pub.1, name, x, 0⟩ ∧
    Named F s.g.trace.hashed (title s.g.handle s.g.log.pub.1) i.1 ((s.v.origin i).map (·.1)) name
  bare : ∀ i, (s.g.core i).held = none → ¬ s.g.marks.holds i ∧ s.v.origin i = none
  holds : ∀ i, (s.g.core i).held.isSome →
    if s.g.marks.holds i then s.v.Inner ((s.v.origin i).map (·.1)) else s.v.Outer ((s.v.origin i).map (·.1))
  holder : ∀ i, s.g.marks.holds i → Holds s.g.log i ∧ Covered s.g.log i.1
  fallen : ∀ i, i ∈ s.v.fallen ↔ s.g.log.Corrupt i
  inner : s.v.inner = s.g.marks.runs
  events : ∀ e, .event e ∈ s.l ↔ e ∈ s.v.log
  once : ∀ i r t t', s.g.log.Started i r t → s.g.log.Started i r t' → t = t'
  noted : ∀ i r x o n d, .step i r x o n ∈ s.g.log.events → .release d ∈ n → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers
  stage : ∀ i r, Fits (Γ i r) ((s.g.core i).runs r)
  began : ∀ i r, ∀ y ∈ Γ i r, i = y.o.q.seat y.o.me ∧ (y.o.q.Old y.o.me ∨ y.o.q.New y.o.me) ∧ y.o.q.Admits ∧
    (y.o.me.val < 128 → (s.g.core i).held.isSome) ∧ Requested F s.g.trace.hashed y.tid y.o.q ∧
    s.g.log.Started i r (.reshare ⟨s.g.log.pub.1.pk, committee y.o.q.old⟩ (committee y.o.q.new) (.inr (y.o.q.signers, y.o.q.handle)))
  one : ∀ i r i' r' d, ∀ y ∈ Γ i r, ∀ y' ∈ Γ i' r', d ∈ y.rid → d ∈ y'.rid → y.o.q = y'.o.q ∧ (y.o.me = y'.o.me → i = i' ∧ r = r')
  marked : ∀ i r, ∀ y ∈ Γ i r, ∀ d ∈ y.rid, s.g.marks.runs d = some true →
    Covered s.g.log y.o.q.old ∧ Covered s.g.log y.o.q.new ∧ (y.o.me.val < 128 → s.g.marks.holds i)
  dealer : ∀ i r o d, (s.g.core i).runs r = .joined o d → o.me.val < 128 → ¬ s.g.log.Corrupt i → s.g.marks.holds i →
    s.g.marks.runs d ≠ some false
  added : ∀ i r, ∀ d ∈ later ((s.g.core i).runs r), (s.g.marks.runs d).isSome
  runs : ∀ d, (s.g.marks.runs d).isSome → ∃ i r, ∃ y ∈ Γ i r, d ∈ y.rid
  link : ∀ i r, ∀ y ∈ Γ i r, y.rid.isSome → ∀ k, y.o.q.Keyed y.o.me k →
    (∀ h ∈ s.v.link i r k, h.ends = if y.o.me < k then (i, y.o.q.seat k) else (y.o.q.seat k, i)) ∧
    (y.o.q.seat k ∉ s.v.fallen → (s.v.link i r k).isSome)
  told : ∀ h rid lo hi sender view, .told h ⟨rid, lo, hi, .weights, sender, view⟩ ∈ s.l →
    ∃ i r, ∃ y ∈ Γ i r, y.o.me = sender ∧ rid ∈ y.rid ∧ view ∈ y.view
  drawn : ∀ i r, ∀ y ∈ Γ i r, y.o.me.val < 128 →
    .used (.coin i ((s.v.origin i).map (·.1))) ((s.v.ring i).held i.2) (.draw y.o.me y.o.fresh .nonce y.tid) true ∈ s.v.log
/-- An invariant of the moves gives these facts. -/
def Guarded : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) T O, Sized L → ∃ Inv : Ghost L → Left F → Prop,
  (∀ s, s.First → Inv (fun _ _ => none) s) ∧ (∀ Γ s, Inv Γ s → s.Calm → Sane Γ s) ∧
  ∀ Γ s x, Inv Γ s → ∀ r ∈ (left F T O x s).support, Inv (Γ.moved r.2.g x r.1) r.2 ∧ (r.2.Calm → Γ.Grows (Γ.moved r.2.g x r.1))
end Graupel.Reshare.Moves.Mirror
