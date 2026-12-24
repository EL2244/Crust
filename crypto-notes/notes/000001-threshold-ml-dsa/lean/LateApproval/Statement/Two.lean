import LateApproval.Statement.Gate
import LateApproval.Statement.Bound
import MoulinTables.Statement.Two.Claims

/-! # Frazil after a late approval: two rounds, over the ideal steps

The model is that of `MoulinTables/Statement/Two`. List needs no approval, and each Answer waits at the gate. The notions, the simulator and the claims are
those of three rounds. -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Toss Plus Position Ahead lookUp)
open MoulinTables.Two
open MoulinCores (Chal)
variable {p : Profile}

/-! ## The game -/
/-- The view holds a request for Answer. -/
def Opening (v : View p) : Prop := v.steps ≠ []
/-- It is the first one, which goes with the terms for the keys `ξ`. -/
def First (v : View p) : Prop := v.steps.length = 1
/-- The three notions, as in three rounds. -/
def SignedLate (C : Finset p.Party) (B : Book p) (msg : Bytes) : Prop :=
  ∃ v : View p, v.list.msg = msg ∧ First v ∧ (v.list.signers \ C).Nonempty ∧ B.Agreed C v
def Released (B : Book p) (msg : Bytes) : Prop := ∃ n, ∃ r ∈ B.records n, r.list.msg = msg ∧ r.passed
def Excused (C : Finset p.Party) (B : Book p) (G : Gate p.toProfile) (msg : Bytes) : Notion → Prop
  | .released => Released B msg | .signedLate => SignedLate C B msg | .approved => G.Approved C msg
def door : Door p.toProfile (Call.Reply (p := p)) where
  joins | .list j l, some _ => some (j, l) | _, _ => none
  opens | .step j n .. => some (j, n, none) | _ => none
abbrev Late (p : Profile) := Announcer p.toProfile (Call.Reply (p := p))
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not excused. -/
def game (ν : Notion) (A : Late p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((((msg, s), G), B), _) ← (around C C' Q (door.gated A)).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ ¬ Excused C B G msg ν)

/-! ## The simulator -/
variable (p) in
/-- The state of `MoulinTables.Two.Sim`, with the bit `b⁺` of each attempt. -/
structure Sim where
  covers : Name → Cover p.row p.seeds := fun _ => ⟨0, 0, 0⟩
  may : Name → Bool := fun _ => false
  ahead : Name → Ahead := fun _ => {}
  plans : Name → Option (Name × Chal × Fm p.seeds × Bool) := fun _ => none
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The walk along a complete list, from position `i` on. -/
def walk (A : Mat) (l : Listing p) (κ : Toss) : List Position → ℕ → Bool → Sim p → Opens (Sim p)
  | [], _, _, s => pure s
  | x :: rest, i, live, s => do
    let may := s.may x.attempt
    let some (y, c) ← opens A l x (if live && may then some (s.ahead x.attempt).values else none) | pure s
    let v ← sample (unif (Fm p.seeds))
    let b ← sample (biased (.ofReal (if may then (s.covers x.attempt).rate p.digit (c.getD 0) v / most p.row else 0)))
    let tested := live && c.isSome
    walk A l κ rest (i + 1) (tested && !b) { s with
      shifts := update s.shifts (κ, l, i) (some y), plans := if tested then update s.plans x.kit (some (x.attempt, c.getD 0, v, b)) else s.plans }
/-- The answers of the simulator. -/
def simulate (k : Public) : (x : Ask p) → Sim p → Opens (x.Reply × Sim p)
  | .key, s => pure (some k, s)
  | .attempt a known, s => do
    let r ← sample (unif ((Fin p.seeds → Piece p.row p.seeds) × Opened p.row)); let b ← sample (biased (.ofReal (most p.row)))
    pure (r, { s with covers := update s.covers a ⟨known, r.1, r.2⟩, may := update s.may a b })
  | .coin _, s => pure ((), s)
  | .commit a C split, s => do
    let o ← sample (unif (Fin 16 → Out)); let c ← picked o
    let e ← sample (unif (Vec 5 Fq)); let z ← sample (split.response C a); let Ω ← sample (unif (Vec 6 Fq))
    let Ω := (if s.may a then c else none).elim Ω fun c => image k.1.2 z - scale c k.2
    pure ((e, Ω - k.1.2.app e), { s with ahead := update s.ahead a ⟨o, c, modq z.1 - e⟩ })
  | .plus κ l i, s => (fun r => (r.1, { s with shifts := r.2 })) <$> sample (lookUp s.shifts (κ, l, i))
  | .complete l, s => do
    let κ ← sample (unif Toss)
    if ∃ i, s.shifts (κ, l, i) ≠ none then pure (κ, s) else (κ, ·) <$> walk k.1.2 l κ (l.positions.take 16) 0 true s
  | .answer a c, s => (fun v => (((s.plans a).elim v fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else v,
      (s.plans a).bind fun π => if π.2.2.2 then some (s.ahead a).response else none), s)) <$> sample (unif (Fm p.seeds))
variable (p) in
abbrev sparing : Sparing (bare p) := { Sim := Sim p, Side := Side, start := {}, step := simulate, fix := fun s o => pure (writes s o) }
/-- The key-only forger for `m` moves. -/
def forger (m : ℕ) (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNmaStrict (caps m) (sparing p) (Prod.fst <$> around C C' Q A) k

/-! ## The claims -/
/-- What the gate keeps. -/
def Kept (B : Book p) (G : Gate p.toProfile) : Prop := (∀ j, ∀ v ∈ B.called j, Opening v → ⟨j, v.list, v.list.msg⟩ ∈ G.given) ∧
  ∀ msg, SignedLate C B msg → G.Approved C msg
/-- **The notions are in order,** at each end of each run, whatever the replies are. -/
def Orders : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Late p α), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Leaves (fun r => Kept C r.2 r.1.2 ∧ ∀ msg, Released r.2 msg → SignedLate C r.2 msg) (around C C' Q (door.gated A))
/-- **The theorem, for one key,** and in numbers. -/
def Unforgeable : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Late p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → Adversary.Calls (door.shut A) h m →
  Within (Pr (game C C' Q ν A)) 0 p.row Q h m (World.rom.nma65 true (forger C C' Q m (door.shut A)))
/-- **The game holds the base one.** -/
def Contains : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Adversary p (Bytes × Sig)), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Pr (MoulinTables.Two.game C C' Q A) ≤ Pr (game C C' Q ν (door.prompt A))
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other move. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q n : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C C' Q n A k) (h + 544 * m)

end LateApproval.Two
