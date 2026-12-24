import LateApproval.Statement.Gate
import LateApproval.Statement.Bound
import MoulinTables.Statement.Wire.Game

/-! # Frazil after a late approval: three rounds, over the ideal steps

The model, its points against proofs/frazil.md and the costs of the forger are those of `MoulinTables/Statement` (`Vault`, `Signers`, `Simulator` and `Claims`): one key, static
corruption, classical random oracles, a uniform matrix, exact noise, ideal digests and no copy of memory. List and Mask need no approval. Release waits at the gate.

One point of `Signers` falls away: List approves nothing. The field `signed` of the book now holds the messages of complete lists, and no game here reads it.

The theorem holds for three notions. `signedLate` is that of Theorem 1 in proofs/one-round-on-seeds.md, and `approved` follows from the gate. `released` is
stronger and goes beyond that file: refusals
do not excuse a message. It is a notion of the ideal steps, where the adversary learns a verdict only by asking for it. On messages a sent body can be opened
unseen, so no claim there uses it. -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables
open MoulinTables.Wire (sent done)
variable {p : Profile}

/-! ## The game -/
/-- The last request of the view releases positions. On messages, only such a request is answered with bodies or terms for keys `ξ` and `ξ'`. -/
def Opening (v : View p) : Prop := sent v < done v
/-- These are the first bodies of the list, which go with the terms for the keys `ξ`. -/
def First (v : View p) : Prop := sent v = 0 ∧ 0 < done v
/-- All honest members of a list on the message, of which there is one at least, have sent their first bodies on one view. -/
def SignedLate (C : Finset p.Party) (B : Book p) (msg : Bytes) : Prop :=
  ∃ v : View p, v.list.msg = msg ∧ First v ∧ (v.list.signers \ C).Nonempty ∧ B.Agreed C v
/-- A position of a list on the message has passed, so its response has shown. -/
def Released (B : Book p) (msg : Bytes) : Prop := ∃ n, ∃ r ∈ B.records n, r.list.msg = msg ∧ r.passed ≠ none
/-- The message is excused under the notion. -/
def Excused (C : Finset p.Party) (B : Book p) (G : Gate p) (msg : Bytes) : Notion → Prop
  | .released => Released B msg | .signedLate => SignedLate C B msg | .approved => G.Approved C msg
/-- A request releases positions if it reports their numbers `D`. -/
def door : Door p (Call.Reply (p := p)) where
  joins | .list j l, some _ => some (j, l) | _, _ => none
  opens | .step j n _ (_ :: _) _ => some (j, n, none) | _ => none
abbrev Late (p : Profile) := Announcer p (Call.Reply (p := p))
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not excused. -/
def game (ν : Notion) (A : Late p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((((msg, s), G), B), _) ← (around C C' Q (door.gated A)).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ ¬ Excused C B G msg ν)

/-! ## The simulator -/
variable (p) in
/-- The state of `MoulinTables.Sim`, with the bit `b⁺` of each attempt. -/
structure Sim where
  covers : Name → Cover p.seeds := fun _ => ⟨0, 0⟩
  may : Name → Bool := fun _ => false
  faces : Name → Face p.seeds := fun _ => ⟨0, 0⟩
  ahead : Name → Ahead := fun _ => {}
  plans : Name → Option Plan := fun _ => none
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The walk along a complete list, from position `i` on. A position is *live* if no earlier one passes or lacks a pick. A live position with `b⁺ = 1` gets the values of its attempt, and passes with the chance `p̄/p̄₀`, cut at 1.
All other positions read the true hash. -/
def walk (A : Mat) (l : Listing p) (κ : Toss) : List Position → ℕ → Bool → Sim p → Opens (Sim p)
  | [], _, _, s => pure s
  | x :: rest, i, live, s => do
    let may := s.may x.attempt
    let some (y, c) ← opens A l x (if live && may then some (s.ahead x.attempt).values else none) | pure s
    let D ← sample (unif Fp)
    let b ← sample (biased (.ofReal (if may then passRate (s.covers x.attempt) (s.faces x.kit) (c.getD 0) D / most .three else 0)))
    let tested := live && c.isSome
    walk A l κ rest (i + 1) (tested && !b) { s with
      shifts := update s.shifts (κ, l, i) (some y), plans := if tested then update s.plans x.kit (some ⟨x.attempt, c.getD 0, D, b⟩) else s.plans }
/-- The answers of the simulator. It draws `b⁺` when the attempt is made, where proofs/resets-lift-seeds-options.md (Theorem 26) draws it at Commit. At `b⁺ = 0`
the sum `Ω` is uniform. It gives up on a
list whose coin was guessed, which it sees among the calls of `H₊`. -/
def simulate (k : Public) : (x : Ask p) → Sim p → Opens (x.Reply × Sim p)
  | .key, s => pure (some k, s)
  | .nonce a known, s => do
    let e ← sample (unif (Fin 256 → Short)); let b ← sample (biased (.ofReal (most .three)))
    pure (e, { s with covers := update s.covers a ⟨known, e⟩, may := update s.may a b })
  | .kit κ known, s => (fun r => (r, { s with faces := update s.faces κ ⟨fun U => (known U, r.1 U), r.2⟩ })) <$> sample (unif _)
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
  | .mask a κ c, s => (fun D => ((s.plans κ).elim D fun π => if π.attempt = a ∧ π.chal = c then π.mask else D, s)) <$> sample (unif Fp)
  | .verdict a κ _ _, s => pure ((s.plans κ).bind fun π => if π.pass then some (s.ahead a).response else none, s)
variable (p) in
abbrev sparing : Sparing (bare p) := { Sim := Sim p, Side := Side, start := {}, step := simulate, fix := fun s o => pure (writes s o) }
/-- The key-only forger for `m` moves. It runs the adversary once, with the honest preparers around it, beside the simulator. -/
def forger (m : ℕ) (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNmaStrict (caps m) (sparing p) (Prod.fst <$> around C C' Q A) k

/-! ## The claims -/
/-- What the gate keeps: a party has approved each list on which it has answered a request that releases positions, and a message that is signed late is approved. -/
def Kept (B : Book p) (G : Gate p) : Prop := (∀ j, ∀ v ∈ B.called j, Opening v → ⟨j, v.list, v.list.msg⟩ ∈ G.given) ∧
  ∀ msg, SignedLate C B msg → G.Approved C msg
/-- **The notions are in order,** at each end of each run, whatever the replies are. -/
def Orders : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Late p α), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Leaves (fun r => Kept C r.2 r.1.2 ∧ ∀ msg, Released r.2 msg → SignedLate C r.2 msg) (around C C' Q (door.gated A))
/-- **The theorem, for one key,** and in numbers. It ends at key-only forgery of stock ML-DSA-65 with `t` given. -/
def Unforgeable : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Late p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → Adversary.Calls (door.shut A) h m →
  Within (Pr (game C C' Q ν A)) 0 .three Q h m (World.rom.nma65 true (forger C C' Q m (door.shut A)))
/-- **The game holds the base one.** A win in the game of `MoulinTables`, where List approves, is a win here with approvals at the last moment. -/
def Contains : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Adversary p (Bytes × Sig)), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Pr (MoulinTables.game C C' Q A) ≤ Pr (game C C' Q ν (door.prompt A))
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other move. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q n : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C C' Q n A k) (h + 544 * m)

end LateApproval.Three
