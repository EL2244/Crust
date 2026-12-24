-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.Rep`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
open Common Cost MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α γ O Q A : Type} {R : Q → Type} (β : ℕ)

instance : Data Output := ⟨fun
  | .key => num 0 | .keyMask => num 1 | .tieMask => num 2 | .seedCoin => num 3 | .quotient => num 4 | .testBits => num 5 | .macKeys => num 6 | .tagTest => num 7
  | .part => num 8 | .pad => num 9 | .wideMask => num 10 | .nonce i => code (0, i) | .cross i => code (1, i) | .noise i => code (2, i)⟩
class InUse (x : Output) : Prop where out : ∀ i, x = .nonce i ∨ x = .cross i ∨ x = .noise i → i < 32
def keep : Cost.Rep OutputShares := fun o w => w.size ≤ 2 ^ 38 ∧ ∀ x, InUse x → vals (o x) (w.get (code x).path)
instance (priority := 410) {E v c c' m m' b} {o : OutputShares} {x : Output} [Source v o] [h : Ev E v o keep c m] [e : InUse x]
    [h' : Ev E v x (sized b) c' m'] : Ev E v (o x) vals (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ u u' => ⟨u'.1 ▸ u.2 x e, Nat.mul_le_mul_left 2 u'.2⟩
instance : InUse .key := ⟨by simp⟩
instance : InUse .keyMask := ⟨by simp⟩
instance : InUse .tieMask := ⟨by simp⟩
instance : InUse .seedCoin := ⟨by simp⟩
instance : InUse .quotient := ⟨by simp⟩
instance : InUse .testBits := ⟨by simp⟩
instance : InUse .macKeys := ⟨by simp⟩
instance : InUse .tagTest := ⟨by simp⟩
instance : InUse .part := ⟨by simp⟩
instance : InUse .pad := ⟨by simp⟩
instance : InUse .wideMask := ⟨by simp⟩
instance {n : ℕ} [h : IsTry n] : InUse (.nonce n) := ⟨by simpa using h.out⟩
instance {n : ℕ} [h : IsTry n] : InUse (.cross n) := ⟨by simpa using h.out⟩
instance {n : ℕ} [h : IsTry n] : InUse (.noise n) := ⟨by simpa using h.out⟩
abbrev arc : Cost.Rep PairStreams := fits (2 ^ 35) (table (table twin))
abbrev arcs : Cost.Rep (PairStreams × PairStreams) := fits (2 ^ 36 + 1) (Cost.both arc arc)
def sparse (x : γ) (r : Cost.Rep γ) : Cost.Rep (Party G → γ) := fun f w =>
  w.size ≤ 2 ^ 39 ∧ ∃ s : Finset (Party G), seatSet s w.fst ∧ table r f w.snd ∧ ∀ j ∉ s, f j = x
def mostly (r : Cost.Rep γ) : Cost.Rep (Party G → γ) := fun f w => w.size ≤ 2 ^ 39 ∧ ∀ j, let u := w.snd.get (code j).path
  r (f j) (if u = num 0 then w.fst else u.snd)
abbrev entries : Cost.Rep (Party G → Vals) := fits (2 ^ 39) (table vals)
def own (t : Task G) : Cost.Rep (PartyState G) := fun o w => ∃ a b c, w = tuple [a, b, c] ∧
  atSeats t arcs o.streams a ∧ sides (fits (2 ^ 39) (atSeats t vals)) o.received b ∧ diths o.dither c
def body : Cost.Rep (Message G) := fun x w => ∃ a b c d e f, w = tuple [a, b, c, d, e, f] ∧ vals x.sum a ∧ vals x.toCoordinator b ∧
  mostly vals x.entry c ∧ sides entries x.deal d ∧ fits (2 ^ 26) (table (maybe (pairs 70))) x.seeds e ∧ vals x.covered f
def common : Cost.Rep (Broadcast G) := fun r w => ∃ a b c d e f g h i, w = tuple [a, b, c, d, e, f, g, h, i, code r.fast] ∧ vals r.sum a ∧
  vals r.word b ∧ sparse 0 vals r.list c ∧ sparse (.inr 0) nonce r.nonces d ∧ e = code r.sid ∧
  (f = code r.audited ∧ r.audited ⊆ range 64) ∧ rows r.rows g ∧
  (sized (β + 2 ^ 12) r.request h ∧ r.request.1.length ≤ 32 ∧ (∀ τ ∈ r.request.1, τ < 32) ∧ (code r.request.2).size ≤ β) ∧
  ∃ y : Bytes, r.aux = y.map (·.val) ∧ sized β y i
def priv : Cost.Rep (Private G) := fun p w => ∃ a b c, w = tuple [a, b, c] ∧ fits (2 ^ 45) (table (maybe arcs)) p.named a ∧
  sides (sparse 0 vals) p.received b ∧ seatSet p.spoiled c
def privE : Cost.Rep (Private G) := fun p w => ∃ a b c, w = tuple [a, b, c] ∧ fits (2 ^ 45) (table (maybe arcs)) p.named a ∧
  sides (mostly vals) p.received b ∧ seatSet p.spoiled c
def recordOn (hand : Bool) (r : Vals) : OutputShares → Vals := if hand then fun o => cut (5912, 2608) (o .keyMask + r) else keyTagged r
def step : Cost.Rep Step := fun x w => w.size ≤ 2 ^ 25 ∧ match x with
  | .other => w.fst = num 0 | .commit => w.fst = num 1
  | .w A img => w.fst = num 2 ∧ Cost.both matrix (table vecQ) (A, img) w.snd
  | .testValue c => w.fst = num 3 ∧ table (maybe chal) c w.snd | .accept g => w.fst = num 4 ∧ table (maybe fp) g w.snd
  | .release g => w.fst = num 5 ∧ table (maybe fp) g w.snd
  | .tag k of x s => ∃ (hand : Bool) (r : Vals), ∃ a c d, w = tuple [num 6, num k, a, code hand, c, d] ∧ (2 ≤ k ∧ k ≤ 5) ∧ cnt of a ∧
      x = recordOn hand r ∧ vals r c ∧ vals (cut (16, 32) s) d
def said : Cost.Rep (Response G) := fun x w => match x with
  | .quiet => w = tuple [num 0] | .sent b => w.fst = num 1 ∧ body b w.snd | .complaint j => w.fst = num 2 ∧ w.snd = code j
  | .disclosed k d => w.fst = num 3 ∧ Cost.both (fits (2 ^ 45) (table arcs)) diths (k, d) w.snd

inductive Event (G : Setup) (A : Type) | reply (r : Broadcast G) (l : Party G → Vals) | answer (a : A)
def play (get : (x : Q) → A → R x) : List (Event G A) → PartySteps G O Q R γ → PartySteps G O Q R γ × List (Event G A)
  | .reply r l :: h, .send _ k => play get h (k r l)
  | .answer a :: h, .ask x k => play get h (k (get x a))
  | h, p => (p, h)
def event (rA : Cost.Rep A) : Cost.Rep (Event G A) := fun x w => match x with
  | .reply r l => w.fst = num 0 ∧ Cost.both (common β) (sparse 0 vals) (r, l) w.snd | .answer a => w.fst = num 1 ∧ rA a w.snd
abbrev events (rA : Cost.Rep A) : Cost.Rep (List (Event G A)) := many (event β rA) 64
def sent (t : Task G) (o : O) : Cost.Rep (Outgoing G O) := fun m w => ∃ a b e g, w = [a, b, code m.lists, code m.spread, e].foldr pair g ∧
  body (m.body o) a ∧ seatSet m.echo b ∧ (∀ j ∈ m.echo, j ∈ seats t) ∧ step m.step e ∧ gated m.holds m.shown g
def front (t : Task G) (o : O) (rQ : Cost.Rep Q) (rA : Cost.Rep A) (r : Cost.Rep γ) : Cost.Rep (PartySteps G O Q R γ × List (Event G A)) := fun x w =>
  events β rA x.2 w.snd ∧ match x.1 with
  | .done b => w.fst.fst = num 0 ∧ r b w.fst.snd | .fail => w.fst.fst = num 1
  | .send m _ => w.fst.fst = num 2 ∧ sent t o m w.fst.snd | .ask y _ => w.fst.fst = num 3 ∧ rQ y w.fst.snd
class Plays (E : Library) (get : (x : Q) → A → R x) (t : Task G) (o : O) (rQ : Cost.Rep Q) (rA : Cost.Rep A) (v : Val) (p : PartySteps G O Q R γ)
    (r : outParam (Cost.Rep γ)) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∀ h w, events β rA h w → Ev E (pair v w) (play get h p) (front β t o rQ rA r) c n

abbrev PlaysEarly (E : Library) (t : Task G) (o : PartyState G) := @Plays G γ (PartyState G) Empty Empty (fun _ => Unit) β E (fun x _ => x.elim) t o never never
def keptAt (i : Party G) (o : PartyState G) : Cost.Rep (PrepResult G) := fun κ w =>
  table (maybe vecP) κ.revealed w.fst ∧ keep (κ.out i o) w.snd ∧ ∀ τ, 32 ≤ τ → κ.revealed τ = none
def Answer.get : (x : Ask) → Answer → x.Ans
  | .matrix _, .mat A => A | .matrix _, _ => 0 | .weights .., .wts g => g | .weights .., _ => 0 | .spend .., .mu y => y
  | .spend .., _ => [] | .offsets .., .picks p => p | .offsets .., _ => fun _ => .none | .store .., _ => () | .report _, _ => ()
def asked (o : OutputShares) : Cost.Rep Ask := fun x w => match x with
  | .matrix rho => w = code (0, rho) | .weights rid ω => w = code (1, rid, ω)
  | .spend key A m => ∃ a b c, w = tuple [num 2, a, b, c] ∧ record key a ∧ matrix A b ∧ sized β m c
  | .offsets r A mu wt => ∃ a b c d, w = tuple [num 3, a, b, c, d] ∧ row r a ∧ matrix A b ∧ sized 520 mu c ∧
      table (maybe (table (sized 15))) wt d
  | .store key share => ∃ a b, w = tuple [num 4, a, b] ∧ record key a ∧ vals (share o) b
  | .report key => ∃ a, w = tuple [num 5, a] ∧ record key a
abbrev PlaysLate (E : Library) (t : Task G) (o : OutputShares) := @Plays G γ OutputShares Ask Answer Ask.Ans β E Answer.get t o (asked β o) answer
def pool : Cost.Rep ReadyBatch := fun p w => ∃ a b c d, w = tuple [a, b, c, d] ∧ record p.key a ∧ matrix p.A b ∧ vecP p.maskedKey c ∧
  table (maybe vecQ) p.image d ∧ ∀ τ, 32 ≤ τ → p.image τ = none
end MoulinHelped.Adaptive.Code
