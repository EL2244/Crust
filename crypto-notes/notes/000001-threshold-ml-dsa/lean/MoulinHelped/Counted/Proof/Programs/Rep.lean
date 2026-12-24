import MoulinHelped.Counted.Proof.Programs.Base
open Common Cost MoulinMajority
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α γ O Q A : Type} {R : Q → Type} (β : ℕ)

instance : Data Output := ⟨fun
  | .key => num 0 | .keyMask => num 1 | .tieMask => num 2 | .seedCoin => num 3 | .quotient => num 4 | .testBits => num 5 | .macKeys => num 6 | .tagTest => num 7
  | .part => num 8 | .pad => num 9 | .wideMask => num 10 | .nonce i => code (0, i) | .cross i => code (1, i) | .noise i => code (2, i)⟩
instance : Data Use := ⟨fun
  | .point b => code (0, b) | .deal b => code (1, b) | .opening n => code (2, n) | .rounding => num 3 | .online => num 4⟩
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
class IsTry (n : ℕ) : Prop where out : n < 32
instance {n : ℕ} [h : Fact (n < 32)] : IsTry n := ⟨h.out⟩
instance {z : Cost.Held (upto 31)} : IsTry z.a := ⟨Nat.lt_succ_of_le z.ok.2⟩
instance {i : Fin 32} : IsTry i.val := ⟨i.isLt⟩
instance {n : ℕ} [h : IsTry n] : InUse (.nonce n) := ⟨by simpa using h.out⟩
instance {n : ℕ} [h : IsTry n] : InUse (.cross n) := ⟨by simpa using h.out⟩
instance {n : ℕ} [h : IsTry n] : InUse (.noise n) := ⟨by simpa using h.out⟩
abbrev arc : Cost.Rep PairStreams := fits (2 ^ 35) (table (table twin))
abbrev arcs : Cost.Rep (PairStreams × PairStreams) := fits (2 ^ 36 + 1) (Cost.both arc arc)
def diths : Cost.Rep (ℕ → Pair) := fun d w => w.size ≤ 2 ^ 26 ∧ ∀ c < 64, pairs 70 (d c) (w.get (code c).path)
def sides (r : Cost.Rep γ) : Cost.Rep (Bool → γ) := fun f w => r (f false) w.fst ∧ r (f true) w.snd ∧ w = pair w.fst w.snd
def sparse (x : γ) (r : Cost.Rep γ) : Cost.Rep (Party G → γ) := fun f w =>
  w.size ≤ 2 ^ 39 ∧ ∃ s : Finset (Party G), seatSet s w.fst ∧ table r f w.snd ∧ ∀ j ∉ s, f j = x
def mostly (r : Cost.Rep γ) : Cost.Rep (Party G → γ) := fun f w => w.size ≤ 2 ^ 39 ∧ ∀ j, let u := w.snd.get (code j).path
  r (f j) (if u = num 0 then w.fst else u.snd)
def nonce : Cost.Rep (ℕ ⊕ ℕ) := fun x w => x.elim (fun i => w = pair (num 1) (num i) ∧ i < 2 ^ 300) fun n => w = num n ∧ n.size ≤ 2 ^ 21
def row : Cost.Rep Row := fun r w => ∃ c : Moulin.Proof.Class, r = c.row ∧ w = code c
def thinRow (f : ℕ) : Row := let r := Class.c32.row; { r with d1 := narrowChain f r.d1, d2 := narrowChain f r.d2 }
def thin : Cost.Rep Row := fun r w => ∃ f, 1 ≤ f ∧ f ≤ 63 ∧ r = thinRow f ∧ w = num f
abbrev chal : Cost.Rep Shared.Gauss.Chal := fits (2 ^ 15) (table (sized 5))
abbrev vecQ {n : ℕ} : Cost.Rep (Vec n Fq) := fits (2 ^ 18) (table fq)
abbrev entries : Cost.Rep (Party G → Vals) := fits (2 ^ 39) (table vals)
def tuple : List Val → Val := List.foldr pair (num 0)

def own (t : Task G) : Cost.Rep (PartyState G) := fun o w => ∃ a b c, w = tuple [a, b, c] ∧
  atSeats t arcs o.streams a ∧ sides (fits (2 ^ 39) (atSeats t vals)) o.received b ∧ diths o.dither c
def body : Cost.Rep (Message G) := fun x w => ∃ a b c d e f, w = tuple [a, b, c, d, e, f] ∧ vals x.sum a ∧ vals x.toCoordinator b ∧
  mostly vals x.entry c ∧ sides entries x.deal d ∧ fits (2 ^ 26) (table (maybe (pairs 70))) x.seeds e ∧ vals x.covered f
def rows : Cost.Rep (ℕ → ℕ → Bool) := fun f w => w.size ≤ 2 ^ 36 ∧ ∃ s ≤ 2 ^ 17, w.fst = num s ∧ table (sized 2) (f 0) w.snd ∧
  (∀ n, 2 ^ 28 ≤ n → f 0 n = false) ∧ ∀ g n, f g n = f 0 (s * g + n)
def auxOf (y : Bytes) (p : Option Bytes) : List ℕ := y.map (·.val) ++ p.elim [] fun p => 256 :: p.map (·.val)
def common : Cost.Rep (Broadcast G) := fun r w => ∃ a b c d e f g h i, w = tuple [a, b, c, d, e, f, g, h, i, code r.fast] ∧ vals r.sum a ∧
  vals r.word b ∧ sparse 0 vals r.list c ∧ sparse (.inr 0) nonce r.nonces d ∧ e = code r.sid ∧
  (f = code r.audited ∧ r.audited ⊆ range 64) ∧ rows r.rows g ∧
  (sized (β + 2 ^ 12) r.request h ∧ r.request.1.length ≤ 32 ∧ (∀ τ ∈ r.request.1, τ < 32) ∧ (code r.request.2).size ≤ β) ∧
  ∃ (y : Bytes) (p : Option Bytes), r.aux = auxOf y p ∧ Cost.both (sized β) (sized (2 ^ 21 + 16)) (y, p) i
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
def ownAt (N n i k : ℕ) : Prop := k < N ∧ k % n = i
def gated (holds : Vals → Prop) (shown : Vals → Vals) (w : Val) : Prop := w = num 0 ∧ (∀ v, holds v) ∧ shown = id ∨
  ∃ (c : ℕ × ℕ) (N N' n i : ℕ) (y : Vals) (u : Val), w = pair (code (c, N, N', n, i)) u ∧ (c.1 ≤ 2 ^ 16 ∧ c.2 ≤ 2 ^ 16 ∧ N ≤ 2 ^ 16 ∧
    N' ≤ 2 ^ 16 ∧ n ≤ 128 ∧ i ≤ 128) ∧ vals y u ∧ (∀ v, holds v ↔ ∀ k, ownAt N' n i k → (y k).2 + (v k).2 = 0) ∧
    ∀ v, shown v = cut c fun k => ((v k).1, if ownAt N n i k then 0 else (v k).2)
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
inductive Answer | mat (A : Mat) | wts (g : Weights) | mu (y : Bytes) | picks (p : ℕ → Option Pick) | none
def Answer.get : (x : Ask) → Answer → x.Ans
  | .matrix _, mat A => A | .matrix _, _ => 0 | .weights .., wts g => g | .weights .., _ => 0 | .spend .., mu y => y
  | .spend .., _ => [] | .offsets .., picks p => p | .offsets .., _ => fun _ => .none | .store .., _ => () | .report _, _ => ()
def pick : Cost.Rep Pick := fun p w => ∃ c, w = tuple [code p.k, code p.ct, c] ∧ p.ct.length ≤ 48 ∧ chal p.c c
def answer : Cost.Rep Answer := fun x w => match x with
  | .mat A => w.fst = num 0 ∧ matrix A w.snd | .wts g => w.fst = num 1 ∧ table (table (sized 9)) g w.snd
  | .mu y => w.fst = num 2 ∧ sized 520 y w.snd
  | .picks p => w.fst = num 3 ∧ table (maybe pick) p w.snd ∧ ∀ τ, 32 ≤ τ → p τ = .none | .none => w.fst = num 4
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
end MoulinHelped.Counted.Programs
