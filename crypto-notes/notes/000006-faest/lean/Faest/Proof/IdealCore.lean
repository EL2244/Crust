import Faest.Proof.IdealBase
/-! Games in which hidden keys are used on a few blocks each: definitions. -/
namespace Faest.Ideal
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α σ : Type}

/-- Encrypt a list of blocks under a hidden key. -/
abbrev ChalSig (κ : Nat) : Sig := ⟨BitVec κ × List Block, fun _ => List Block⟩

structure Chal (κ : Nat) where
  k : BitVec κ
  ins : List Block
  outs : List Block

abbrev Draw := List Block → Prog Sig.empty (List Block)
def drawPerm : Draw := fun xs => ((mapList (ask (S := PrpSig)) xs).simulate lazyPerm []).bind fun r => .pure r.1
def drawUnif : Draw := mapList fun _ => bits 128

/-- What the analysis uses of a way to answer a challenge. -/
def DrawOK (D : Draw) : Prop := ∀ xs, xs.Nodup →
  All (·.length = xs.length) (D xs) ∧ ∀ y, (D xs).expect (fun ys => ind (y ∈ ys)) ≤ xs.length / 2 ^ 128

def logged (D : Draw) : Handler (ChalSig κ) Sig.empty (List (Chal κ)) :=
  fun q cs => (D q.2).bind fun ys => .pure (ys, ⟨q.1, q.2, ys⟩ :: cs)

variable (H : Handler S (ChalSig κ) σ)

/-- One query of the adversary, with the challenges that it causes, newest first. -/
def call (D : Draw) (q : S.Q) (s : σ) : Prog Sig.empty ((S.R q × σ) × List (Chal κ)) := (H q s).simulate (logged D) []

def world (D : Draw) : Handler (S.cipher κ 128) Sig.empty (σ × Tab κ 128 × List (Chal κ))
  | .inl q, (s, t, cs) => (call H D q s).bind fun r => .pure (r.1.1, (r.1.2, t, r.2 ++ cs))
  | .inr c, (s, t, cs) => (lazyE c t).bind fun r => .pure (r.1, (s, r.2, cs))

def real (E : Cipher κ 128) : Handler S Sig.empty σ :=
  fun q s => (H q s).lift (S := ChalSig κ) fun c => .pure (c.2.map (E.enc c.1))
def plain (D : Draw) : Handler S Sig.empty σ := fun q s => (H q s).lift (S := ChalSig κ) fun c => D c.2

def Hit (e : Ent κ 128) (c : Chal κ) : Prop := e.k = c.k ∧ (e.x ∈ c.ins ∨ e.y ∈ c.outs)
def Meet (c c' : Chal κ) : Prop := c.k = c'.k ∧ ((∃ x ∈ c.ins, x ∈ c'.ins) ∨ ∃ y ∈ c.outs, y ∈ c'.outs)
def Bad (t : Tab κ 128) (cs : List (Chal κ)) : Prop := (∃ e ∈ t, ∃ c ∈ cs, Hit e c) ∨ ¬cs.Pairwise fun c c' => ¬Meet c c'

/-- Expectation at the end of a run in world `D`. -/
def eWorld (D : Draw) (B : Prog (S.cipher κ 128) α) (s : σ) (f : α → Tab κ 128 → List (Chal κ) → Rat) : Rat :=
  (B.simulate (world H D) (s, [], [])).expect fun r => f r.1 r.2.2.1 r.2.2.2

noncomputable def pWith (h : Cipher κ 128 → Handler S Sig.empty σ) (B : Prog (S.cipher κ 128) Bool) (s : σ) : Rat :=
  icm fun E => ((B.given E).simulate (h E) s).expect fun r => ind (r.1 = true)

def pairSum {β : Type} (f : β → β → Rat) : List β → Rat
  | [] => 0
  | c :: cs => lsum cs (f c) + pairSum f cs

def mIn (cs : List (Chal κ)) (x : Block) : Nat := cs.countP (x ∈ ·.ins)
def mOut (cs : List (Chal κ)) (y : Block) : Nat := cs.countP (y ∈ ·.outs)

/-- Pairs of a challenge and a key under which the adversary chose one of its inputs (forward) or outputs (inverse). -/
noncomputable def chosen (t : Tab κ 128) (cs : List (Chal κ)) : Rat :=
  lsum cs fun c => lsum Enum.elems fun k => ind (∃ e ∈ t, e.k = k ∧ if e.fwd then e.x ∈ c.ins else e.y ∈ c.outs)

/-- The sizes of a call. `I` is an invariant of the state, `wrong` marks the queries that are not allowed. -/
structure Sized (I : σ → Prop) (wrong isCall : S.Q → Bool) (ν b n : Nat) : Prop where
  small : ∀ q s, wrong q = false → I s →
    (H q s).AtMost (S := ChalSig κ) (fun c => !(decide c.2.Nodup && decide (c.2.length ≤ n))) 0
  all : ∀ D q s, wrong q = false → I s → All (fun r => I r.1.2 ∧ (r.2.flatMap (·.ins)).Nodup ∧
    r.2.length ≤ (if isCall q then ν else 0) ∧ (r.2.flatMap (·.ins)).length ≤ b) (call H D q s)

/-- A given block is rarely an input of the next call. -/
def Spread (D : Draw) (I : σ → Prop) (wrong : S.Q → Bool) (ρ : Rat) : Prop := ∀ q s, wrong q = false → I s →
  ∀ x, (call H D q s).expect (fun r => ind (x ∈ r.2.flatMap (·.ins))) ≤ ρ

/-- Each key is independent of the answer and of its own blocks, and two keys of one call rarely agree. -/
structure Hidden (D : Draw) (I : σ → Prop) (wrong : S.Q → Bool) (b : Nat) : Prop where
  key : ∀ q s, wrong q = false → I s → ∀ g : S.R q × σ → List Block → List Block → BitVec κ → Rat, (∀ r a o k, 0 ≤ g r a o k) →
    (call H D q s).expect (fun r => lsum r.2 fun c => g r.1 c.ins c.outs c.k) ≤
      (call H D q s).expect fun r => lsum r.2 fun c => avg (g r.1 c.ins c.outs)
  pair : ∀ q s, wrong q = false → I s → (call H D q s).expect (fun r =>
    pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2) ≤ b * b / 2 / 2 ^ κ

end Faest.Ideal
