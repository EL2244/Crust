import Faest.Spec.QIdealCipher
import Faest.QProof.IcmCipher
import Faest.Proof.IdealTreeLink
import Faest.Proof.IdealSwapA
/-! The worlds in the proof for A2*. A slot is a key, an input and an output. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx
variable {κ : Nat} {β ι : Type}

def sw (s : Triple κ 128) (E : Cipher κ 128) : Cipher κ 128 := swapOut E s.1 (E.enc s.1 s.2.1) s.2.2
/-- Program the slots, the oldest (first in the list) last. -/
def prog (l : List (Triple κ 128)) (E : Cipher κ 128) : Cipher κ 128 := l.foldr sw E
/-- The slots of a log, oldest first. -/
def slots (cs : List (Chal κ)) : List (Triple κ 128) := cs.reverse.flatMap fun c => (c.ins.zip c.outs).map fun xy => (c.k, xy)
def WFs (l : List (Triple κ 128)) : Prop := l.Pairwise fun a b => a.1 = b.1 → a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2

/-- A call with uniform blocks, and its log. -/
def U (P : Prog (ChalSig κ) β) : Prog Sig.empty (β × List (Chal κ)) := P.simulate (logged drawUnif) []
/-- A call with the cipher. -/
def Rl (P : Prog (ChalSig κ) β) (E : Cipher κ 128) : Prog Sig.empty β :=
  P.lift (S := ChalSig κ) fun c => .pure (c.2.map (E.enc c.1))

structure CallOK (P : Prog (ChalSig κ) β) (b K : Nat) : Prop where
  size : All (fun r => (r.2.flatMap (·.ins)).Nodup ∧ (r.2.flatMap (·.ins)).length ≤ b ∧
    ∀ c ∈ r.2, c.outs.length = c.ins.length) (U P)
  spread : ∀ x, (U P).expect (fun r => ind (x ∈ r.2.flatMap (·.ins))) ≤ b * (K / 2 ^ 128)
  key : ∀ g : β → List Block → List Block → BitVec κ → Rat,
    (U P).expect (fun r => lsum r.2 fun c => g r.1 c.ins c.outs c.k) =
      (U P).expect fun r => lsum r.2 fun c => avg (g r.1 c.ins c.outs)

variable (C : Ctx) (H : Fn C.P.M) {d : Nat}

def uhOf (iv : Block) : BitVec (3 * C.P.lam) := if C.P.em then 0 else (H ⟨.H0, toBits iv⟩).setWidth _

def tcall (q : C.Mu × C.Chal) : Prog (ChalSig C.P.lam) (TreeOut C) :=
  (bits 128).bind fun ivpre => Tree.body q.2 ivpre (ivOf C H ivpre q.1) (uhOf C H (ivOf C H ivpre q.1))

/-- Uniform blocks, which are programmed into the current cipher. -/
def hT : Handler C.TreeSig Sig.empty C.Ciph
  | .ro q, E => .pure (H q, E)
  | .tree mu δ, E => (U (tcall C H (mu, δ))).bind fun r => .pure (r.1, prog (slots r.2) E)

abbrev THist := List ((C.Mu × C.Chal) × TreeOut C)

/-- Uniform blocks; the queries and answers are logged, oldest first. -/
def hV : Handler C.TreeSig Sig.empty (THist C)
  | .ro q, s => .pure (H q, s)
  | .tree mu δ, s => (U (tcall C H (mu, δ))).bind fun r => .pure (r.1, s ++ [((mu, δ), r.1)])

/-- `φ` draws the log of a call given its answer. -/
def Cond {γ : Type} {M : Nat} (p : ι → Prog Sig.empty (β × γ)) (φ : ι → β → Fin (M + 1) → γ) : Prop :=
  ∀ i F, (p i).expect F = (p i).expect fun r => avg fun w => F (r.1, φ i r.1 w)

def draws (M : Nat) : Nat → Prog Sig.empty (List (Fin (M + 1)))
  | 0 => .pure []
  | r + 1 => .unif M fun w => (draws M r).bind fun v => .pure (w :: v)

/-- The logs of the calls, oldest first. -/
def fill {γ : Type} {M : Nat} (φ : ι → β → Fin (M + 1) → γ) (s : List (ι × β)) (v : List (Fin (M + 1))) : List γ :=
  (s.zip v).map fun a => φ a.1.1 a.1.2 a.2

/-- Given the history, many slots are expected to share a block. -/
def Big {M : Nat} (φ : ι → β → Fin (M + 1) → List (Chal κ)) (m r : Nat) (s : List (ι × β)) : Prop := ∃ z : Block,
  (m + 1 : Rat) < (draws M r).expect (fun v => (((fill φ s v).flatMap slots).countP (·.2.1 = z) : Nat)) ∨
  (m + 1 : Rat) < (draws M r).expect (fun v => (((fill φ s v).flatMap slots).countP (·.2.2 = z) : Nat))

structure Hyp (B : C.QAdv C.TreeSig d Bool) (p c qs b K : Nat) : Prop where
  calls : B.Calls p c
  tree : B.Asks C.isTree qs
  narrow : B.Asks C.isWideTree 0
  few : qs * b * b < 2 ^ 128
  b_lt : b < 2 ^ 128
  K_pos : 1 ≤ K
  ok : ∀ mu δ, C.isWideTree (.tree mu δ) = false → CallOK (tcall C H (mu, δ)) b K

noncomputable def valT (B : C.QAdv C.TreeSig d Bool) (E : C.Ciph) : Rat :=
  runC H (hT C H) Cipher.answer Cipher.answer B E (qinit d) Kb
noncomputable def valG (g : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)) (B : C.QAdv C.TreeSig d Bool) (E : C.Ciph) : Rat :=
  runC H (flat H g) (ans E) (ans E) B () (qinit d) Kb

end Faest.QI.Tr
