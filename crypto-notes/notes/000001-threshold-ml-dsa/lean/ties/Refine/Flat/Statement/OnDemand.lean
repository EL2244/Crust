import Common.Tools.Same
import Refine.Flat.Statement

/-! # The forger on the code, with draws on demand and a parser

The forgers of Bound draw a whole function on byte strings and find frames by choice. Here each input that is no frame gets
a block drawn when it is first asked, and frames are read by a parser. So a forger runs the adversary once, with one parse
and at most one draw of 64 bytes and one of 110 words for each call, then the check and one list decoding. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)
open Aggregate.Reader (wordsOf cut)
open Aggregate.Flat (form error)
open Fips204 (real)

/-- The number that bytes give, lowest first. -/
def number (b : Bytes) : ℕ := Nat.ofDigits 256 (b.map Fin.val)
/-- The six readings of a string as a frame: the name of a list, its keys, the key of a statement, a leaf, a node and a round. -/
def readings (b : Bytes) : List (In × ℕ) :=
  let key (i : Fin 8) : Word := (wordsOf ((b.drop 64).take 64)).getD i 0
  let head := (b.drop 128).take 8
  let ws := wordsOf (b.drop 136)
  let round := wordsOf ((b.drop 136).take (b.length - 140))
  [((none, .keys (none, cut ws)), 0), ((none, .keys (some key, cut ws)), 0), ((none, .round (head.getD 6 0) 0 0 (cut ws)), 0),
    ((some key, .leaf (head.getD 5 0) (.ofNat _ (number (head.take 4))) (cut ws)), 0),
    ((some key, .node ⟨head.getD 5 0, head.getD 4 0, .ofNat _ (number (head.take 4))⟩ (ws.getD · 0) fun i => ws.getD (4 + i) 0), 0),
    ((some key, .round (head.getD 6 0) (.ofNat _ (number ((head.drop 4).take 2))) (round.getD · 0)
      (cut (round.drop (8 + zeros (number (head.take 4)))))), number (b.drop (b.length - 4)))]
/-- The parser gives the first reading whose frame is the string. -/
def parse (x : Slice U8) : Option (In × ℕ) :=
  (readings (bytes x.val)).find? fun z => 8 * z.2 < cells.width z.1 ∧ slice (cells.frame z.1 z.2) = x
/-- **The parser finds each frame.** -/
def Parses : Prop := parse = cells.source

section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Play : Type}
  (read : Play → F.Sub × F.proof.Pf) [Fintype Block]
/-- An adversary on bytes, inside a program with calls Q. Frames, which find reads, are answered by ask. The block at each
input is drawn when the input is first asked, and fills what the frame leaves open. -/
def onDemand {In Q : Type} {R : Q → Type} (Φ : Framing In) (find : Slice U8 → Option (In × ℕ))
    (party : (c : F.Call U) → Prog Q R c.Answer) (ask : In → Prog Q R (ℕ → Word)) (A : OnBytes F U Play)
    (pk : Fin U → Γ.PK) : Prog Q R (F.Sub × F.proof.Pf) :=
  let up {α : Type} (p : Prog Q R α) : Prog (Q ⊕ Slice U8) (Two R fun _ => Block) α := p.via fun c => call (Sum.inl c)
  read <$> aside (fun _ => unif Block) ((A pk).via fun
    | .inl c => up (party c)
    | .inr x => do
      let d : Block ← call (Sum.inr x)
      (find x).elim (pure d) fun z => (Φ.block z · d) <$> up (ask z.1))
end
/-- **Draws on demand change nothing,** for each framing, under each host. This serves the relays of all flat forms. -/
def Drawn : Prop := ∀ (Γ : Scheme) (Place : Type) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D) (U : ℕ) (Play : Type)
  (read : Play → F.Sub × F.proof.Pf) [Fintype (Slice U8)] [Fintype Block] (In Q : Type) (R : Q → Type) (Φ : Framing In)
  (party : (c : F.Call U) → Prog Q R c.Answer) ask A pk,
  (onDemand read Φ Φ.source party ask A pk).Same (relayed read Φ party ask A pk)

/-- The model's adversary with no digest. -/
def lazily [Fintype Block] {b : Fips204.Bound} {U : ℕ} (A : OnBytes (form b) U Play) : (form b).Adversary U := fun pk _ _ =>
  onDemand Play.plain cells parse (fun c => call (Sum.inl c)) (fun c => padded <$> call (Sum.inr c)) A pk
/-- **The bound on the code with no digest, at these forgers.** Each asks for no more signatures than the adversary. -/
def BoundOnDemand : Prop := ∀ b U n [Fintype (Slice U8)] [Fintype Block] (A : OnBytes (form b) U Play),
  (∀ pk, (A pk).Calls (·.isRight) n) →
  let B (u : Fin U) := forger (lazily A).machine (fun _ => ()) (· = u) u
  onBytes (code false) id A ≤ error n + ∑ u, (mldsa65 real b).euf .closed (B u) ∧
    ∀ s, (∀ pk, (A pk).Calls (· matches .inl (.sign ..)) s) → ∀ u pk, (B u pk).Calls (·.isRight) s

end Refine.Flat
