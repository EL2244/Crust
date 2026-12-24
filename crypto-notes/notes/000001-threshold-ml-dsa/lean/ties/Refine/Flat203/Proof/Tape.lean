import Refine.Flat.Proof.Listing
import Aggregate.Flat3.Statement.Transcript
/-! # The transcript whose nonces are proof words, as the code runs it -/
noncomputable section
namespace Refine.Flat203
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat

variable [F : Frame]
/-- The transcript, the place of the next word to draw from the last value, and the words not read yet. -/
structure St where
  link : Link
  read : ℕ
  rest : List Word
/-- Words were absorbed since the last call, or no call was made yet. -/
def St.fresh (s : St) : Prop := s.link.msg ≠ [] ∨ s.link.past = none
omit F in
/-- Word i of a value, and zero past its end. -/
def valAt (u : Val) (i : ℕ) : Word := if h : i < 216 then u ⟨i, h⟩ else 0

def hint (n : ℕ) : Soft St (List Word) := fun s =>
  if n ≤ s.rest.length then some (s.rest.take n, { s with rest := s.rest.drop n }, False) else none
def absorb (w : List Word) : Soft St Unit := fun s => some ((), { s with link.msg := s.link.msg ++ w }, False)
def words (n : ℕ) : Soft St (List Word) := do let w ← hint n; absorb w; pure w
variable (g : Cell Srt → Val)
/-- The next drawn word. The first one after new words ends the open round. -/
def word : Soft St Word := fun s =>
  if s.fresh then let u := g s.link.next.last; some (valAt u 8, { s with link := s.link.closed u, read := 9 }, False)
  else if s.read < 216 then some (valAt s.link.val s.read, { s with read := s.read + 1 }, False) else none
def bare : ℕ → Soft St (List Word)
  | 0 => pure []
  | n + 1 => do let l ← bare n; let w ← word g; pure (l ++ [w])
def grind (b : ℕ) : Soft St Unit :=
  if b = 0 then pure () else do let _ ← words 1; let w ← word g; Soft.need (passes b w)

/-- Elements have d words, which el reads, and no draw owes a nonce. -/
def tapeWhole {L : Type} (d : ℕ) (el : (ℕ → Word) → L) : Tape St L where
  small := d
  whole := d
  el := el
  big := el
  words := words
  hint := hint
  absorb := absorb
  bare := bare g
  coin := bare g
  grind := grind g
  grindSub _ := pure ()
  drawMap := pure id

end Refine.Flat203
