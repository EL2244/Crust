import Common.Laws
import MoulinUnaided.Whole.Pairwise.Prf
/-! # Hash inputs, their encodings, and the PRF on bytes
This module defines the values that Hash reads on the way to a session identifier sid, a digest, or the context of the
derivation of pairwise keys. It also defines the bytes on which the PRF is evaluated. Hash is any fixed function on
encodings. The claim `Coded` assumes that these encodings meet the premise `Ok`, which asks among other things that
they be one to one. Under that premise it bounds the PRF on chains by three terms. The first is the PRF on bytes. The
second is the chance that a search finds a collision of Hash. The third is the chance of reuse. So Hash enters only
through collisions, and the proof never treats Hash as random. The ideal choice here is a one-to-one map, fixed before
the game, that sends each number to the bytes of a committee. Beyond the protocol, the adversary may query the PRF on
inputs outside the setup. Such an input names two parties, any context bytes and two ciphertexts. The claim pays for
this with the chance that, among the adversary's calls, such an input equals an input of the derivation of pairwise
keys. -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
variable {G : Setup} {It : Type}

/-- A task as Hash reads it. It holds the kind, `K`, the hash of the committee, the list `S` of points and an optional
name. For a resharing it also holds the hashes of the new committee and of the key. -/
structure Written where (kind K : ℕ) (roster : Piece) (S : List ℕ) (name : Option Piece) (new : Option (Piece × Piece))
/-- The inputs of Hash on the way to a session identifier, a digest or a context, by label. A key enters with its image as
a value. -/
inductive Hashed
  | roster (x : Common.Bytes) | key (x : Common.Bytes) (image : Piece) | task (t : Written) | rid (t : Written) (nonces : List Piece)
  | view (D : Piece) (x : Common.Bytes) | split (D : Piece) (x : Common.Bytes) (y : Piece) | rest (x : Common.Bytes)
  | wave (D : Piece) (attempts : List ℕ) (m : Common.Bytes)
/-- The common part of a reply. It is a value before the final check, a value after it, or the empty part that answers the
echo of the final check. The empty part answers the echo "handed" only in the layer without the CRS seed. -/
abbrev Part (G : Setup) (It : Type) := Common G ⊕ Option It

/-- A task with its committees given as values of `β`. For a resharing it also holds the new committee and the key's bytes
with its image, in place of their hashes. -/
structure Named (β : Type) where (kind K : ℕ) (roster : β) (S : List ℕ) (name : Option Piece) (new : Option (β × Common.Bytes × Piece))
/-- What turns one digest into the next. It is a view of a part, a split of a part with a further value `y`, or the start
of a signing request with its attempts and message `m`. -/
inductive Link (G : Setup) (It : Type) | view (x : Part G It) | split (x : Part G It) (y : Piece) | wave (attempts : List ℕ) (m : Common.Bytes)
/-- A session identifier sid before hashing. It holds a task with committees by number and a list of nonces. -/
abbrev Sid := Named ℕ × List Piece
/-- A digest before hashing. It holds its session identifier and its links, newest link first. -/
abbrev Chain (G : Setup) (It : Type) := Sid × List (Link G It)
/-- The context of the derivation of pairwise keys: a committee, or the task of a resharing. -/
abbrev Context (β : Type) := β ⊕ Named β
variable (G It) (Pad Share Long : Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
/-- The kinds of values in which session identifiers, digests and contexts stay before hashing. The `x` of an echo is a
list of numbers. -/
abbrev chained : Kinds := { Sid := Sid, D := Chain G It, X := List ℕ, L := Context ℕ, Pad := Pad, Share := Share, Long := Long }
/-- The kinds of values in which session identifiers, digests and contexts are replaced by their hashes. -/
abbrev hashed : Kinds := { Sid := Piece, D := Piece, X := List ℕ, L := Piece, Pad := Pad, Share := Share, Long := Long }
/-- Hash and the bytes of its inputs. `input` encodes a hashed value, `fore` writes a part on the chain below it, and
`rest` writes a part by the task and the number of parts below it. `parts` writes a PRF input under the context that
fixes how parties are written, `roster` gives the bytes of the committee that a number names, and `out` reads an input outside the
setup. -/
structure Codes where
  (hash : Common.Bytes → Piece) (input : Hashed → Common.Bytes) (fore : Chain G It → Part G It → Common.Bytes)
  (rest : Named ℕ → ℕ → Part G It → Common.Bytes)
  (parts : Context Common.Bytes → Input G (hashed Pad Share Long) → Common.Bytes) (roster : ℕ → Common.Bytes) (out : Common.Bytes → Party G × Party G × Context Common.Bytes × Common.Bytes × Common.Bytes)
variable {G It Pad Share Long} (A : Codes G It Pad Share Long)
def Context.rosters : Context Common.Bytes → List Common.Bytes | .inl x => [x] | .inr t => t.roster :: (t.new.map (·.1)).toList
/-- The context, digest or session identifier that a hashed input holds. An input outside the setup holds 0. -/
def mark : Input G (hashed Pad Share Long) → Piece
  | .pair _ _ c _ => c | .outside _ => 0 | .echo e => e.d | .encryption r .. | .pad r | .share r => r | .request _ d => d
/-- Under each label, `parts` is one to one at each context. Equal bytes at any two contexts fix the same mark. -/
def Codes.Parted : Prop := ∀ c c' x y, x.label = y.label → A.parts c x = A.parts c' y → mark x = mark y ∧ (c = c' → x = y)
/-- The premise on encodings. `input` is one to one, `fore D` is one to one for each chain `D`, `parts` is parted, and
`roster` and `out` are one to one. It asks nothing of `rest`. -/
def Codes.Ok : Prop := A.input.Injective ∧ (∀ D, (A.fore D).Injective) ∧ A.Parted ∧ A.roster.Injective ∧ A.out.Injective
/-- The hash of the encoding of `x`. -/
def Codes.of (x : Hashed) : Piece := A.hash (A.input x)
/-- The task `t` as Hash reads it, with its committees and key replaced by their hashes. -/
def Codes.written (t : Named Common.Bytes) : Written :=
  ⟨t.kind, t.K, A.of (.roster t.roster), t.S, t.name, t.new.map fun y => (A.of (.roster y.1), A.of (.key y.2.1 y.2.2))⟩
/-- The values hashed to write a task. They are its committee and, for a resharing, the new committee and the key. -/
def Named.inputs (t : Named Common.Bytes) : List Hashed := .roster t.roster :: t.new.elim [] fun y => [.roster y.1, .key y.2.1 y.2.2]
/-- The task `t` with each committee number replaced by the bytes that it names. -/
def Codes.bytes (t : Named ℕ) : Named Common.Bytes := ⟨t.kind, t.K, A.roster t.roster, t.S, t.name, t.new.map (Prod.map A.roster id)⟩
/-- The input whose hash is the session identifier of `r`. -/
def Codes.sid (r : Sid) : Hashed := .rid (A.written (A.bytes r.1)) r.2
/-- The input that hashes a link after the chain `C`, whose digest is `D`. -/
def Codes.step (C : Chain G It) (D : Piece) : Link G It → Hashed
  | .view x => .view D (A.fore C x) | .split x y => .split D (A.fore C x) y | .wave ts m => .wave D ts m
/-- The input whose hash is the digest of the chain. With no links, it is the input of the session identifier. -/
def Codes.top (r : Sid) : List (Link G It) → Hashed | [] => A.sid r | x :: l => A.step (r, l) (A.of (top r l)) x
/-- The digest of the chain `D`. -/
def Codes.digest (D : Chain G It) : Piece := A.of (A.top D.1 D.2)
/-- Every value hashed along the chain, down to the session identifier and the committees and key of its task. -/
def Codes.inputs (r : Sid) : List (Link G It) → List Hashed
  | [] => A.sid r :: (A.bytes r.1).inputs | x :: l => A.top r (x :: l) :: inputs r l
/-- The Hash input for a context: the committee, or the written task. -/
def Codes.context : Context Common.Bytes → Hashed | .inl x => .roster x | .inr t => .task (A.written t)
/-- Every value hashed for the context `c`. -/
def Codes.contextual (c : Context Common.Bytes) : List Hashed := A.context c :: c.elim (fun _ => []) Named.inputs

/-- The inputs of the store, with session identifiers, digests and contexts before hashing. -/
abbrev In (_ : Codes G It Pad Share Long) := Input G (chained G It Pad Share Long)
/-- The input of the derivation of pairwise keys for parties `i` and `j` under the context `c` with ciphertexts `ct`. It
comes with the values hashed for it. -/
def Codes.pair (i j : Party G) (c : Context Common.Bytes) (ct : Common.Bytes × Common.Bytes) : Input G (hashed Pad Share Long) × List Hashed :=
  (.pair i j (A.of (A.context c)) ct, A.contextual c)
/-- The input `x` with its values hashed, together with the values hashed for it. An input outside the setup becomes the
pairwise-key input that `out` reads from its bytes. -/
def Codes.hashes (x : In A) : Input G (hashed Pad Share Long) × List Hashed := match x with
  | Input.pair i j c ct => A.pair i j (Sum.map A.roster A.bytes c) ct
  | Input.outside y => A.pair (A.out y).1 (A.out y).2.1 (A.out y).2.2.1 (A.out y).2.2.2
  | Input.echo e => (.echo ⟨e.name, e.i, e.j, A.digest e.d, e.x⟩, A.inputs e.d.1 e.d.2)
  | Input.encryption r i j => (.encryption (A.of (A.sid r)) i j, A.inputs r [])
  | Input.pad r => (.pad (A.of (A.sid r)), A.inputs r [])
  | Input.share r => (.share (A.of (A.sid r)), A.inputs r [])
  | Input.request n d => (.request n (A.digest d), A.inputs d.1 d.2)
/-- The context under which `x` is written. It is the context of the derivation of pairwise keys, or else the task of the
run. -/
def Codes.under (x : In A) : Context Common.Bytes := match x with
  | Input.pair _ _ c _ => Sum.map A.roster A.bytes c | Input.outside y => (A.out y).2.2.1 | Input.echo e => .inr (A.bytes e.d.1.1)
  | Input.encryption r .. | Input.pad r | Input.share r => .inr (A.bytes r.1) | Input.request _ d => .inr (A.bytes d.1.1)
/-- The bytes that the PRF reads for `x`. -/
def Codes.code (x : In A) : Common.Bytes := A.parts (A.under x) (A.hashes x).1
/-- The type of the PRF output under the label of `y`. -/
abbrev Read (y : Label × Common.Bytes) : Type := y.1.Val (hashed Pad Share Long)
instance (y : Label × Common.Bytes) : Fintype (Read (Pad := Pad) (Share := Share) (Long := Long) y) := inferInstanceAs (Fintype (y.1.Val _))
instance (y : Label × Common.Bytes) : Nonempty (Read (Pad := Pad) (Share := Share) (Long := Long) y) := inferInstanceAs (Nonempty (y.1.Val _))
theorem read_eq (l : Label) (y : Common.Bytes) : Read (Pad := Pad) (Share := Share) (Long := Long) (l, y) = l.Val (chained G It Pad Share Long) := by
  cases l <;> rfl
variable (f : Block → (y : Label × Common.Bytes) → Read (Pad := Pad) (Share := Share) (Long := Long) y)
/-- The PRF on chains. It evaluates `f` on the label and on the bytes that `code` writes for each input of the store. -/
def Codes.through : Prf G (chained G It Pad Share Long) := fun k x => cast (read_eq _ _) (f k (x.label, A.code x))
/-- The first pair of unequal encodings in the list `l` that have equal hashes, if one exists. -/
def Codes.found (l : List Hashed) : Option (Common.Bytes × Common.Bytes) :=
  (l.map A.input ×ˢ l.map A.input).find? fun p => p.1 ≠ p.2 ∧ A.hash p.1 = A.hash p.2
/-- `y` holds two unequal strings with the same hash. -/
def Codes.Collides (y : Option (Common.Bytes × Common.Bytes)) : Prop := ∃ p ∈ y, p.1 ≠ p.2 ∧ A.hash p.1 = A.hash p.2
variable {ι : Type}
/-- The type of the answer to a call written in bytes. -/
abbrev Reads (ι : Type) (y : ι × Label × Common.Bytes) : Type := Read (Pad := Pad) (Share := Share) (Long := Long) y.2
/-- A call of the solver, with its input written in bytes. -/
def Codes.ask (y : ι × In A) : Common.Prog (ι × Label × Common.Bytes) (Reads (Pad := Pad) (Share := Share) (Long := Long) ι) y.2.Val :=
  .ask (y.1, y.2.label, A.code y.2) fun v => .ret (cast (read_eq _ _) v)
def Codes.Reused (l : List (In A)) : Prop := ∃ i j c ct y,
  Input.pair i j c ct ∈ l ∧ Input.outside y ∈ l ∧ A.out y = (i, j, Sum.map A.roster A.bytes c, ct)

end MoulinUnaided.Whole.DigestLayer
