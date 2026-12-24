import KeyMoves.Statement.Rings

/-! # Moves of a key on rows: places, committees, keys and strings

This is the table game of proofs/adaptive-moulin-majority-ahead.md. A key is a symbol, which tells how the key was made. All parties may see the symbol, and the adversary may use the
key only if it *knows* it. Each string that is hashed, signed, tagged or used as a label is a `Word`, and its name is its value under a map with no
collision, so names have no fixed length. The adversary may invert this map, so a hash of keys shows their symbols and each signed or tagged word shows whole,
which is more than in proofs/key-moves-by-rows.md. The steps from ML-KEM, ML-DSA-87 and hashes on bytes to this game, with their terms, are no part of the model. -/
namespace KeyMoves
open Finset
variable (T : Sorts)

/-- A place has one KEM key, link key and salt key, so its number also stands for its public keys. Keys of the adversary are keys of named places. -/
abbrev Place := ℕ
/-- A nonce or a salt of a load. An honest place draws its own number with a count that never repeats, and the adversary may list any value, also one
that comes later. -/
abbrev Nonce := Place × ℕ
/-- The setting holds a string and the hash of the profile, here the profile itself. -/
structure Setting where (word : ℕ) (profile : T.Prof) deriving DecidableEq
/-- The description of a committee. A line shows a KEM key and a link key, or it is a filler or malformed (`none`). -/
structure Com where (setting : Setting T) (epoch : ℕ) (lines : List (Option (Place × Place))) deriving DecidableEq
inductive Kind | whole | own | pairs deriving DecidableEq
/-- A number in a run: the side and the index of a line. A set-up has one side, the old one. -/
structure Role where (new : Bool) (index : ℕ) deriving DecidableEq
inductive Invite
  | setup (K : Com T) (kind : Kind) (lines : Finset ℕ)
  | rows (old : Com T) (S : Finset ℕ) (source : T.Name) (new : Com T) (S' : Finset ℕ) (ticket : ℕ)
  deriving DecidableEq
/-- In a task, a sheet or genesis the number `key` of a key generation stands for its `ρ` and `t`. -/
inductive Task
  | setup (K : Com T) (kind : Kind) (L : Finset ℕ)
  | rows (S S' : Finset ℕ) (key : ℕ) (profile : T.Prof)
  deriving DecidableEq

inductive Key
  /-- A string of the adversary. -/
  | own (n : ℕ)
  /-- The public oracle that gives the weights of Verdict. -/
  | common
  /-- The secret of an encapsulation by `p` toward line `j` of `K`. -/
  | kept (p : Place) (K : Com T) (j n : ℕ)
  /-- What `p` decapsulates from a ciphertext for another key. It counts as known. -/
  | stray (p target : Place) (secret : Key)
  | seed (p : Place) (n : ℕ)
  | salts (p : Place)
  | prf (k : Key) (label : T.Name)
  /-- The sum of two halves. -/
  | both (a b : Key)
  deriving DecidableEq
structure Ct where (target : Place) (secret : Key T) deriving DecidableEq
/-- A leaf of round 0, with the hashes of a half and a tag key. -/
structure Leaf where (src dst : Role) (ek : Place) (ct : Ct T) (half tagKey : Key T) deriving DecidableEq
/-- The hash of a cell. An honest one shows its salt's symbol and no cell, and the adversary names the input of its own. -/
inductive Seal | honest (salt : Key T) | named (salt : Key T) (c : Cell T) deriving DecidableEq
/-- Keys under a stream. -/
structure Wrap where (stream : Key T) (keys : List (Key T)) deriving DecidableEq
structure Sheet where
  (rid : T.Name) (old new : Com T) (set : Finset ℕ) (seals : List (ℕ × List (ℕ × Seal T))) (coin : T.B) (rows : List (ℕ × List T.B)) (offset : T.V) (key : ℕ)
  deriving DecidableEq
structure Genesis where (key : ℕ) (profile : T.Prof) (first : Com T) (kid : T.Name) deriving DecidableEq
/-- A request of a repair. It names the line of the asker, and nothing proves its sender. -/
structure Request where (K : Com T) (asker : ℕ) (names : List T.Name) (nonce : Nonce) (ct : Ct T) deriving DecidableEq
/-- An answer: claims by committee, name and key, one ciphertext, and padded cells with their salts. -/
structure Answer where (claims : List (Com T × T.Name × ℕ)) (ct : Option (Ct T)) (cells : List (T.Name × Cell T × Wrap T)) deriving DecidableEq
/-- The request of a padded load. -/
structure Order where (gen : T.Name) (K : Com T) (source su : T.Name) (preparers : List ℕ) (salts : List Nonce) deriving DecidableEq
/-- What a tag in a run covers beside the transcript. -/
inductive Entry | empty | part (w : Wrap T) | seals (x : List (ℕ × Seal T)) | vec (v : T.V) deriving DecidableEq
inductive Tag | accept | loaded | other (n : ℕ) deriving DecidableEq
/-- The uses of a seed, and of a pair key. The numbers stand for the labels of the signer. -/
inductive Use | shift (R : T.Name) | mask (name : T.Name) | blind (name : T.Name) (v : ℕ) | other (n : ℕ) deriving DecidableEq
inductive PairUse | pad (name : T.Name) | verdict (g : T.Name) (v : ℕ) | other (n : ℕ) deriving DecidableEq

inductive Word
  | none
  -- Key runs. The root of a tree is signed leaf by leaf.
  | half (v : Invite T) (nc : Nonce) (i j : Role) (ct : Ct T) | tagKey (v : Invite T) (nc : Nonce) (i j : Role) (ct : Ct T)
  | leaf (v : Invite T) (nc : Nonce) (x : Leaf T) | dispute (v : Invite T) (nc : Nonce) (x : Leaf T)
  | heard (v : Invite T) (list : List (Role × Nonce)) | rid (t : Task T) (heard : T.Name)
  | pair (i j : Role) (rid : T.Name) (ct : Ct T)
  | tag (step : ℕ) (i j : Role) (th : T.Name) (ct : Ct T) (x : Entry T)
  -- Set-ups. An entry holds the root, as the list of its marks, and the print.
  | setup (rid : T.Name) (j l : ℕ) | last (rid : T.Name) (j l : ℕ) | top (rid : T.Name) (W : Finset ℕ) | down (rid : T.Name) (W : Finset ℕ)
  | send (rid : T.Name) (g x : ℕ) | entry (rid : T.Name) (j l : ℕ) (marks : List (Finset ℕ × Key T)) (print : Key T)
  | su (rid : T.Name) (list : List ((ℕ × ℕ) × T.Name)) | claim (K : Com T) (signer : ℕ) (tag : Tag) (body : T.Name)
  -- Rows: the values of a seed, pads, salts, the transcript and the name.
  | coef (a b : ℕ) | low (a : ℕ) | coin (a : ℕ) | deal (rid : T.Name) (i j : Role) (h : ℕ) | coinPad (rid : T.Name) (i j : Role)
  | salt (rid : T.Name) (K : Com T) (u : ℕ)
  | seeds (th : T.Name) (x : List (ℕ × Key T)) | seals (th : T.Name) (x : List (ℕ × List (ℕ × Seal T))) | coins (th : T.Name) (x : List T.B)
  | combs (th : T.Name) (x : List T.B) (rows : List (ℕ × List T.B)) | sheet (s : Sheet T)
  -- Repairs.
  | cellPad (q : Request T) (holder : Place) (R : T.Name) (ct : Ct T) | saltPad (q : Request T) (holder : Place) (R : T.Name) (ct : Ct T)
  | answer (q : Request T) (target : Option Place) (a : Answer T)
  -- The first key, and loads.
  | first (key : ℕ) (su : T.Name) | genesis (G : Genesis T)
  | bare (gen : T.Name) (K : Com T) (R su : T.Name) (shift : T.V) (rest : T.Name) | rest (x : List T.V)
  | order (o : Order T) | chain (name : T.Name) (e : T.V) | weights (g : T.Name) | padded (g : T.Name)
  | seed (su : T.Name) (U : Finset ℕ) (use : Use T) | link (su : T.Name) (j l : ℕ) (use : PairUse T)

/-- A family with its degree and its forest. `second W x` says which maker of the top `W` gives to `x`. -/
structure Layout where
  (family : Finset (Finset ℕ)) (degree : ℕ) (nodes : List (Finset ℕ)) (parent : Finset ℕ → Option (Finset ℕ)) (order : Finset ℕ → List ℕ)
  second : Finset ℕ → ℕ → Bool

/-- What is fixed before the game. -/
structure Design where
  H : Word T → T.Name
  rings : T.Prof → Rings T
  /-- The signer is one for large groups, with no seeds. -/
  large : T.Prof → Bool
  /-- The public rule of a profile. It may be any rule, since each place tests what it gives. -/
  layout : T.Prof → Com T → Kind → Finset ℕ → Layout
  /-- The places that the adversary names. It plays them. -/
  named : Place → Bool
  /-- The setting and the epoch for which a place drew its keys. The first epoch is 0. -/
  home : Place → Setting T × ℕ

variable {T}
/-- The members of a set, rising, and the `n` least of them. -/
def rising (S : Finset ℕ) : List ℕ := (List.range (S.sup id + 1)).filter (· ∈ S)
def least (n : ℕ) (S : Finset ℕ) : Finset ℕ := ((rising S).take n).toFinset
/-- A list with one entry from each member of a set. -/
def listed {X : Type} (S : Finset ℕ) (x : ℕ → X) : List (ℕ × X) := (rising S).map fun j => (j, x j)

namespace Com
variable (D : Design T) (K : Com T)
def N : ℕ := K.lines.length
def threshold : ℕ := K.N - (K.N - 1) / 3
def f : ℕ := (K.threshold - 1) / 2
def all : Finset ℕ := Icc 1 K.N
def line (j : ℕ) : Option (Place × Place) := if j = 0 then none else K.lines[j - 1]?.join
/-- The list is a committee. -/
abbrev Ok : Prop := 4 ≤ K.N ∧ K.N ≤ 128 ∧ 3 * K.f + 1 ≤ K.N ∧ K.N ≤ (D.rings K.setting.profile).room ∧
  ((K.lines.filterMap id).map Prod.fst).Nodup ∧ (D.large K.setting.profile = false → K.N = 3 * K.f + 1 ∧ K.N ≤ 25)
/-- `C_K`: the lines that show a key of a named place or keys of two places. The file proofs/key-moves-by-rows.md also counts a line whose place can no longer take this list.
Here such a line is silent, and a malformed line is a filler, which asks less of premise (B). -/
def bad : Finset ℕ := K.all.filter fun j => ∃ x ∈ K.line j, x.1 ≠ x.2 ∨ D.named x.1 = true
/-- Premise (B) as a rule of the game: an honest place admits no other list. -/
abbrev Admissible : Prop := K.Ok D ∧ #(K.bad D) ≤ K.f
end Com

/-- The adversary can form the key from the keys that were shown, and from the secrets of named places. -/
def knows (D : Design T) (shown : List (Key T)) : Key T → Bool
  | .own _ | .common | .stray .. => true
  | k@(.kept p K j _) => k ∈ shown ∨ D.named p ∨ ∃ x ∈ K.line j, D.named x.1 = true
  | k@(.seed p _) | k@(.salts p) => k ∈ shown ∨ D.named p
  | k@(.prf a _) => k ∈ shown ∨ knows D shown a
  | k@(.both a b) => k ∈ shown ∨ (knows D shown a ∧ knows D shown b)
/-- Decapsulation at `p`. -/
def Ct.open (c : Ct T) (p : Place) : Key T := if c.target = p then c.secret else .stray p c.target c.secret

end KeyMoves
