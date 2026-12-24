import Common.Oracle
/-! # Registration of keys on a chain: the tests of a block, and what an honest identity gets

The tests of registration as functions of the path below a block, for the blocks of one term. An item that its test refuses
is skipped, so each list of blocks is a path, and a chain of valid blocks is the case in which nothing is skipped.
Strings (names, keys, hashes, signatures) are read as numbers. The rule of membership is free: any listing of an
identity with no owner key and any change is taken. Votes, views and finality are not in this file: that the block
which holds the post lies on the path is read from the path. Inputs of the hash and signed fields are tuples, so their
encoding is one to one for free. The bytes of a header and the tests on genesis are left out. -/
namespace Consensus.Frazil.Registration
open Common

abbrev Str := ℕ
/-- A line has two keys, one of each kind. -/
abbrev Kind := Bool
/-- A line of a committee: an identity with its two keys, or a filler. -/
structure Line where
  (id : Str) (keys : Option (Str × Str))
  deriving DecidableEq
/-- The key stands in the line. -/
def Line.Shows (l : Line) (key : Str) : Prop := ∃ k ∈ l.keys, key = k.1 ∨ key = k.2
instance (l : Line) (key : Str) : Decidable (l.Shows key) := by unfold Line.Shows; infer_instance
/-- A post: setting, number and identity, one hash for each kind of key, and the signature of the owner. -/
structure Post where
  (setting number id hash₀ hash₁ sig : Str)
  deriving DecidableEq
def Post.hash (p : Post) : Kind → Str | false => p.hash₀ | true => p.hash₁
structure Showing where
  (id : Str) (kind : Kind) (key : Str)
  deriving DecidableEq
inductive Item
  | listing (id owner : Str) | post (p : Post) | showing (w : Showing) | change (c : Str)
  deriving DecidableEq
abbrev Block := List Item
/-- An input of the hash: setting, number, identity and key. -/
abbrev Input := Str × Str × Str × Str

/-- What genesis fixes. A term has `term` heights (n₅), and the closing height lies `closing` heights (n₆) below the turn.
`verify owner p` tests the signature of a post on its five other fields, under the context string for posts. -/
structure Rules where
  (setting : Str) (term closing : ℕ)
  hash : Input → Str
  verify : (owner : Str) → Post → Bool
  form : Kind → Str → Bool
  apply : (change : Str) → List Str → List Str
  committee : List Line → Bool

/-- What a test reads on the path: the height of the block, height and lists of the newest turn, the number of the term,
all owner keys, and the posts, keys and changes that blocks took in this term, oldest first, each with its height. -/
structure State where
  (height turn number : ℕ) (voters next : List Line)
  owners : List (Str × Str × ℕ)
  posts : List (Post × ℕ)
  taken : List (Showing × ℕ)
  changes : List (Str × ℕ)
  deriving DecidableEq
/-- The open number. -/
def State.opens (s : State) : ℕ := s.number + 2

variable (R : Rules) (s : State)
/-- The hash of setting, open number, identity and key. -/
def mark (id key : Str) : Str := R.hash (R.setting, s.opens, id, key)

/-- The tests of a listing, a post, a showing and a change. -/
def Passes : Item → Prop
  | .listing id _ => ∀ o ∈ s.owners, o.1 ≠ id
  | .post p => p.setting = R.setting ∧ p.number = s.opens ∧ (∀ q ∈ s.posts, q.1.id ≠ p.id) ∧
      ∃ o ∈ s.owners, o.1 = p.id ∧ o.2.2 < s.height ∧ R.verify o.2.1 p
  | .showing w => (∃ p ∈ s.posts, p.1.id = w.id ∧ p.2 < s.height ∧ p.1.hash w.kind = mark R s w.id w.key) ∧
      (∀ t ∈ s.taken, ¬ (t.1.id = w.id ∧ t.1.kind = w.kind) ∧ t.1.key ≠ w.key) ∧ R.form w.kind w.key ∧
      (∀ q ∈ s.posts.takeWhile (·.1.id ≠ w.id), ∀ b, q.1.hash b ≠ mark R s q.1.id w.key) ∧
      ∀ l ∈ s.voters ++ s.next, ¬ l.Shows w.key
  | .change _ => True
instance : (x : Item) → Decidable (Passes R s x)
  | .listing .. | .post _ | .showing _ | .change _ => by unfold Passes; infer_instance
/-- An item that passes counts as listed, posted or taken for those after it. -/
def take (x : Item) : State :=
  if Passes R s x then
    match x with
    | .listing id owner => { s with owners := s.owners ++ [(id, owner, s.height)] }
    | .post p => { s with posts := s.posts ++ [(p, s.height)] }
    | .showing w => { s with taken := s.taken ++ [(w, s.height)] }
    | .change c => { s with changes := s.changes ++ [(c, s.height)] }
  else s

def closingHeight : ℕ := s.turn + R.term - R.closing
/-- The key of this kind that blocks took for the identity up to the closing height. -/
def ripe (id : Str) (b : Kind) : Option Str :=
  (s.taken.find? fun t => t.1.id = id ∧ t.1.kind = b ∧ t.2 ≤ closingHeight R s).map (·.1.key)
/-- Both keys, or else a filler. -/
def line (id : Str) : Line := ⟨id, (ripe R s id false).bind fun k₀ => (ripe R s id true).map fun k₁ => (k₀, k₁)⟩
/-- A change counts only if each newcomer has both keys and the new list is a committee. -/
def change (ids : List Str) (c : Str) : List Str :=
  if (∀ id ∈ R.apply c ids, id ∈ ids ∨ (line R s id).keys.isSome) ∧ R.committee ((R.apply c ids).map (line R s)) then
    R.apply c ids else ids
/-- The next committee that a turn forms: the sitting identities after the changes that count. -/
def formed : List Line :=
  (((s.changes.filter (·.2 ≤ closingHeight R s)).map (·.1)).foldl (change R s) (s.next.map (·.id))).map (line R s)

/-- The state in which the next block has taken the items `a`. -/
def within (a : Block) : State := a.foldl (take R) { s with height := s.height + 1 }
/-- One block. It is a turn if and only if it lies n₅ heights above the turn before, and a turn forms both lists. -/
def block (b : Block) : State :=
  let t := within R s b
  if t.height = t.turn + R.term then
    { t with turn := t.height, number := t.number + 1, voters := t.next, next := formed R t, posts := [], taken := [],
             changes := [] }
  else t
def run (path : List Block) : State := path.foldl (block R) s
/-- The state just above a turn or genesis. Lists and owner keys are free, so any history is covered. -/
def State.Fresh : Prop := s.height = s.turn ∧ s.posts = [] ∧ s.taken = [] ∧ s.changes = []
/-- The item x stands on the path, and its test reads the state t. -/
def Meets (path : List Block) (x : Item) (t : State) : Prop :=
  ∃ below a b above, path = below ++ (a ++ x :: b) :: above ∧ t = within R (run R s below) a

/-! ## What an honest identity gets -/

/-- An identity, its owner key, and the two keys that it draws for the open number. -/
structure Honest where
  (id owner : Str) (key : Kind → Str)
variable (v : Honest) (early late : List Block)
/-- The input that the validator hashes for its key of kind b. -/
def own (b : Kind) : Input := (R.setting, s.opens, v.id, v.key b)
/-- The fields that the owner signs, once for this number. -/
def Signed (p : Post) : Prop :=
  p.setting = R.setting ∧ p.number = s.opens ∧ p.id = v.id ∧ ∀ b, p.hash b = R.hash (own R s v b)

/-- The blocks of one term: `early` were made before the post was final, and `late` after it. The validator shows its keys
only once a block of `early` has taken a post for it. The path lists no other owner key for the identity, and no post on
it is a forgery: one that passes under the owner key, for this setting, number and identity, has the signed fields. -/
structure Path : Prop where
  fresh : s.Fresh
  length : (early ++ late).length ≤ R.term ∧ 0 < R.term
  final : late = [] ∨ ∃ q ∈ (run R s early).posts, q.1.id = v.id
  owner : ∀ o ∈ (run R s (early ++ late)).owners, o.1 = v.id → o.2.1 = v.owner
  unforged : ∀ p, .post p ∈ (early ++ late).flatten → p.setting = R.setting → p.number = s.opens → p.id = v.id →
    R.verify v.owner p → Signed R s v p

/-- The events on keys and calls are off. `all` holds the inputs of all calls of the hash, those of the tests among them,
and `before` those that came before the post was final. A collision counts only if it is with one of the two hashes of
the post, and a new output only on the name of a poster and one of the two keys, against its own early post. The lists of the newest turn count as calls that
hold their keys, since nodes hashed them. Keys
of the two kinds differ (they have different lengths). -/
structure Calls (before all : Set Input) : Prop where
  tested : ∀ p w, .post p ∈ (early ++ late).flatten → .showing w ∈ (early ++ late).flatten →
    (R.setting, s.opens, p.id, w.key) ∈ all
  noCollision : ∀ x ∈ all, ∀ b, R.hash x = R.hash (own R s v b) → x = own R s v b
  formed : (∀ b, R.form b (v.key b)) ∧ v.key false ≠ v.key true
  noMeeting : ∀ p, .post p ∈ early.flatten → ∀ b, ∀ x ∈ all, x = (R.setting, s.opens, p.id, v.key b) → x ∉ before →
    ∀ b', R.hash x ≠ p.hash b'
  unknown : (∀ x ∈ before, ∀ b, x.2.2.2 = v.key b → x = own R s v b) ∧ ∀ l ∈ s.voters ++ s.next, ∀ b, ¬ l.Shows (v.key b)

/-- What the identity gets. Its post passes above the listing of its owner key, and its showing above its post, unless
it is a repeat. At the turn its line holds both keys or is a filler, it holds both if blocks took them up to the closing
height, and no line of another identity holds one of them. (`Apart` says when an identity has one line only.) -/
structure Served (path : List Block) : Prop where
  post : ∀ p t, Meets R s path (.post p) t → Signed R s v p → R.verify v.owner p →
    (∃ o ∈ t.owners, o.1 = v.id ∧ o.2.2 < t.height) → Passes R t (.post p) ∨ ∃ q ∈ t.posts, Signed R s v q.1
  showing : ∀ b t, Meets R s path (.showing ⟨v.id, b, v.key b⟩) t → (∃ q ∈ t.posts, q.1.id = v.id ∧ q.2 < t.height) →
    Passes R t (.showing ⟨v.id, b, v.key b⟩) ∨ ∃ u ∈ t.taken, u.1 = ⟨v.id, b, v.key b⟩
  ownLine : path.length = R.term → ∀ l ∈ (run R s path).next, l.id = v.id →
    (l.keys = none ∨ l.keys = some (v.key false, v.key true)) ∧
    ((∀ b, ∃ t, Meets R s path (.showing ⟨v.id, b, v.key b⟩) t ∧ Passes R t (.showing ⟨v.id, b, v.key b⟩) ∧
      t.height ≤ closingHeight R s) → l.keys = some (v.key false, v.key true))
  others : path.length = R.term → ∀ l ∈ (run R s path).next, l.id ≠ v.id → ∀ b, ¬ l.Shows (v.key b)

/-- **An honest identity is served** on each `Path`, off the events that `Calls` names. -/
def Registers : Prop := ∀ (R : Rules) (s : State) (v : Honest) (early late : List Block) (before all : Set Input),
  Path R s v early late → Calls R s v early late before all → Served R s v (early ++ late)

/-- Sitting identities are distinct, and so are those of each list that counts as a committee, as in the model of lists. -/
def Distinct : Prop := (s.next.map (·.id)).Nodup ∧ ∀ l, R.committee l → (l.map (·.id)).Nodup
/-- **The lists of a turn,** with no premise on hash or signatures. The turn leaves a state as above genesis, one term
further, whose voters are the next committee of the turn before. Distinct identities stay distinct. In the new list the
two keys of a line differ and stand in no line of another identity and in no list of the turn before, and a line with
keys rests on a post of this setting and number for these keys, under a listed owner key. -/
def Apart : Prop := ∀ (R : Rules) (s : State) (path : List Block), s.Fresh → 0 < R.term → path.length = R.term →
  let t := run R s path
  t.Fresh ∧ t.number = s.number + 1 ∧ t.voters = s.next ∧ (Distinct R s → (t.next.map (·.id)).Nodup) ∧
  ∀ l ∈ t.next, ∀ k ∈ l.keys,
    k.1 ≠ k.2 ∧ (∀ l' ∈ t.next, l'.id ≠ l.id → ¬ l'.Shows k.1 ∧ ¬ l'.Shows k.2) ∧
    (∀ l' ∈ s.voters ++ s.next, ¬ l'.Shows k.1 ∧ ¬ l'.Shows k.2) ∧
    ∃ p, .post p ∈ path.flatten ∧ p.setting = R.setting ∧ p.number = s.opens ∧ p.id = l.id ∧
      p.hash₀ = mark R s l.id k.1 ∧ p.hash₁ = mark R s l.id k.2 ∧ ∃ o ∈ t.owners, o.1 = l.id ∧ R.verify o.2.1 p

end Consensus.Frazil.Registration
