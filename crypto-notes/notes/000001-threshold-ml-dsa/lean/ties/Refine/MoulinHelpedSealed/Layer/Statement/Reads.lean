import Refine.MoulinHelped.Statement.Values
import Rust.MoulinMajoritySealed.Funs
import Refine.MoulinHelpedSealed.Layer.Statement.Model
/-! # How the code reads the points of the model

The model names one kind of point for each label. A table of Hash, G and Prf gives each point that the layer uses its value, on
the bytes that the code hashes. The model leaves the bytes of inner replies open, so a reading may code them in any way. -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The value of a program at fixed answers. -/
def value {Q : Type} {A : Q → Type} (answer : (q : Q) → A q) : Prog Q A α → α
  | .ret a => a
  | .draw p k => value answer (k p.support_nonempty.some)
  | .ask q k => value answer (k (answer q))
/-- The first n bytes of a stream. -/
def first (n : ℕ) (s : MoulinHelped.Stream) : Fin n → Fin 256 := fun k => nth s k
def markLabel : Label → String | .view => "view tag" | .failed => "failed tag"
def coverLabel : Label → String | .view => "view stream" | .failed => "failed stream"
/-- The tables, the two bytes of the purpose of a draw, each party's encapsulation key and number, the bytes of a common and of a
private part, the parties whose hashes a reply lists, and the values at the points of the inner steps. -/
structure Reading (G : Setup) where
  (X : Tables) (purpose : Bytes) (key : Party G → Bytes) (number : Party G → ℕ) (common : Broadcast G → Bytes)
  (own : (Bool → Party G → Vals) → (Party G → Sessions.Mac) → Bytes) (listed : List (Party G)) (rest : (x : Point G) → x.Ans)
namespace Reading
variable (R : Reading G)
def num (j : Party G) : Bytes := le 2 (R.number j)
/-- The input of Hash, G or Prf that a point of the layer reads. -/
def input : Point G → Option Fun
  | .draw hedge s => some (.prf (List.ofFn hedge) (label "sealed draw") (encode [R.purpose, le 8 s.1, List.ofFn s.2]))
  | .nonce dr i p => some (.prf (List.ofFn dr) (label "sealed nonce") (encode [R.key i, le 8 p]))
  | .secret dr i p => some (.prf (List.ofFn dr) (label "sealed secret") (encode [R.key i, le 8 p]))
  | .seeds sv th i => some (.prf (List.ofFn sv) (label "sealed seed") (encode [List.ofFn th, R.num i]))
  | .keyed k (.mark l a b v) => some (.prf (List.ofFn k) (label (markLabel l)) (encode [R.num a, R.num b, List.ofFn v]))
  | .markHash v a b y => some (.g (label "sealed tag hash") (encode [List.ofFn v, R.num a, R.num b, List.ofFn y]))
  | .cover l sum v i => some (.g (label (coverLabel l)) (encode [List.ofFn sum, List.ofFn v, R.num i]))
  | .hash (.part handed tags sum) => some (.g (label "private") (encode [R.own handed tags ++ sum.elim [] List.ofFn]))
  | .hash (.view th r list) => some (.hash (encode [label "view", List.ofFn th, R.common r, R.listed.flatMap fun j => List.ofFn (list j)]))
  | _ => none
/-- The bytes that the tables give at an input. -/
def bytesAt : Option Fun → ℕ → Fin 256
  | some (.hash y) => nth (R.X.call (.hash y)) | some (.g s y) => nth (R.X.call (.g s y))
  | some (.prf k s y) => nth (R.X.call (.prf k s y)) | none => 0
/-- A point of the layer takes the first bytes at its input, and seed c the c-th block of 64. -/
def point : (x : Point G) → x.Ans
  | x@(.draw ..) | x@(.nonce ..) | x@(.secret ..) | x@(.markHash ..) | x@(.hash (.part ..)) | x@(.hash (.view ..)) => fun k => R.bytesAt (R.input x) k
  | x@(.keyed _ (.mark ..)) => fun k => R.bytesAt (R.input x) k
  | x@(.cover ..) => fun k => R.bytesAt (R.input x) k
  | x@(.seeds ..) => fun c k => R.bytesAt (R.input x) (64 * c + k)
  | x => R.rest x
def oracle : (z : Oracle G) → Oracle.Ans G z | .inl z => R.X.ora z | .inr x => R.point x
variable (i : Party G) (keys : Party G → Dig) (hedge : Dig)
/-- What party i gets when it asks its keys, and the value of its steps. -/
def asks (x : Want G) : x.Ans := value R.oracle (Want.real i keys hedge x)
def runs (p : Steps G α) : α := value (R.asks i keys hedge) p
/-- The sum of the view tags that party i expects from the parties s on the hash v. -/
def due (v : Dig) (s : Finset (Party G)) : Mark := total ((others s i).map fun j => R.point (.keyed (keys j) (.mark .view j i v)))
end Reading

/-- The bytes of a sealed message. -/
def closedBytes (z : Closed) : Bytes := z.1.flatMap List.ofFn ++ z.2.1.flatMap List.ofFn ++ z.2.2
/-- The channel ch is that of party i among the old parties and then the new ones, in rising order, under its pair keys. -/
structure Seated (R : Reading G) (ch : channel.Channel) (olds news : List (Party G)) (i : Party G) (keys : Party G → Dig) : Prop where
  rising : (olds ++ news).Pairwise (· < ·)
  few : (olds ++ news).length ≤ 256
  old : nats ch.group.old.val = olds.map G.point
  new : ch.group.new.val = news.length ∧ nats ch.group.joining.val = news.map G.point
  number : (∀ j ∈ olds, R.number j = G.point j) ∧ ∀ j ∈ news, R.number j = G.point j + 128
  me : (olds ++ news)[ch.me.val]? = some i
  keys : bytes (show alloc.vec.Vec U8 from ch.pair_keys).val = (olds ++ news).flatMap fun j => List.ofFn (keys j)
/-- The parties that tag the message of the channel's round. The old parties of a resharing leave after round 6. -/
def tagging (ch : channel.Channel) (olds news : List (Party G)) : Finset (Party G) :=
  if ch.group.kind = .Reshare ∧ 7 ≤ ch.round.val then news.toFinset else (olds ++ news).toFinset
/-- The layer is on, and waits for this sum of tags or for none. -/
def Waits (y : sealed.party.Layer) (due : Option Mark) : Prop :=
  y.on = true ∧ bytes (show alloc.vec.Vec U8 from y.due).val = due.elim [] List.ofFn
/-- The bytes y are an inner reply, whose private part codes handed and tags, then a sum of tags or none, then a hash for each party. -/
structure Wrapped (R : Reading G) (y inner : Bytes) (handed : Bool → Party G → Vals) (tags : Party G → Sessions.Mac) (sum : Option Mark)
    (list : Party G → Dig) : Prop where
  whole : y = inner ++ sum.elim [] List.ofFn ++ R.listed.flatMap fun j => List.ofFn (list j)
  own : (unframe inner).2 = R.own handed tags
/-- A source holds a seed, the hedge and a period. -/
def SourceIs (x : sealed.Source) (hedge : Dig) (s : HelpedLayer.Source) : Prop :=
  bytes (show alloc.vec.Vec U8 from x.hedge).val = List.ofFn hedge ∧ bytes (show alloc.vec.Vec U8 from x.seed).val = List.ofFn s.2 ∧ x.period.val = s.1
def digest (a : Array U8 64#usize) : Dig := Rust.fixed 64 a.val
end Refine.HelpedLayer
