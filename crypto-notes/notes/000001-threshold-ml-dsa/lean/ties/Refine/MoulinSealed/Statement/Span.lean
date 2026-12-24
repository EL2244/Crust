import Refine.MoulinSealed.Statement.Party
/-! # One reading for whole runs

A reading serves one list of parties, one code of replies and one purpose. Here the list and the code of a common part follow the hash
that they extend, the code of a private part follows its sum of tags, and the purpose follows the source. So one oracle serves both
sides of the commit point and many sessions, and each step of a process has the value that it has in a local reading. A source that
serves two kinds of session stays outside, since the model's draw does not read the kind. -/
noncomputable section
namespace Refine.MoulinSealed
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Common.Threshold
variable {G : Setup} {α V : Type}

/-- The fields of a reading, where four of them follow the point at hand. -/
structure Whole (G : Setup) where
  (X : Tables) (purpose : Sealed.Source → Bytes) (key : Party G → Bytes) (number : Party G → ℕ) (common : Dig → Broadcast G → Bytes)
  (own : Option Mark → (Bool → Party G → Vals) → (Party G → Sessions.Mac) → Bytes) (listed : Dig → List (Party G)) (rest : (x : Point G) → x.Ans)
namespace Whole
variable (W : Whole G)
/-- The reading at the source s, the hash v and the sum y. -/
def on (s : Sealed.Source) (v : Dig) (y : Option Mark) : Reading G := ⟨W.X, W.purpose s, W.key, W.number, W.common v, W.own y, W.listed v, W.rest⟩
/-- The reading that gives a point its input and its value. -/
def near : Point G → Reading G
  | .draw _ s => W.on s 0 none | .hash (.view v ..) => W.on 0 v none | .hash (.part _ _ y) => W.on 0 0 y | _ => W.on 0 0 none
def oracle : (z : Oracle G) → Oracle.Ans G z | .inl z => W.X.ora z | .inr x => (W.near x).point x
variable (i : Party G) (keys : Party G → Dig) (hedge : Dig)
def asks (x : Want G) : x.Ans := value W.oracle (Want.real i keys hedge x)
def runs (p : Steps G α) : α := value (W.asks i keys hedge) p
/-- The identifier that the first reply gives. -/
def rid (a : Proc G) (nonces : Party G → Dig) : Dig := W.asks i keys hedge (.hash (.rid a.t (Sealed.only a.t.parties nonces)))
/-- The reading in which the process a takes the input x. -/
def atInput (a : Proc G) : Input G V → Reading G
  | .first nonces _ => W.on a.source (W.rid i keys hedge a nonces) none | .reply _ _ _ y _ => W.on a.source a.th y | _ => W.on a.source a.th none
end Whole
variable (W : Whole G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

structure SpanClaim (D : Sealed.Form G V) (l : Sessions.Shares G) : Prop where
  /-- The nonce of a draw is that of each reading at its source. -/
  starts : ∀ s v y, W.asks i keys hedge (.nonce s) = (W.on s v y).asks i keys hedge (.nonce s)
  /-- The first reply is read at the identifier. -/
  begins : ∀ (a : Proc G) nonces list, W.runs i keys hedge (a.begin i D l nonces list) =
    (W.on a.source (W.rid i keys hedge a nonces) none).runs i keys hedge (a.begin i D l nonces list)
  /-- A later reply is read at the present hash and at its sum. -/
  replies : ∀ (a : Proc G) r handed tags y list, W.runs i keys hedge (a.reply i D l r handed tags y list) =
    (W.on a.source a.th y).runs i keys hedge (a.reply i D l r handed tags y list)
  /-- Handed tags and the end are read at each hash. -/
  ends : ∀ (a : Proc G) v y, (∀ marks, W.runs i keys hedge (a.handed i marks) = (W.on a.source v y).runs i keys hedge (a.handed i marks)) ∧
    W.runs i keys hedge (a.stop i) = (W.on a.source v y).runs i keys hedge (a.stop i)
  /-- The same for each input of the game, online phases among them. -/
  takes : ∀ (a : Proc G) armed x, W.runs i keys hedge (a.take i D l armed x) = (W.atInput i keys hedge a x).runs i keys hedge (a.take i D l armed x)
/-- Among parties S with distinct numbers and keys, two points read two inputs, across lists, sessions and purposes. -/
def SpanApart : Prop := ∀ S, Distinct { W.on 0 0 none with listed := S } → (∀ s, (W.purpose s).length = 2) → (∀ v, (W.listed v).length ≤ 256) →
  ∀ x y, Small { W.near x with listed := S } x → Small { W.near y with listed := S } y → (W.near x).input x ≠ none →
    (W.near x).input x = (W.near y).input y → Alike (W.near x) x y
end Refine.MoulinSealed
