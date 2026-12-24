import MoulinMajority.Sealed.Adaptive.Moves.Witness
import MoulinMajority.Proof.ByteFacts
import Common.Hops.Proof.Eval
/-! # The plan of the run that makes a key and moves it -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-! ## The two tasks, and the values that a reply carries -/
def Kind (t : Task G) : Prop := t = born G ∨ ∃ key : KeyInfo, key.committee = 0 ∧ t = handed G key
/-- The number of the reply on which the parties store. One more reply ends the run. -/
def lastOf : Task G → ℕ | .keygen _ => 27 | _ => 6
section
variable (t : Task G) (F : List (Field G)) (b : Party G → Message G)
def listedBy (j : Party G) : Option (Field G) := F.find? fun f => (f matches .list _ ∨ f matches .echo ..) ∧ j ∈ f.senders t
def sumOf : Vals := (F.findSome? fun | .sum s f => some (cut (MoulinMajority.Form.span f) (∑ j ∈ s.toFinset, (b j).sum)) | _ => none).getD 0
def listOf (j : Party G) : Vals := (listedBy t F j).elim 0 fun f => cut (MoulinMajority.Form.span (f.entry t j)) ((b j).entry j)
def handOf (i : Party G) (e : Bool) (j : Party G) : Vals := if j = i then (b i).entry i else
  (F.find? fun f => j ∈ f.sources t i ∧ (f matches .batched .. ∨ f = .deal e)).elim 0 fun f =>
    cut (MoulinMajority.Form.span (f.piece t).1) (if f = .deal e then (b j).deal e i else (b j).entry i)
end
section
variable (t : Task G) (d : ℕ) (b : Party G → Message G) (τ : Party G → Party G → Mac)
/-- The common part r carries the messages b that follow d replies. -/
def Carries (r : Broadcast G) : Prop := r.sum = sumOf (fieldsAt t d) b ∧ r.list = listOf t (fieldsAt t d) b ∧ r.audited = ∅ ∧ r.request = ([], [])
/-- The senders of tags on entries. -/
def echoAt : Finset (Party G) := ((fieldsAt t d).find? fun f => f matches .echo .. ∨ f matches .batched ..).elim ∅ fun f => (f.senders t).toFinset
/-- The entry of j that party i tests. -/
def entryOf (i j : Party G) : Vals := if (fieldsAt t d).any (· matches .batched ..) then handOf t (fieldsAt t d) b i false j else listOf t (fieldsAt t d) b j
/-- In a batched opening the entries are the symbols of a codeword. -/
def Coded : Prop := ∀ name x, .batched name x ∈ fieldsAt t d → ∀ j ∈ t.parties, ∀ i ∈ t.parties,
  (b j).entry i = codeword t.f (cut (MoulinMajority.Form.span [x]) (b j).toCoordinator) (G.point i)
def commonOf : Bytes := (fieldsAt t d).flatMap fun f => match f with
  | .sum s x => pack x (∑ j ∈ s.toFinset, (b j).sum)
  | .list _ | .echo .. => (f.senders t).flatMap fun j => pack (f.entry t j) ((b j).entry j)
  | _ => []
/-- The private part of i, where τ j i is the tag of j for i. -/
def privateOf (i : Party G) : Bytes := (fieldsAt t d).flatMap fun f => (f.sources t i).flatMap fun j => match f with
  | .deal e => pack (dealForm t e) ((b j).deal e i)
  | .echo .. => List.ofFn (τ j i)
  | .batched .. => pack (f.piece t).1 ((b j).entry i) ++ List.ofFn (τ j i)
  | _ => []
end

/-! ## The inner course of a run -/
/-- The tags τ pass the tests of party j on the messages b. -/
def Passes (n : (x : Need G) → x.Ans) (t : Task G) (d : ℕ) (b : Party G → Message G) (j : Party G) (τ : Party G → Mac) : Prop :=
  ∀ i ∈ (echoAt t d).erase j, ∀ late past, n (.check t i late past (entryOf t d b j i) (τ i)) = true
/-- On the streams A and the shares v, the parties send the messages b d after d replies, hold memories that meet P d, and store the shares u under key on the last reply but one. -/
structure Course (t : Task G) (rid : Dig) (g : (z : Ora) → z.Ans) (A : Table G) (v : Party G → Vals) (key : KeyInfo) (u : Party G → Vals)
    (b : ℕ → Party G → Message G) (P : ℕ → Party G → Memory G → Prop) : Prop where
  first : ∀ j ∈ everyone t, ∀ n : (x : Need G) → x.Ans, (∀ i out, n (.stream t i out) = if out then A j i else A i j) →
    ∃ y m, eval n (dealt j t) = ((.sent (b 1 j), y), m) ∧ P 1 j m
  shows : ∀ d j m, P d j m → m.batch.isSome ∧ (∀ p : Proc G, p.memory = m → p.waits) ∧ lastEntry j m = (b d j).entry j ∧ (faceOf m 0).task = t ∧
    (faceOf m 0).past.length = d ∧ (∀ r ∈ (faceOf m 0).past, r.request.1 = []) ∧ (faceOf m 0).echo = echoAt t d
  step : ∀ d, 1 ≤ d → d < lastOf t → ∀ j ∈ tagging t (d + 1), ∀ m, P d j m → ∀ n : (x : Need G) → x.Ans, (∀ z, n (.ora z) = g z) → ∀ r τ, Carries t d (b d) r → Passes n t d (b d) j τ →
    ∃ y m', eval n (replied j t m (v j) rid 0 r (handOf t (fieldsAt t d) (b d) j) τ) = ((.sent (b (d + 1) j), y), m', if d + 1 = lastOf t then some (key, u j) else none) ∧ P (d + 1) j m'
  ends : ∀ j ∈ tagging t (lastOf t + 1), ∀ m, P (lastOf t) j m → ∀ n : (x : Need G) → x.Ans, (∀ z, n (.ora z) = g z) → ∀ r τ, Carries t (lastOf t) (b (lastOf t)) r →
    Passes n t (lastOf t) (b (lastOf t)) j τ → ∃ y m' z, eval n (replied j t m (v j) rid 0 r (handOf t (fieldsAt t (lastOf t)) (b (lastOf t)) j) τ) = ((.quiet, y), m', z) ∧ confirmed m' = .octets [1]
  tagged : ∀ d, 1 ≤ d → d ≤ lastOf t → ∀ j ∈ echoAt t d, ∀ i ∈ tagging t (d + 1), i ≠ j → entryOf t d (b d) i j = (b d j).entry i
  coded : ∀ d, Coded t d (b d)
/-- The tables agree on what the members of committee 0 read of each other in bytes. -/
def Alike (A A' : Table G) : Prop := ∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, (∀ e, A' i j (.point e) = A i j (.point e) ∧ A' i j (.deal e) = A i j (.deal e)) ∧
  A' i j .rounding = A i j .rounding ∧ A' i j .online = A i j .online ∧ ∀ f n, (A' i j (.opening f) n).1 = (A i j (.opening f) n).1

/-! ## The answers to a machine at a table -/
variable (T : Site) (K : MoulinMajority.Kem) (o : Tables G) (i : Party G)
/-- The values of the points under the keys pk. -/
def pointAt (pk : Party G → Bytes) (z : Oracle G) : Oracle.Ans G z := eval o (T.oracle pk (eval o (T.cohorts pk)) z)
def realAt (b : Purse G) : (z : Oracle G ⊕ Kem G) → Two (Oracle.Ans G) Kem.Ans z
  | .inl z => pointAt T o b.pk z
  | .inr (.encaps j m) => (encaps (gear K G) (b.pk j) m).1
  | .inr (.secret j c) => if j = i then decaps (gear K G) b.seed c else (b.made.lookup (j, c)).getD 0
def answers (s : Store G) (x : Wish G) : x.Ans := eval (realAt T K o i s.2) (x.real i s.1.1 s.1.2)
def stepAt (s : Machine G) (x : Command (types G Unit) ⊕ Bid) : Said G × Machine G := eval o (machine T K i s x)
/-- The hashes that each machine reads. -/
structure Hashes (a : (x : Wish G) → x.Ans) : Prop where
  ora : ∀ κ z, a (.old κ (.ora z)) = o (.inl z)
  part : ∀ κ u v w, w.bytes.length < 2 ^ 64 → a (.old κ (.hash (.part u v w))) = lead o 64 (xofIn "private" [w.bytes])
  cts : ∀ c, c.bytes.length < 2 ^ 64 → a (.cts c) = lead o 64 (xofIn "private" [c.bytes])
  view : ∀ κ th r l, l.common.length < 2 ^ 64 → l.row.length ≤ 256 → a (.old κ (.hash (.view th r l))) = lead o 64 (hashIn "view" [List.ofFn th, l.common, l.row.flatMap List.ofFn])
  rid : ∀ κ t u, u.parts.length ≤ 9 → (∀ y ∈ u.parts, y.length ≤ 300) → u.parts.getLast? = some (text "sealed") → u.row.length ≤ 256 →
    a (.old κ (.hash (.rid t u))) = lead o 64 (hashIn "rid" (u.parts ++ u.row.map List.ofFn))
/-- What machine i reads under the names κ in the run on t: the streams A, the tags on entries and the view tags, from one party to another. -/
structure Hears (t : Task G) (rid : Dig) (A : Table G) (mac : Party G → Party G → Dig → Tagged → Mac) (mark : Party G → Party G → Dig → Mark) (κ : Ring G)
    (a : (x : Wish G) → x.Ans) : Prop where
  tag : ∀ j ∈ (everyone t).erase i, ∀ v e, a (.old κ (.tag j v e)) = mac i j v e
  check : ∀ j ∈ (everyone t).erase i, ∀ v e y, a (.old κ (.check j v e y)) = decide (y = mac j i v e)
  close : ∀ v s last m, s ⊆ everyone t → ∃ hs : List Dig, hs.length = (if last then #(s.erase i) else 0) ∧ a (.old κ (.close .view v s last m)) = ((others s i).map (mark i · v), hs,
    under (o (.inr (.inl (xofIn "view stream" [List.ofFn (total ((others s i).map (mark · i v))), List.ofFn v, le 2 (number t.receivers i)])))) (List.replicate 48 0 ++ m))
  due : ∀ v s y, s ⊆ everyone t → a (.old κ (.due v s y)) = decide (y = total ((others s i).map (mark · i v)))
  flow : ∀ j out, a (.flow j (κ j) rid out κ.new) = if out then A i j else A j i
  wide : ∀ s th, a (.wide s th) = (0 : Vals)

/-! ## Stores and names in the two runs -/
variable (S : Party G × Party G → Dig) (h x : Party G → Dig) (t : Task G) (y : List Bytes)
/-- The store after the start of a run on t. -/
def started (s : Store G) : Store G :=
  (s.1, { s.2 with made := s.2.made ++ (placed t (mates i t)).map fun j => ((j, (capsule K t o h x y i j).1), (capsule K t o h x y i j).2) })
/-- The names after the first reply, from the names κ before it. -/
def ringAfter (κ : Ring G) : Ring G := ⟨fun j => if j ∈ mates i t then some (nameOf K t o h x y i j) else κ j, κ.new⟩
/-- The names that a party stores with a share in committee ρ. -/
def ringKept (ρ : ℕ) (κ : Ring G) : Ring G := ⟨fun j => if j ∈ G.members ρ then κ j else none, ∅⟩
abbrev partsOne : List Bytes := bornParts G (hashAt T K o x 0)
def storeZero : Store G := ((fun j => S (pairOf i j), h i), { seed := x i, pk := keysOf K x })
def storeOne : Store G := if i ∈ G.members 0 then started K o i h x (born G) (partsOne T K o x) (storeZero K i S h x) else storeZero K i S h x
def ringOne : Ring G := ringAfter K o i h x (born G) (partsOne T K o x) ⟨fun _ => none, ∅⟩
variable (key : KeyInfo)
def storeTwo : Store G := if i ∈ everyone (handed G key) then started K o i h x (handed G key) y (storeOne T K o i S h x) else storeOne T K o i S h x
/-- The names that a party brings to the resharing. -/
def ringBrought : Ring G := ⟨if i ∈ G.members 0 then (ringKept 0 (ringOne T K o i h x)).of else fun _ => none, G.members 1⟩
def ringTwo : Ring G := ringAfter K o i h x (handed G key) y (ringBrought T K o i h x)
/-- The parts y name the task t at the table: those of the key generation, or of the resharing under a name of 64 bytes. -/
inductive Parts : Task G → List Bytes → Bytes → Prop
  | one : Parts (born G) (partsOne T K o x) []
  | two (key name w) : key.committee = 0 → name.length = 64 → fixed o (keyHash key) = .pure w →
      Parts (handed G key) (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w) name
/-- The nonce of a start. -/
def nonceOf (s : Store G) : Dig := answers T K o i s (.old ⟨fun _ => none, ∅⟩ (.nonce (2 ^ 64 * ((y.getD 1 []).headD 0).val + 2 ^ 72 * (if i ∈ t.receivers then 1 else 0), 0)))
/-- The process after its start, with the share v and the names κ. -/
def seatZero (s : Store G) (v : Vals) (κ : Ring G) : Seat G :=
  ⟨{ t := t, source := (2 ^ 64 * ((y.getD 1 []).headD 0).val + 2 ^ 72 * (if i ∈ t.receivers then 1 else 0), 0), nonce := nonceOf T K o i t y s, parts := y }, κ, v,
    only (mates i t) fun j => (capsule K t o h x y i j).1⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
