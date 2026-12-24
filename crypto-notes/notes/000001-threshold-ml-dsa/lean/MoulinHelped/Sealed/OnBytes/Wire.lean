import MoulinHelped.Sealed.OnBytes.Process
import MoulinHelped.Model.Bytes.Wire
/-! # The formats of sealed batches of helped Moulin, of the deposit and of online phases

The fields of each round, their forms and their order are those of `Model/Bytes`, which follows specs/moulin-majority-bytes.md and, for the parts that it leaves
to the crate, the crate. Under the layer
round 1 holds the nonce alone, and the hashes of seeds stand in round 2 before those of run keys. One committee keeps shares: its bytes list
the encapsulation keys, and each sharing has a name. A draw of the audit that meets 1,026 refusals in a row names no candidate, so the
step fails. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-- A set-up, the thresholds that requests name, the committee that keeps shares with its bytes, and the name of each sharing. -/
structure Setting (G : Setup) (V : Type) where
  (driver : Driver G V) (level : List KeyInfo → ℕ → ℕ) (home : ℕ) (committee : Bytes) (name : KeyInfo → Bytes)
variable (N : Setting G V)
/-- The encapsulation key at the place of party j. -/
def Setting.key (j : Party G) : Bytes := (N.committee.drop (4 + 1568 * (G.point j - 1))).take 1568
/-- The batch that the parts name: version, kind, count of attempts, committee, parties, sharing, signers, packing, key and the word sealed. The hashes of
the committee and of the key are tested apart. -/
def Setting.task (pub : List KeyInfo) : List Bytes → Option (Task G)
  | version :: [kind] :: [K] :: _ :: listed :: name :: signers :: more => let T := (signers.tail.map (·.val)).toFinset
    let S := (G.members N.home).filter fun i => listed.tail.contains (.ofNat 256 (G.point i))
    (pub.find? (N.name · = name)).bind fun key =>
      if version = text "moulin-h-1" ∧ listed = counted ((S.sort (· ≤ ·)).map G.point) ∧ signers = counted (T.sort (· ≤ ·)) then match kind.val, more with
        | 2, [_, s] => if s = text "sealed" then some (.batch S key ⟨K, 0, 0, T⟩) else none
        | 4, [[slots, w], _, s] => if slots ≠ 0 ∧ s = text "sealed" then some (.batch S key ⟨K, slots, w, T⟩) else none
        | _, _ => none
      else none
  | _ => none

/-- Party i in the batch t after d replies. Past the commit point of a packed batch the holders go on alone and count one reply fewer. -/
def linkAt (t : Task G) (d : ℕ) (i : Party G) : Link G := let late := t.slots ≠ 0 ∧ 18 ≤ d
  { party := i, task := if late then t.afterCommit else t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := if late then d - 1 else d }
/-- Party i in the run f. An online phase has a kind, counts its attempts, those with a challenge and those accepted, and names its challenges while v opens. -/
def linkOf (f : Face G) (i : Party G) : Link G := let e := f.depth
  let l : Link G := { party := i, task := f.task, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := f.past.length }
  if e < f.past.length then { l with
    n := e, attempts := (f.past.getD e {}).request.1.length, fast := (f.past.getD e {}).fast
    live := match f.step with
      | .testValue y => (List.range 32).countP (y · ≠ none) | .accept y | .release y => (List.range 32).countP (y · ≠ none) | _ => 0
    taken := (fit G.point f.task.parties f.task.f (f.past.headD {}).list).elim 0 fun y => (List.range 32).countP fun n => (y 0 n).1 = 1
    picks := match f.step with
      | .testValue y => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => [] }
  else l
/-- The pieces of the common part under the fields fs. -/
def commonCut (t : Task G) (fs : List (Field G)) (y : Bytes) : Option (Cut G) :=
  let cs := fs.flatMap fun f => ((f.senders t).map some ++ [none]).zip (f.common t) |>.map (f, ·)
  (cutBy (cs.map (·.2.2)) y).map fun p => ⟨(cs.map fun x => (x.1, x.2.1)).zip p, []⟩
/-- The pieces of the private part. -/
def ownCut (l : Link G) (y : Bytes) : Option (Cut G) := let ps := l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)
  (cutBy (ps.map fun x => x.1.pieceAt l.task x.2) y).map fun p => ⟨[], ps.zip p⟩
/-- The tag that ends the piece of party j in a field with tags. -/
def tagIn (x : Cut G) (j : Party G) : Mac :=
  (x.ps.find? fun y => y.1.2 = j ∧ (y.1.1 matches .echo .. ∨ y.1.1 matches .batched ..)).elim 0 fun y => block 32 (y.2.drop (y.2.length - 32)) 0
/-- Each of the k draws of the audit keeps one of its first 1,026 words. -/
def Served (s : Stream) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | k + 1, m, start => (∃ x ∈ (s.kept m start).head?, x.2 < 1026) ∧ Served s k (m - 1) (start + ((s.kept m start).headD 0).2 + 1)
/-- The round of the batch t that follows d replies. -/
def roundAt (t : Task G) (d : ℕ) : Task G × List (Field G) := let t' := if t.slots ≠ 0 ∧ 18 ≤ d then t.afterCommit else t
  (t', t'.rounds.getD (if t.slots ≠ 0 ∧ 18 ≤ d then d - 1 else d) [])
/-- The common part as the steps read it. The reply to round 2 gives the first salt in its field sid. -/
def commonAt (t : Task G) (d : ℕ) (rid : Dig) (u : Stream) (y : Bytes) : Option (Broadcast G) := let R := roundAt t d
  (commonCut R.1 R.2 y).map fun x =>
    let drawn := MoulinHelped.audited u R.1.audits (List.range R.1.candidates) 0
    { sum := (x.find fun | .sum _ f => some f | _ => none).elim 0 fun y => unpack y.1 y.2
      word := (x.find fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none).elim 0 fun y => unpack [y.1] y.2
      list := fun j => (x.listed j).elim 0 fun y => unpack (y.1.entry R.1 j) y.2
      nonces := fun j => .inr (integer (x.bytes j))
      sid := if d = 1 then block 64 x.word 0 else rid
      audited := if d = 2 ∧ ¬ Served u t.audits t.candidates 0 then ∅ else drawn.1, aux := y.map (·.val)
      rows := fun g n => (nth u (drawn.2 + (2816 * R.1.audits * g + n) / 8)).val.testBit (n % 8) }
/-- The message b on the link l, where octets are the hashes or seeds that go to the coordinator alone. A sum has two parts in a resharing alone. -/
def body (l : Link G) (b : Message G) (octets : Bytes) (tags : Party G → Mac) : Bytes :=
  (l.fields.filter (l.party ∈ ·.senders l.task)).flatMap fun f => match f with
  | .deal d => (f.targets l.task l.party).flatMap fun j => pack (dealForm l.task d) (b.deal d j)
  | .packed n => (packing l.task l.party n b).flatMap fun x => pack [x.1] x.2
  | .sum _ x => if l.task.receivers = ∅ then pack x b.sum else if l.party ∈ l.task.parties then pack (x.take 2) b.sum else pack (x.drop 2) (skip (5912, 2608) b.sum)
  | .toCoordinator _ x => pack x b.toCoordinator
  | .octets _ => octets
  | .batched _ x => pack [x] b.toCoordinator ++ (f.targets l.task l.party).flatMap fun j => List.ofFn (tags j)
  | .echo .. => pack (f.entry l.task l.party) (b.entry l.party) ++ (f.targets l.task l.party).flatMap fun j => List.ofFn (tags j)
  | _ => pack (f.entry l.task l.party) (b.entry l.party)
/-- The name of the echo, with the challenges while v opens, and the bytes of the entry e of party j. -/
def taggedAt (f : Face G) (j : Party G) (e : Vals) : Bytes × Bytes := let l := linkOf f j
  (l.fields.findSome? fun
    | x@(.echo name ..) => some (text name ++ l.picks, pack (x.entry l.task j) e)
    | x@(.batched name _) => some (text name ++ l.picks, pack (x.piece l.task).1 e)
    | _ => none).getD ([], [])
/-- The form that a name and a length tell. The echo T and those of the tag test belong to runs that make or move keys. -/
def formOf (name : Bytes) (n : ℕ) : MoulinHelped.Form :=
  if name = text "T" then [(false, 8 * (n - 188) / 44), (false, 2), (false, 21), (true, 21)] else if name = text "gate" then
    if n = 90 then [(false, 8), (true, 16)] else if n = 266 then [(false, 8), (true, 16), (false, 24), (false, 8)]
    else if n = 132 then [(false, 16), (false, 8)] else [(false, 16), (false, 8), (false, 24), (false, 8), (true, 16)]
  else if name.take 1 = text "w" then [(true, 8 * n / 23)] else if name = text "coin" ∨ name.take 3 = text "tag" then
    (List.replicate (n / 90) [(false, 8), (true, 16)]).flatten else [(false, 8 * n / 44)]
/-- The entries and tags of a reply in an online phase, where e is the party's own last entry. No reply follows the responses. -/
def entriesAt (f : Face G) (i : Party G) (e : Vals) (common own : Bytes) : Option ((Party G → Vals) × (Party G → Mac)) :=
  let l := { linkOf f i with last := { entry := fun _ => e } }
  if l.fields.any (· matches .toCoordinator ..) then none else (l.cut common own).map fun x =>
    (if f.spread then l.received x false else fun j => (x.listed j).elim 0 fun y => unpack (y.1.entry l.task j) y.2, tagIn x)
/-- The public values that the context for the step f covers, after the sum y: the picks with the reported w and the key less its mask, then the
reported v with its cells and the sums modulo q, and last the sums modulo P. -/
def factsAt (t : Task G) (ts : List ℕ) (f : Step) (masked : ℕ → Moulin.Fp) (y : Vals) : Bytes := let n := liveOf ts f
  match f with
  | .testValue _ => factsOf (ofP masked) (ts.map (.ofNat 256)) y f
  | .accept _ => pack [(false, n)] y ++ ((List.range n).flatMap fun i => (List.range 120).map fun j => if Admitted t.row (y i).1 j then 1 else 0) ++
      pack [(true, 8 * n)] y
  | .release _ => pack [(false, 4 * n)] y
  | _ => []
/-- The formats. A six-round phase ends with no fault after the lists of w or of the accept bits, if these lie on curves of degree f. -/
def Setting.wire : Wire G where
  size t i past := min (body (linkAt t (past.length + 1) i) {} (List.replicate (64 * t.audits) 0) 0).length (2 ^ 25 - 48)
  code t i past x k := (body (linkAt t (past.length + 1) i) x.1 ((List.finRange 64).flatMap fun c => (x.2.1 c).elim [] List.ofFn) x.2.2).getD k 0
  fits _ _ _ := (Nat.add_le_add_left (min_le_right ..) 48).trans (by norm_num)
  task := N.task
  nonces t y := (commonCut t [.nonces] y).map fun x j => block 64 (x.bytes j) 0
  word t y := (commonCut t (roundAt t 2).2 y).elim [] (·.word)
  common := commonAt
  own t d i e y := let l := { linkAt t d i with last := { entry := fun _ => e } }; (ownCut l y).map fun x => (l.received x, tagIn x)
  tagged := taggedAt
  untagged x := unpack (formOf x.1 x.2.length) x.2
  entries := entriesAt
  listed f x := f.task.partyList.flatMap fun j => let l := linkOf f j; l.fields.flatMap fun y => pack (y.entry l.task j) (x j)
  unlisted t e y j := let n := y.length / #t.parties
    if j ∈ t.parties then unpack [if e = 2 then (true, 8 * n / 23) else (false, 8 * n / 44)] ((y.drop (n * t.partyList.idxOf j)).take n) else 0
  calm f x := decide ((f.depth = 2 ∨ f.depth = 4) ∧ (fit G.point f.task.parties f.task.f x).isSome)
  sum f i common own := ((linkOf f i).cut common own).map fun x => (x.find fun | .sum _ y => some y | _ => none).elim 0 fun y => unpack y.1 y.2
  facts := factsAt
  dealt f i b octets := body (linkOf f i) b octets 0
  clear f i b tags := body (linkOf f i) b [] tags
/-- The process of `OnBytes/Process` with these formats. Parties keep the shares of the one committee. -/
def Setting.form : Form G V :=
  ⟨Prog.bind N.driver fun r => .ret (r.1, fun k => r.2 k && decide (k.committee = N.home)), N.level, N.wire⟩
end MoulinHelped.Sealed.OnBytes
