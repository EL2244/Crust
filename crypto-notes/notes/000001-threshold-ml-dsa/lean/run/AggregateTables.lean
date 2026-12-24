import Aggregate.High.Statement.Shown
import Aggregate.Honest.Statement.Sample
import Aggregate.Honest.Statement.ServedData
import Aggregate.RingForm.Statement.Sample
import Aggregate.Unregistered.Statement.Shown
/-! Runs the tests that the claims Witnessed take, for four two-layer forms at the least size class, each on one aggregate
under the fast set and the table of the prover's code, and then plants faults that the tests must refuse. It is a test and no proof. The first argument names the
folder that the example dump-tables writes, and the second the table of aggregate-sample.sh. Keys of systems, lists, salts
and the commitment for unregistered keys are the verifier's. -/
open Aggregate Aggregate.Honest Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie

def words (b : ByteArray) : Array UInt64 := (Array.range (b.size / 8)).map fun i =>
  (List.range 8).foldr (fun k r => 256 * r + (b.get! (8 * i + k)).toUInt64) 0
def bytes (b : ByteArray) : Common.Bytes := b.toList.map (·.toFin)

/-- The test of a form on a table, its statement, its test of the accumulated claim, comparisons with the files that must
hold, and faults in its claim. -/
structure Form where
  ly : Option Lay
  test : Array UInt64 → Bool
  st : List UInt64
  claim : Lay → Terms → List UInt64 → Bool := fun ly L => Run.claim ly L 0 0 fun _ _ _ => 0
  same : List (String × Bool) := []
  faults : Lay → Terms → List (String × (Unit → Bool))

/-- Faults in the table, under the form's own test, and faults in the list and the statement, under its two parts. -/
def faults (F : Form) (ly : Lay) (L : Terms) (W : Array UInt64) : List (String × (Unit → Bool)) :=
  let (U, top) := (2 ^ ly.lu, 2 ^ ly.mu - ly.cut)
  let first := top - 2 ^ ly.sl
  let flip (y : Nat) := W.modify (y / 64 % U + U * (y % 64 + 64 * (y / 64 / U))) (· ^^^ 1)
  -- The kinds of rows that read each word: 1 for products, 2 for groups and 4 for linear rows.
  let T := table valQ L (ly.mi + 5)
  let seen := (List.range T.size).foldl (init := Array.replicate top 0) fun s p =>
    let kind := if p % 4 = 3 then 4 else if (p / 4).testBit 4 then 2 else 1
    (T.getD p []).foldl (init := s) fun s t => s.modify t.1 (· ||| kind)
  let alone (k : Nat) := (List.range first).find? fun y => 64 * U * (ly.nb + ly.na) ≤ y && seen.getD y 0 == k
  let moved (ty : Nat) := { L with terms := L.terms.modify (L.terms.findIdx (·.ty = ty)) fun t => { t with c0 := t.c0 ^^^ 1 } }
  [("input of a call", some 3), ("capacity of a call", some (64 * 7 + 20)), ("middle of a call", some (64 * 100 + 30)),
    ("output of a call", some (64 * 8000 + 50)), ("an AND", some (64 * U * ly.nb + 16)), ("a word of products alone", alone 1),
    ("a word of groups alone", alone 2), ("a word of linear rows alone", alone 4), ("a word of the statement", some (first + 40)),
    ("a word after the statement", some (top - 1))].map (fun f => (f.1, fun _ => f.2.all fun y => F.test (flip y))) ++
  [("a word above the top", fun _ => F.test (W.push 0)),
   ("another key in table and statement", fun _ => Run.witness ly (flip (first + 2)) L 0 (F.st.modify 2 (· ^^^ 1))),
   ("a term of the circuit moved", fun _ => Run.witness ly W (moved 0) 0 F.st),
   ("another type", fun _ => Run.witness ly W L 8 F.st),
   ("a term of a fixed table moved", fun _ => F.claim ly (moved 8) F.st),
   ("point of the accumulated claim", fun _ => F.claim ly L (F.st.modify 40 (· ^^^ 1))),
   ("value of the accumulated claim", fun _ => F.claim ly L (F.st.modify (32 + 4 * (ly.MU + ly.M + 6)) (· ^^^ 1)))] ++
  F.faults ly L

/-- The test of the accumulated claim where the first n slots of one inner proof hold the message m. -/
def claimOn (m : Common.Bytes) (n : Nat) (ly : Lay) (L : Terms) : List UInt64 → Bool :=
  let w := (Value.wordsOf m).toArray
  Run.claim ly L 8 1 fun _ j i => if j < n then w.getD i 0 else 0

/-- A form whose sample is written out in Lean. -/
def written (file : String → ByteArray) (ly : Option Lay) (test : Array UInt64 → Bool) (st header : List UInt64)
    (shown m : Common.Bytes) (n : Nat) : Form where
  ly; test; st
  claim := claimOn m n
  same := [("the header is the code's", header == (words (file "header")).toList),
    ("words 2 to 8 are the verifier's key", (st.drop 2).take 7 == (words (file "key")).toList),
    (s!"the claim's {shown.length} bytes open the aggregate", shown.isPrefixOf (bytes (file "aggregate")))]
  faults ly L := [("another message", fun _ => claimOn (m.modify 12 (· + 1)) n ly L st),
    ("one signer more", fun _ => claimOn m (n + 1) ly L st)]

unsafe def high (file : String → ByteArray) (list : List UInt8) (W : Array UInt64) (m : Common.Bytes) : Form :=
  let com := Reader.cut ((words (file "header")).toList.map (·.toFin))
  let key := words (file "key")
  -- The test reads the key alone.
  let F (k : Array UInt64) : High.Fixed := ⟨fun _ _ _ _ => 0, fun _ i => (k.getD i 0).toFin, unsafeCast ()⟩
  let x : High.Claim := ⟨com, com, m, (bytes (file "aggregate")).take (1 + (KeyLists.listSize com + 7) / 8 + 8 * 2236)⟩
  let run (x : High.Claim) (k := key) (_ : Unit) := High.passes (F k) x list W
  let flip (i : Nat) := run { x with bytes := x.bytes.modify i (· ^^^ 2) }
  let other := Reader.cut (com.1.modify 2 (· + 1))
  { ly := High.Rec.lays.lookup 63
    test := High.passes (F key) x list
    st := ((High.systems.lookup 63).map fun y => (x.statement (F key) y.2).map .ofFin).getD []
    same := [("the bytes name system 63 and signers 0 and 2", x.cls = 63 && x.signers = {0, 2}),
      ("claim and key are those written in Lean", let y := High.Sample.claim
        x.com.1 = y.com.1 && x.msg = y.msg && x.bytes = y.bytes && key.toList = High.Sample.key)]
    faults _ _ := [("another key", run x (key.modify 3 (· ^^^ 1))), ("another message", run { x with msg := m ++ [0] }),
      ("one signer more", flip 1), ("a byte of the digest", flip 1000), ("a byte of the point", flip (2 + 8 * 2070)),
      ("a byte of the value", flip (2 + 8 * 2233)), ("a byte more", run { x with bytes := x.bytes ++ [0] }),
      ("another root in both commitments", run { x with com := other, shown := other })] }

open Unregistered in
def unregistered (file : String → ByteArray) (keys : List Common.Bytes) (list : List UInt8) (W : Array UInt64)
    (m : Common.Bytes) : Form :=
  let read (name : String) {n : Nat} := let w := words (file name); fun i : Fin n => (w.getD i 0).toFin
  let (key, top) : Seven × Seven := (read "key", read "top")
  let o : Sub := ⟨keys.map (·, m), fun _ => read "salt", read "id", (bytes (file "aggregate")).take (2 + 8 * 180)⟩
  let run (o : Sub) (top := top) (_ : Unit) := Sample.test key top o list W
  let flip (i : Nat) := run { o with bytes := o.bytes.modify i (· ^^^ 1) }
  { ly := Tie.Any.lays.lookup 111
    test := Sample.test key top o list
    st := Sample.words key top o
    same := [("the bytes name system 111", o.cls = 111),
      ("submission, key and commitment are those written in Lean", let y := Sample.sub
        o.entries = y.entries && o.salt 0 = y.salt 0 && o.id = y.id && o.bytes = y.bytes &&
          key = Sample.wordsAt Sample.systemKey && top = Sample.wordsAt Sample.top),
      ("entries in another order pass", run { o with entries := o.entries.reverse } top ())]
    faults _ _ := [("a byte of a key", run { o with entries := o.entries.modifyHead fun e => (e.1.modify 100 (· + 1), e.2) }),
      ("another message", run { o with entries := o.entries.modifyHead fun e => (e.1, e.2 ++ [0]) }),
      ("an entry less", run { o with entries := o.entries.tail }), ("a bit of the bitmap", flip 1),
      ("a byte of the point of the records", flip 2), ("a byte of the value", flip (2 + 8 * 176)),
      ("another salt", run { o with salt := fun _ => read "id" }), ("another commitment", run o key)] }

/-- The table as aggregate-sample.sh reads it: the words of each instance, and of a call its input alone. -/
def packed (W : Array UInt64) : List UInt64 := (List.range (W.size / 4096)).flatMap fun b =>
  (List.range 64).flatMap fun u => (List.range (if b < 136 then 24 else 64)).map fun c => W.getD (u + 64 * (c + 64 * b)) 0

unsafe def main (a : List String) : IO UInt32 := do
  let read (name : String) := IO.FS.readBinFile s!"{a.headD "."}/{name}"
  let keys ← (List.range 4).mapM fun i => return bytes (← read s!"key{i}")
  let signatures := [bytes (← read "signature0"), bytes (← read "signature2")]
  let kernel := (words (← IO.FS.readBinFile (a.getD 1 ""))).toList
  let m := RingForm.Sample.message
  let mut wrong := 0
  for b in [18, 19, 63, 111] do
    let files ← (["aggregate", "header", "key"] ++ if b = 111 then ["salt", "id", "top"] else []).mapM fun e =>
      return (e, ← read s!"{b}.{e}")
    let file (e : String) := (files.lookup e).getD .empty
    let (list, W) := ((← read s!"{b - 2}.trw").toList, words (← read s!"{b}.table"))
    let F := match b with
      | 18 =>
        let F := written file (Mod.Fidelity.Tie.lays.lookup 18) (Sample.test list) Sample.words Sample.header
          Sample.claim.bytes Sample.message 66
        { F with same := F.same ++ [("the three keys are the code's", keys.take 3 == [Sample.key0, Sample.key1, Sample.key2]),
          ("the two signatures are the code's", signatures == [Sample.signature0, Sample.signature2]),
          ("aggregate-sample.table packs this table", packed W == kernel)] }
      | 19 => written file (RingForm.Rec.lays.lookup 19) (RingForm.Sample.test list) RingForm.Sample.words
          RingForm.Sample.header RingForm.Sample.claim.bytes m 18
      | 63 => high file list W m
      | _ => unregistered file keys list W m
    let (some ly, some L) := (F.ly, Tie.read list) | return 2
    let ok := F.test W
    IO.println s!"system {b}, table of {W.size} words: {if ok then "accepted" else "refused"}"
    let same := ("each part passes alone", Run.witness ly W L 0 F.st && F.claim ly L F.st) :: F.same
    for s in same do IO.println s!"  {s.1}: {s.2}"
    let seen := (faults F ly L W).map fun f => (f.1, Task.spawn f.2)
    for f in seen do IO.println s!"  fault, {f.1}: {if f.2.get then "accepted" else "refused"}"
    (← IO.getStdout).flush
    wrong := wrong + (if ok then 0 else 1) + (same.filter (!·.2)).length + (seen.filter (·.2.get)).length
  IO.println (if wrong = 0 then "pass" else "fail")
  return if wrong = 0 then 0 else 1
