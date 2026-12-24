import Lean.Data.Json
import Replay
import Rust.AggregateVerify.Funs
/-! The shared cases of the two-layer form, as runs of the translated verifier. AggregateRun and AggregateRegister play them. -/
open Aeneas Aeneas.Std aggregate_verify
open Lean (Json)
open Replay (byte word usize sliceOf vecOf run hex)

/-! SHA-512 (FIPS 180-4), the call that the translation leaves outside. -/
namespace Sha512
/-- The 64 bits after the point of the k-th root of p. -/
def root (k p : Nat) : UInt64 :=
  ((List.range 70).foldr (fun i x => if (x + 2 ^ i) ^ k ≤ p * 2 ^ (64 * k) then x + 2 ^ i else x) 0).toUInt64
def primes : List Nat := (List.range' 2 408).filter fun n => (List.range' 2 (n - 2)).all (n % · ≠ 0)
def constants : _root_.Array UInt64 := (primes.map (root 3)).toArray
def start : _root_.Array UInt64 := ((primes.take 8).map (root 2)).toArray
def rotr (x n : UInt64) : UInt64 := x >>> n ||| x <<< (64 - n)
def block (m : ByteArray) (at₀ : Nat) (h : _root_.Array UInt64) : _root_.Array UInt64 := Id.run do
  let mut w : _root_.Array UInt64 := .emptyWithCapacity 80
  for t in [0:16] do w := w.push ((List.range 8).foldl (fun x i => x <<< 8 ||| (m.get! (at₀ + 8 * t + i)).toUInt64) 0)
  for t in [16:80] do
    let (x, y) := (w[t - 15]!, w[t - 2]!)
    w := w.push ((rotr y 19 ^^^ rotr y 61 ^^^ y >>> 6) + w[t - 7]! + (rotr x 1 ^^^ rotr x 8 ^^^ x >>> 7) + w[t - 16]!)
  let mut (a, b, c, d, e, f, g, k) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!)
  for t in [0:80] do
    let t₁ := k + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ ~~~e &&& g) + constants[t]! + w[t]!
    let t₂ := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c)
    (a, b, c, d, e, f, g, k) := (t₁ + t₂, a, b, c, d + t₁, e, f, g)
  return h.zipWith (· + ·) #[a, b, c, d, e, f, g, k]
def hash (m : List UInt8) : ByteArray :=
  let n := m.length
  let length := (List.range 16).reverse.map fun i => ((8 * n) >>> (8 * i)).toUInt8
  let m := (m ++ 0x80 :: List.replicate (127 - (n + 16) % 128) 0 ++ length).toByteArray
  let h := (List.range (m.size / 128)).foldl (fun h i => block m (128 * i) h) start
  ⟨.ofFn (n := 64) fun i => (h[i.val / 8]! >>> (56 - 8 * (i.val % 8)).toUInt64).toUInt8⟩
end Sha512

abbrev Bytes := List UInt8
def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
def bytes (l : Bytes) : Slice U8 := sliceOf (l.map byte)
def digest (f : Nat → UInt8) : Std.Array U8 64#usize := .from ((List.range 64).map fun i => byte (f i)) (by simp)
@[instance_reducible] def outside (files : _root_.Array (Slice U8 × Slice U8 × Slice U8)) : Ext where
  sha512 s := Replay.array 64#usize (Sha512.hash (s.val.map fun x => ⟨x.bv⟩))
  files i := files.getD i.val (.new _, .new _, .new _)

def must {α ε : Type} (what : String) (r : Result (core.result.Result α ε)) : Except String α := do
  match ← run r with
  | .Ok x => pure x
  | .Err _ => throw what

deriving instance Repr for base.Check, base.Error, api.refusal.Refusal, api.open_error.OpenError
def last {α : Type} [Repr α] (x : α) : String := ((repr x).pretty.splitOn ".").getLast!
def words : api.refusal.Refusal → String
  | .Proof (.Check c) => "Proof " ++ last c
  | .Proof e => "Proof " ++ last e
  | e => last e

def field (c : Json) (k : String) : Json := c.getObjValD k
def text (c : Json) : String := c.getStr?.toOption.getD ""
def number (c : Json) : Nat := c.getNat?.toOption.getD 0
def items (c : Json) : List Json := (c.getArr?.toOption.getD #[]).toList
def item (c : Json) (i : Nat) : Json := (items c).getD i .null
def unhex (c : Json) : Bytes := (Replay.unhex (text c)).toList

def file (dir kind label : String) : IO Bytes := return (← IO.FS.readBinFile s!"{dir}/{kind}-{label}.dat").toList
def changed (dir kind : String) (c : Json) : IO Bytes := do
  (items (field c (kind ++ "_changes"))).foldlM (init := ← file dir kind (text (field c kind))) fun b x =>
    match text (item x 0), number (item x 1) with
    | "xor", i => if i < b.length then pure (b.modify i (· ^^^ (number (item x 2)).toUInt8)) else throw (.userError "no such byte")
    | "cut", n => pure (b.take n)
    | "pad", n => pure (b.take n ++ List.replicate (n - b.length) 0)
    | other, _ => throw (.userError s!"no change is named {other}")

structure Text where (form : String) (ctx body : Bytes)
def Text.of (x : List Json) : Text := ⟨text (x.getD 0 .null), unhex (x.getD 1 .null), unhex (x.getD 2 .null)⟩
def readPairs : Nat → Bytes → List (Nat × Text)
  | fuel + 1, a :: b :: c :: d :: form :: n :: rest =>
    let after := rest.drop n.toNat
    let m := (after.headD 0).toNat
    (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)),
      ⟨["pure", "sha512", "sha3-512", "shake256"].getD form.toNat "", rest.take n.toNat, after.tail.take m⟩) ::
      readPairs fuel (after.tail.drop m)
  | _, _ => []
def pairs (dir : String) (l : Json) : IO (List (Nat × Text)) := do
  let b ← file dir "list" (text (field l "list"))
  let all := (items (field l "changes")).foldl (init := readPairs b.length b) fun all x =>
    let others := all.filter (·.1 ≠ number (item x 1))
    if text (item x 0) = "drop" then others else (number (item x 1), .of ((items x).drop 2)) :: others
  return all.mergeSort (·.1 ≤ ·.1)

variable [Ext]

def message (t : Text) : Except String api.message.Message :=
  let pre (f : api.message.PreHash) := must "message" (api.message.Message.prehashed (bytes t.ctx) f (digest (t.body.getD · 0)))
  match t.form with
  | "pure" => must "message" (api.message.Message.new (bytes t.ctx) (bytes t.body))
  | "sha512" => pre .Sha512
  | "sha3-512" => pre .Sha3_512
  | "shake256" => pre .Shake256
  | _ => throw "message"
def need (x : Json) : Except String api.need.Need :=
  let n := word (number (item x 1))
  if text (item x 0) = "more_than" then pure (.MoreThan (half (number (item x 1))) (half (number (item x 2))))
  else if h : text (item x 0) = "at_least" ∧ n.val ≠ 0 then pure (.AtLeast ⟨n, h.2⟩) else throw "need"
def pairList (l : List (Nat × Text)) : Except String (List (U32 × api.message.Message) × pair_list.PairList) := do
  let l ← l.mapM fun p => return (half p.1, ← message p.2)
  return (l, ← must "pair list" (pair_list.PairList.new api.message.Message.Insts.CoreConvertAsRefMessage
    (core.iter.traits.iterator.IteratorVecIntoIter _) (vecOf l)))
def counted (s : signers.Signers) : Except String String := do
  return s!"{(← run s.index_list).val.length} {(← run (signers.Signers.impl.weight s)).val}"
/-- The pairs that the result names are those of the list. -/
def names (s : signers.Signers) (l : List (U32 × api.message.Message)) : Except String Bool := do
  let indices := (← run s.index_list).val
  let got ← indices.zipIdx.filterMapM fun (x, i) => run (s.pair (usize i) x)
  let same ← (got.zip l).allM fun (x, y) =>
    return x.1 = y.1 && (← run (api.message.Message.Insts.CoreCmpPartialEqMessage.eq x.2 y.2))
  return indices = l.map (·.1) && got.length = l.length && same

/-- A case with its files read: the verdict that it names, and the run under loaded systems. -/
structure Case where
  (label want : String) (first : Option UInt8)
  (opened : Except String header.Header) (under : header.Id → Except String header.Header)
  (play : systems.Systems → header.Header → Except String String)

def Case.read (dir : String) (c : Json) : IO Case := do
  let id ← file dir "id" (text (field c (if field c "id" == .null then "header" else "id")))
  let head ← changed dir "header" c
  let b ← changed dir "aggregate" c
  let lists ← (items (field c "lists")).mapM (pairs dir)
  let single := field c "lists" == .null
  let shown (s w : Json) := s!" {number s} {number w}"
  let want := match text (field c "verdict") with
    | "Proof" => "Proof " ++ text (field c "failure")
    | "accept" => if single then " ".intercalate ("accept" :: ["signers", "weight", "first", "last", "sum"].map (toString <| number <| field c ·)) else
      "accept" ++ String.join (List.zipWith shown (items (field c "signers")) (items (field c "weights")))
    | v => v
  let under id := do
    match ← run (api.two_layer.open (bytes head) id) with
    | .Ok h => pure h
    | .Err e => throw ("open " ++ last e)
  let opened := do
    let some id ← run (header.Id.trusted (bytes id)) | throw "id"
    under id
  let play s h := do
    if single then
      match ← run (api.two_layer.verify s h (← message (.of (items (field c "message")))) (bytes b) (← need (field c "need"))) with
      | .Ok s =>
        let l := (← run s.index_list).val.map (·.val)
        return s!"accept {← counted s} {l.headD 0} {l.getLastD 0} {l.sum}"
      | .Err e => return words e
    else
      let lists ← lists.mapM pairList
      match ← run (api.two_layer.verify_each s h (sliceOf (lists.map (·.2))) (bytes b)) with
      | .Ok all =>
        if !(← (all.val.zip lists).allM fun (s, l) => names s l.1) then throw "other pairs"
        return " ".intercalate ("accept" :: (← all.val.mapM counted))
      | .Err e => return words e
  return ⟨text (field c "case"), want, b.head?, opened, under, play⟩

omit [Ext] in
/-- The outside calls, with the files that the rows of a table name. -/
def shipped (table : String) : IO Ext := do
  let read (p : String) : IO (Slice U8) := return bytes (← IO.FS.readBinFile p).toList
  return outside <| ← (← IO.FS.lines table).mapM fun l => do
    let [a, b, c] := l.splitOn " " | throw (.userError "a row has three paths")
    return (← read a, ← read b, ← read c)
