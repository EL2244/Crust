import Sylvanite.Spec.Tokens.Code
import Sylvanite.Gen.Tokens.Spent
/-!
The record of spent tokens: the Rust functions of code/tokens/src/spent.rs on a model of the disk. The model is
what the file store of code/sylvanite is trusted to provide.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok

abbrev Nonce := Array U8 32#usize

/-- What survives a crash: the logs that exist, named by their expiry times, their bytes, and the marks.
`loose t` numbers the records of log `t` whose append failed. -/
structure Disk where
  logs : List U64 := []
  bytes : U64 → List U8 := fun _ => []
  loose : U64 → List ℕ := fun _ => []
  marks : List U64 := []

/-- What comes of one call: success, failure without effect, or failure after the effect, where an append has
written up to 32 bytes of junk. -/
inductive Fault | none | early | late (junk : List U8)

/-- Applies `f` as the next fault allows. Calls succeed once the list is used up. -/
def Disk.call (f : Option (List U8) → Disk → Disk) : Disk × List Fault → Result (Bool × Disk × List Fault)
  | (d, []) => .ok (true, f none d, [])
  | (d, .none :: xs) => .ok (true, f none d, xs)
  | (d, .early :: xs) => .ok (false, d, xs)
  | (d, .late junk :: xs) => .ok (false, f (some junk) d, xs)

/-- Cuts the log to whole records, then writes. -/
def Disk.append (t : U64) (n : Nonce) (junk : Option (List U8)) (d : Disk) : Disk :=
  let i := (d.bytes t).length / 32
  { d with logs := t :: d.logs
           bytes := Function.update d.bytes t ((d.bytes t).take (i * 32) ++ (junk.getD n.val).take 32)
           loose := Function.update d.loose t (if junk.isSome then i :: d.loose t else (d.loose t).filter (· ≠ i)) }

def diskCalls : spent.Disk (Disk × List Fault) where
  append d t n := Disk.call (Disk.append t n) d
  remove d t := Disk.call (fun _ d => { d with
    logs := d.logs.filter (· ≠ t), bytes := Function.update d.bytes t [], loose := Function.update d.loose t [] }) d
  mark d t := Disk.call (fun _ d => { d with marks := t :: d.marks }) d
  unmark d t := Disk.call (fun _ d => { d with marks := d.marks.filter (· ≠ t) }) d

/-- `mem` is `none` while the store is not open. It then refuses every token. -/
structure Store where
  mem : Option spent.Spent
  disk : Disk

/-- A store is first opened by `restart`. -/
def Store.empty : Store := ⟨none, {}⟩

/-- `none` is a panic. A crash during the call is a run of failures followed by `restart`. -/
noncomputable def Store.insert (st : Store) (nonce : Nonce) (expires now : U64) (faults : List Fault) :
    Option (core.result.Result Unit error.TokenError × Store) :=
  match st.mem with
  | none => some (.Err .Store, st)
  | some m => (val (spent.insert diskCalls m (st.disk, faults) nonce expires now)).map
      fun o => (o.1, ⟨some o.2.1, o.2.2.1⟩)

/-- The key of the hash tables, and the logs (`inl`) and marks (`inr`) that are read last, in this order, and
what the bytes of loose records have become. -/
structure Restart where
  key : Nonce
  last : List (U64 ⊕ U64)
  junk : U64 → ℕ → U8

def Disk.crash (d : Disk) (junk : U64 → ℕ → U8) : Disk :=
  { d with bytes := fun t => (d.bytes t).mapIdx fun p x => if p / 32 ∈ d.loose t then junk t p else x }

/-- Reads one log or mark; the inner `none` means that the store does not open. -/
noncomputable def Disk.load (d : Disk) (m : spent.Spent) : U64 ⊕ U64 → Option (Option spent.Spent)
  | .inl t =>
    match toSlice (d.bytes t) with
    | some b => (val (spent.load_log m t b)).map fun o => if o.1 then some o.2 else none
    | none => some none
  | .inr t => if t ∈ d.marks then (val (spent.load_mark m t)).map some else some (some m)

noncomputable def Disk.loadAll (d : Disk) : List (U64 ⊕ U64) → spent.Spent → Option (Option spent.Spent)
  | [], m => some (some m)
  | x :: xs, m => (d.load m x).bind fun o => o.elim (some none) (d.loadAll xs)

/-- Forgets the memory and reads every log and mark once. `none` is a panic. -/
noncomputable def Store.restart (st : Store) (how : Restart) : Option Store :=
  let d := st.disk.crash how.junk
  let all := (d.logs.map Sum.inl ++ d.marks.map Sum.inr ++ how.last).dedup
  ((val (spent.new how.key)).bind (d.loadAll all)).map (⟨·, d⟩)

end Sylvanite.Tok
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

/-- A step in the life of a store. -/
inductive StoreOp
  | insert (n : Nonce) (expires now : U64) (faults : List Fault)
  | restart (how : Restart)

/-- The store after the steps, with the accepted nonces and their expiry times, newest first. -/
noncomputable def storeRun : List StoreOp → Store × List (Nonce × U64) → Option (Store × List (Nonce × U64))
  | [], s => some s
  | .insert n e now fs :: ops, s => (s.1.insert n e now fs).bind fun o =>
      storeRun ops (o.2, match o.1 with | .Ok _ => (n, e) :: s.2 | .Err _ => s.2)
  | .restart how :: ops, s => (s.1.restart how).bind fun st => storeRun ops (st, s.2)

end Sylvanite.Impl.Tok
