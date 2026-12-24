import Replay
import Sha512
import Rust.FlatVerify.Funs
import Rust.FlatVerify203.Funs
import Rust.FlatVerifyRegistered.Funs
/-! FOLDER BUILD SET [MODE]: runs the translated verifier of a build (142, 203 or registered) on a published set in FOLDER,
the folder code/aggregate, as the crate's test vectors.rs runs the crate. It makes the keys from their seeds, holds them,
and checks the object, each listed change of one bit and each forged object. Each must give the first verdict that its
row names. MODE "object" runs the object alone, "spoil N" changes one bit of byte N of the table of terms as a control,
and "derive" also derives the header. Exit 0: all rows pass. sha512 FILE: prints the digest of a file. -/
open Aeneas Aeneas.Std Replay

abbrev Keys := Slice (Std.Array U8 1952#usize)
structure Files where
  (terms constants : Slice U8)
  names : List (String × String)
def sha (s : Slice U8) : Std.Array U8 64#usize := array 64#usize (Sha512.hash (s.val.map fun x => ⟨x.bv⟩))
def last {α : Type} [Repr α] (x : α) : String := ((repr x).pretty.splitOn ".").getLast!
def accepted (indices : List Nat) : String := s!"accept {indices}"

namespace aggregate_flat_verify
deriving instance Repr for check.Check, Refused
def verdict (names : List (String × String)) : Except String (core.result.Result (alloc.vec.Vec Usize) Refused) → String
  | .error e => e
  | .ok (.Ok v) => accepted (v.val.map (·.val))
  | .ok (.Err (.Proof c)) => s!"Proof(\"{(names.lookup (last c)).getD (last c)}\")"
  | .ok (.Err e) => last e
def onHeld (f : Files) (kind : pins.level1.Kind) (list : Keys) (m : Slice U8) : Except String (Slice U8 → String) :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  do
    let .Ok kept ← Replay.run (keys.Held.hold (⟨⟩ : run.Runner Unit) list ()) | throw "hold refused"
    pure fun o => verdict f.names (Replay.run (held.level1.verify statement.held.Messages.Insts.Aggregate_flat_verifyStatementHeldTexts
      (⟨⟩ : run.Runner Unit) kind kept (.One m) o ()))
end aggregate_flat_verify

namespace aggregate_flat_verify_203
deriving instance Repr for check.Check, Refused
def verdict (names : List (String × String)) : Except String (core.result.Result (alloc.vec.Vec Usize) Refused) → String
  | .error e => e
  | .ok (.Ok v) => accepted (v.val.map (·.val))
  | .ok (.Err (.Proof c)) => s!"Proof(\"{(names.lookup (last c)).getD (last c)}\")"
  | .ok (.Err e) => last e
def onHeld (f : Files) (kind : pins.Form) (list : Keys) (m : Slice U8) : Except String (Slice U8 → String) :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  do
    let .Ok kept ← Replay.run (keys.Held.hold (⟨⟩ : run.Runner Unit) list ()) | throw "hold refused"
    pure fun o => verdict f.names (Replay.run (held.level3.verify statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts
      (⟨⟩ : run.Runner Unit) kind kept (.One m) o ()))
def onRegistered (f : Files) (id header m : Slice U8) : Slice U8 → String :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  fun o => verdict f.names (Replay.run (registered.api.verify (⟨⟩ : run.Runner Unit) id header m o ()))
def derived (f : Files) (list : Keys) : Except String (ByteArray × ByteArray) :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  do
    let .Ok t ← Replay.run (registered.derive.KeyTable.derive (⟨⟩ : run.Runner Unit) list ()) | throw "derive refused"
    pure (ofArray t.id, ofVec (← Replay.run t.header.bytes))
end aggregate_flat_verify_203

namespace aggregate_flat_verify_registered
deriving instance Repr for check.Check, Refused
def verdict (names : List (String × String)) : Except String (core.result.Result (alloc.vec.Vec Usize) Refused) → String
  | .error e => e
  | .ok (.Ok v) => accepted (v.val.map (·.val))
  | .ok (.Err (.Proof c)) => s!"Proof(\"{(names.lookup (last c)).getD (last c)}\")"
  | .ok (.Err e) => last e
def onRegistered (f : Files) (id header m : Slice U8) : Slice U8 → String :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  fun o => verdict f.names (Replay.run (registered.api.verify (⟨⟩ : run.Runner Unit) id header m o ()))
def derived (f : Files) (list : Keys) : Except String (ByteArray × ByteArray) :=
  letI : Ext := ⟨sha, f.terms, f.constants⟩
  do
    let .Ok t ← Replay.run (registered.derive.KeyTable.derive (⟨⟩ : run.Runner Unit) list ()) | throw "derive refused"
    pure (ofArray t.id, ofVec (← Replay.run t.header.bytes))
end aggregate_flat_verify_registered

def digest (b : ByteArray) : Except String ByteArray :=
  ofArray <$> run (mldsa.keccak.Xof.shake256 >>= (·.with (slice b)) >>= (·.digest32))
/-- The key at an index, from the seed that the crate's tests fix. -/
def key (i : Nat) : Except String ByteArray := do
  let seed ← digest ("harness/seed".toUTF8 ++ ⟨.replicate 8 0⟩ ++ s!"vectors/flat/key/{i}".toUTF8)
  let (_, pk, _) ← run (mldsa.sign.keygen .MlDsa65 (array _ seed) (slice ⟨.replicate 1952 0⟩) (slice ⟨.replicate 4032 0⟩))
  pure (ofSlice pk)
/-- The counts of keys and signers of a set. -/
def counts (set : String) : Nat × Nat :=
  if set.endsWith "-12" then (12, 9) else if set.endsWith "-256" then (256, 171) else if set = "unrounded" then (1024, 1024)
  else (64, 43)
def flipped (b : ByteArray) (i : Nat) (mask : UInt8) : ByteArray := b.set! i (b[i]! ^^^ mask)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["sha512", path] =>
    IO.println (hex (Sha512.hash (← IO.FS.readBinFile path).toList))
    return 0
  | dir :: build :: set :: mode =>
    let crate := s!"{dir}/flat-verify" ++ (if build = "142" then "" else "-" ++ build)
    let lines := (← IO.FS.lines s!"{crate}/vectors/{set}.txt").toList.filterMap fun l =>
      match l.splitOn " = " with | [a, b] => some (a, b) | _ => none
    let value := fun (label : String) => unhex ((lines.lookup label).getD "")
    let names := (← IO.FS.lines s!"{dir}/flat-verify/src/check.rs").toList.filterMap fun l =>
      match l.trimAscii.toString.splitOn " => \"" with
      | [a, b] => some ((a.drop 6).toString, (b.dropEnd 2).toString)
      | _ => none
    let terms ← IO.FS.readBinFile s!"{dir}/flat-verify/tables/slot-terms.dat"
    let terms := match mode with | ["spoil", n] => flipped terms n.toNat! 1 | _ => terms
    let f : Files := ⟨slice terms, slice (← IO.FS.readBinFile s!"{dir}/flat-verify/tables/slot-constants.dat"), names⟩
    let (n, s) := counts set
    let made ← IO.ofExcept (((List.range n).map fun i => Task.spawn fun _ => key (if n = 12 ∧ i = 11 then 0 else i)).mapM (·.get))
    if (← IO.ofExcept (digest (made.foldl (· ++ ·) .empty))).data ≠ (value "keys digest").data then
      throw (.userError "the keys differ")
    let keys : Keys := sliceOf (made.map (array _))
    let m := slice (value "message")
    let (id, header) := (slice (value "id"), slice (value "header"))
    let check ← IO.ofExcept <| match build, (set.splitOn "-12").head! with
      | "142", "no-digest" => aggregate_flat_verify.onHeld f .NoDigest keys m
      | "142", "no-digest-small" => aggregate_flat_verify.onHeld f .NoDigestSmall keys m
      | "142", "digest" | "142", "unrounded" => aggregate_flat_verify.onHeld f .WithDigest keys m
      | "142", _ => aggregate_flat_verify.onHeld f .WithDigestSmall keys m
      | "203", "whole" => aggregate_flat_verify_203.onHeld f .Whole keys m
      | "203", "half" => aggregate_flat_verify_203.onHeld f .Half keys m
      | "203", _ => pure (aggregate_flat_verify_203.onRegistered f id header m)
      | _, _ => pure (aggregate_flat_verify_registered.onRegistered f id header m)
    let object ← IO.FS.readBinFile s!"{crate}/data/{set}.dat"
    let first := fun (v : String) => (v.splitOn "), ").head! ++ (if (v.splitOn "), ").length > 1 then ")" else "")
    let mut rows := [("object", object, accepted ((List.range s).map (· * n / s)))]
    if mode = [] then
      for (label, rest) in lines do
        match label.splitOn " " with
        | ["xor", i, mask] =>
          let want := if rest.startsWith "Proof" then first rest else (rest.splitOn ", ").head!
          rows := (label, flipped object i.toNat! mask.toNat!.toUInt8, want) :: rows
        | ["forged", cheat] =>
          rows := (label, ← IO.FS.readBinFile s!"{crate}/data/{set}-{cheat}.dat", first (rest.drop 65).toString) :: rows
        | _ => pure ()
    let runs := rows.reverse.map fun (label, o, want) => (label, want, Task.spawn fun _ => check (slice o))
    let mut wrong := 0
    for (label, want, got) in runs do
      if got.get ≠ want then
        wrong := wrong + 1
        IO.println s!"fail\t{label}\t{got.get}"
    if mode = ["derive"] then
      let (i, h) ← IO.ofExcept (if build = "203" then aggregate_flat_verify_203.derived f keys
        else aggregate_flat_verify_registered.derived f keys)
      IO.println s!"derived\t{hex i}"
      if i.data ≠ (value "id").data ∨ h.data ≠ (value "header").data then
        wrong := wrong + 1
        IO.println "fail\tderive"
    IO.println s!"{build} {set}: rows {runs.length} wrong {wrong}"
    return if wrong = 0 then 0 else 1
  | _ => return 1
