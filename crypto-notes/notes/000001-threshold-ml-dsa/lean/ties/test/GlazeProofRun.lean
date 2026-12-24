import Replay
import Rust.GlazeProver.Funs
/-! GlazeProofRun FILE [NAME]: runs the translated verifier and prover of the crate glaze-proof on a record of glaze_proof_record.rs.
At each level leaf, block_commit and prove must give Rust's bytes. verify takes an honest proof, four changed ones and a cheat,
and each verdict must be Rust's. -/
open Aeneas Aeneas.Std glaze_proof Replay

def numbers (w : Nat) (b : ByteArray) : List Nat :=
  (List.range (b.size / w)).map fun i => (List.range w).foldr (fun k x => 256 * x + b[w * i + k]!.toNat) 0
def arrayOf {α} (n : Usize) (d : α) (l : List α) : Std.Array α n := if h : l.length = n.val then .from l h else .repeat n d
def elements (label : String) : Play (List field.Fp) := do (numbers 8 (← input label)).mapM fun x => call (field.Fp.new (word x))
def ends (label : String) : Play (Std.Array U32 63#usize) := do
  return arrayOf _ 0#u32 ((numbers 4 (← input label)).map fun x => ⟨BitVec.ofNat 32 x⟩)
def code : core.result.Result Unit proof.Refusal → UInt8
  | .Ok _ => 0 | .Err .Malformed => 1 | .Err .Block => 2 | .Err .Grind => 3 | .Err .Opening => 4 | .Err .Relation => 5

def level : Play Unit := do
  let [lambda, hash, salt, lp, rho, queries, eta] := numbers 1 (← input "level") | throw "no level"
  let p : params.Params := ⟨⟨BitVec.ofNat 32 lambda⟩, usize hash, usize salt, 16#usize, usize lp, usize rho, 16#usize, 4#usize,
    13#u32, usize queries, usize eta, 12#u32, 3#usize⟩
  let challenge := arrayOf 256#usize 0#i8 ((numbers 1 (← input "challenge")).map fun x => ⟨BitVec.ofNat 8 x⟩)
  let rotation : Slice I16 := sliceOf ((numbers 2 (← input "rotation")).map fun x => ⟨BitVec.ofNat 16 x⟩)
  let shifts := array 2#usize (← input "shifts")
  let (low, high) := (← ends "low", ← ends "high")
  let toss := arrayOf 4#usize 0#u64 (← elements "link challenge")
  let links := arrayOf 4#usize 0#u64 (← elements "links")
  let [b, half, m0] := numbers 8 (← input "numbers") | throw "no numbers"
  let half ← call (field.Fp.new (word half))
  let context := slice (← input "context")
  let block := array 64#usize (← input "block")
  let opened := sliceOf (← elements "opened")
  expect "leaf" (ofArray (← call (proof.leaf_digest p context 5#u64 opened (sliceOf (List.replicate salt 9#u8)))))
  let statement : Play relation.Statement := do
    let [sent] ← elements "sent" | throw "no score"
    return ⟨slice "party 3".toUTF8, slice "content digest".toUTF8, 5#u64, challenge, rotation, shifts, low, high, toss, sent, links,
      word b, half, word m0, context, block, opened⟩
  let a := arrayOf 257#usize 0#i32 ((numbers 4 (← input "a")).map fun x => ⟨BitVec.ofNat 32 x⟩)
  let kappa := arrayOf 128#usize 0#i32 ((numbers 4 (← input "kappa")).map fun x => ⟨BitVec.ofNat 32 x⟩)
  let [j, j'] := numbers 1 (← input "indices") | throw "no indices"
  let e :: mu ← elements "shares" | throw "no shares"
  let pre : relation.Pre := ⟨a, kappa, ⟨BitVec.ofNat 8 j⟩, ⟨BitVec.ofNat 8 j'⟩, e, arrayOf 4#usize 0#u64 mu⟩
  let [radius] := numbers 4 (← input "radius") | throw "no radius"
  let (blockSeed, seed) := (array 32#usize (← input "block seed"), array 32#usize (← input "seed"))
  let values ← (← must "leaf" (proof.leaf_body p context blockSeed pre)).val.mapM fun x => call (field.Fp.to_u64 x)
  expect "values" ⟨(values.flatMap fun v => (List.range 8).map fun k => (v.val / 256 ^ k).toUInt8).toArray⟩
  expect "commitment" (ofArray (← must "block_commit" (proof.block_commit_body p context blockSeed kappa)))
  let proved ← call (proof.prove_body p (← statement) pre ⟨BitVec.ofNat 32 radius⟩ blockSeed seed)
  expect "proved" (match proved with | .Ok v => ofVec v | .Err _ => .empty)
  for _ in [0:6] do
    let st ← statement
    let verdict := code (← call (proof.verify p st (slice (← input "proof"))))
    IO.eprintln s!"verdict {verdict}"
    expect "verdict" ⟨#[verdict]⟩

def main : List String → IO UInt32 := play (do level; level)
