import Rust.Mqom.Funs
import Rust.Rounds.Funs
/-! The program of build.sh. With a file as its argument, it runs the translation on the lines that src/main.rs prints, and compares each result. -/
open Aeneas Aeneas.Std mqom
open tf_core.gf128 (Gf128)

/-- Cases run in a monad of their own, since Aeneas gives `do` a narrower form at `Result`. -/
abbrev M := Except String
instance : MonadLift Result M :=
  ⟨fun r => match r.match with | .ok v => .ok v | .vis (.fail .undef) _ => .error "undefined" | .vis .. => .error "panic" | .div => .error "div"⟩

abbrev Bytes := List U8
def word (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨.ofNat _ n⟩
def number (b : Bytes) : Nat := b.foldr (fun x n => 256 * n + x.val) 0
def bytes (k n : Nat) : Bytes := (List.range k).map fun i => word _ (n / 256 ^ i)
def slice {α : Type} (l : List α) : M (Slice α) := if h : l.length ≤ Usize.max then pure (.from l h) else throw "shape"
def array {α : Type} (n : Usize) (l : List α) : M (Std.Array α n) := if h : l.length = n.val then pure (.from l h) else throw "shape"
def chunks {α : Type} (k : Nat) (l : List α) : List (List α) := (List.range (l.length / k)).map fun i => (l.drop (k * i)).take k
def arrays {α : Type} (n : Usize) (l : List α) : M (Slice (Std.Array α n)) := do slice (← (chunks n.val l).mapM (array n))
def words (ty : UScalarTy) (k : Nat) (b : Bytes) : List (UScalar ty) := (chunks k b).map fun w => word _ (number w)
def shorts (b : Bytes) : M (Slice U16) := slice (words _ 2 b)
def sizes (b : Bytes) : M (Slice Usize) := slice (words _ 8 b)
def size (b : Bytes) : Usize := word _ (number b)
def block (b : Bytes) : Gf128 := ⟨.ofNat _ (number b)⟩
def blockList (b : Bytes) : List Gf128 := (chunks 16 b).map block
def blockSlice (b : Bytes) : M (Slice Gf128) := slice (blockList b)
def ofWords {ty : UScalarTy} (k : Nat) (l : List (UScalar ty)) : Bytes := l.flatMap fun x => bytes k x.val
def ofBlocks (l : List Gf128) : Bytes := l.flatMap fun x => bytes 16 x.val.toNat
def flat {α : Type} {n : Usize} (v : alloc.vec.Vec (Std.Array α n)) : List α := v.val.flatMap (·.val)
def ofParams (p : params.Params) : Bytes :=
  [p.tau.val, p.depth.val, (match p.field with | .Gf256 => 0 | .Gf65536 => 1), p.grinding.val].map (word _)
def toParams (b : Bytes) : params.Params :=
  ⟨size [b[0]!], size [b[1]!], if b[2]!.val = 0 then .Gf256 else .Gf65536, word _ b[3]!.val⟩
def ofChallenge : Option challenge.Challenge → List Bytes
  | none => []
  | some c => [c.id.val, bytes 4 c.nonce.val, ofWords 8 c.hidden.val]
def publicKey (p : params.Params) (b : Bytes) : M keys.PublicKey := do keys.PublicKey.from_bytes p (← array _ b)
def secretKey (p : params.Params) (b x : Bytes) : M keys.SecretKey := do pure ⟨← publicKey p b, ← array _ x⟩

namespace Rounds
open mqom_threshold
abbrev Outcome (α : Type) := core.result.Result α tf_net.error.Error
def shown {α : Type} (o : Outcome α) (f : α → M (List Bytes)) : M (List Bytes) :=
  match o with
  | .Ok a => f a
  | .Err (.Io _) => pure [[0#u8]]
  | .Err (.Abort s) => pure [[1#u8], Slice.val s]
  | .Err (.Refused s) => pure [[2#u8], Slice.val s]
def sources : M (Std.Array (Slice U8) 2#usize) := array _ [toStr "first", toStr "the second"]
def set (b : Bytes) : U32 := word _ (number b)
def share (p : params.Params) (b : Bytes) : M key.KeyShare := do
  pure ⟨← publicKey p (b.take 64), ← array _ ((b.drop 64).take 32), size [b[96]!], size [b[97]!], b[98]!,
    ← array _ (blockList ((b.drop 99).take 64)), ⟨← arrays _ (b.drop 163)⟩⟩
def store (owner record : Bytes) (fails below : U8) : M (tf_threshold.store.Store Unit) := do
  let (owner, record) := (← array _ owner, ← slice record)
  pure { owner _ := .ok (if fails.val % 2 = 0 then .Ok owner else .Err (.Io (0 : Nat)))
         insert _ _ := .ok (.Ok ())
         read _ _ := .ok (if fails.val / 2 % 2 = 0 then .Ok ⟨record⟩ else .Err (.Refused (toStr "absent")))
         bind _ sid d := .ok (if sid.val[0]!.val ^^^ d.val[0]!.val ≤ below.val then .Ok () else .Err (.Refused (toStr "bound"))) }
def ticket (b : Bytes) : M sign.Ticket := do pure ⟨← array _ (blockList (b.take 64)), block (b.drop 64)⟩
def shares (l : List Bytes) : M (Slice sharing.Share) := do slice (← l.mapM fun b => do pure ⟨b[0]!, ⟨← blockSlice b.tail⟩⟩)
def ofShare (x : sharing.Share) : M (List Bytes) := pure [[x.party], ofBlocks x.values.val]
def matrix (b : Bytes) : M tf_core.bits.BitMatrix := do tf_core.bits.BitMatrix.from_elements (← blockSlice b)

def answer (p : params.Params) : String → List Bytes → M (List Bytes)
  | "consent", [k, owner, record, [fails, below], sid, m, q] => do
    shown (← sign.consent (← store owner record fails below) (← share p k) () (← sources) (← array _ sid) (set q) (← slice m)) ofShare
  | "release", [k, owner, record, [fails, below], sid, m, x] => do
    shown (← sign.release (← store owner record fails below) (← share p k) () (← sources) (← array _ sid) (← slice m) (← ticket x))
      (ofShare ·.1)
  | "record", [k, sid, b] => do
    shown (← record.Record.from_bytes (← share p k) (← sources) (← array _ sid) (← slice b)) fun r => do
      pure [(← r.to_bytes (← sources) (← array _ sid)).val]
  | "tickets", k :: b :: m :: _ :: l => do
    let k ← publicKey p k
    shown (← presign.Presignature.from_bytes k (← slice b)) fun x => do
      shown (← coordinator.Presignature.tickets x k (← slice m) (← shares l)) fun v =>
        pure (v.val.map fun t => ofBlocks (t.a.val ++ [t.mac]))
  | "combine", k :: b :: m :: t :: l => do
    let k ← publicKey p k
    shown (← presign.Presignature.from_bytes k (← slice b)) fun x => do
      shown (← coordinator.Presignature.combine x k (← slice m) (← ticket t) (← shares l)) fun v => do pure [v.val, (← x.to_bytes).val]
  | "summands", [k, q] => do pure [ofBlocks (← (← share p k).summands (set q)).val]
  | "of_trees", [s] => do
    let (sums, x, u) ← line.of_trees p (← arrays _ (blockList s))
    pure [ofBlocks sums.val, x.val, ofBlocks u.val]
  | "batched", [m, z₀, z₁] => do
    let rows (z : Bytes) : M _ := do tf_core.bits.BitMatrix.from_bytes (word _ (z.length / 32)) 256#usize (← slice z)
    let m ← (chunks (2 * (← p.eta).val * (← p.equations).val) m).mapM fun x => do pure (⟨← shorts x⟩ : alloc.vec.Vec U16)
    pure [ofBlocks (← presign.batched p p.field (← slice m) (← rows z₀) (← rows z₁)).val]
  | "label", [k] => do pure [(← key.label (← publicKey p k)).val]
  | "tagged", fields => do
    let (first, x) ← (← tf_core.shake.tagged_hash (toStr "é") (← slice (← fields.mapM slice))).bytes 130#usize
    pure [first.val, (← x.fill (← slice (.replicate 200 0#u8))).2.val]
  | "equal", [a, b] => do pure [[if ← tf_core.ct.eq (← slice a) (← slice b) then 1#u8 else 0#u8]]
  | "set", [q, t, sid] => do
    let has ← [0, 5, 31, 32, 37, 255].mapM fun i => tf_threshold.parties.PartySet.contains (set q) (word _ i)
    pure [(← members (set q)).val, bytes 1 (← tf_threshold.parties.PartySet.len (set q)).val, has.map (if · then 1#u8 else 0#u8),
      bytes 4 (← rule.allotted (← array _ sid) ⟨set q, size t⟩).val]
  | "deal", [q, [t, rows], values] => do
    let s : sharing.Sharing := ⟨set q, size [t]⟩
    let values ← (List.range ((← tf_threshold.parties.PartySet.len s.holders).val + 1)).mapM fun i => do
      pure (⟨← slice (((blockList values).drop (rows.val * i)).take rows.val)⟩ : alloc.vec.Vec Gf128)
    let w ← s.weights
    pure [ofBlocks w.val, ofBlocks (← s.corrections w.deref (← slice values)).val]
  | "shares", [x, y, [c]] => do pure [ofBlocks (← key.shares (← blockSlice x) (← blockSlice y) c).val]
  | "children", [x, y, _] => do pure [ofBlocks (← forest.children (← blockSlice x) (← blockSlice y)).val]
  | "psi", [x, _, _] => do pure [ofBlocks (← (← forest.psi (← matrix x)).to_elements).val]
  | "left_sums", [x, _, c] => do pure [ofBlocks (← (← forest.left_sums (← matrix x) (size c)).to_elements).val]
  | "decode", [y] => do shown (← decode (← slice y)) fun v => do pure [(← encode v.deref).val]
  | "factors", [rows, side] => do pure [ofBlocks (← key.factors (← array _ (blockList rows)) (size side)).val]
  | "coefficients", [a, masked, products, keys] => do
    pure [ofBlocks (← presign.coefficients (← blockSlice a) (← array _ (blockList masked)) (← blockSlice products)
      (← arrays _ (blockList keys))).val]
  | _, _ => throw "shape"
end Rounds

def answer (p : params.Params) : String → List Bytes → M (List Bytes)
  | "sets", [] => pure [ofParams params.FAST, ofParams params.SHORT]
  | "sizes", [] => do
    pure [ofWords 8 [← p.equations, ← p.eta, ← p.table_rows, ← p.signature_bytes, ← presignature.Public.bytes p],
      ofWords 8 [← p.field.bits, ← p.field.nibbles, ← p.leaves]]
  | "embed", [b] => do pure [ofWords 2 (← b.mapM fun x => field.embed x), ofWords 2 (← field.embed_all (← slice b)).val]
  | "mul", [b] => do pure [ofWords 2 [← p.field.mul (word _ (number (b.take 2))) (word _ (number (b.drop 2)))]]
  | "dot", [a, b] => do pure [ofWords 2 [← p.field.dot (← shorts a) (← shorts b)]]
  | "add_products", [s, a, b] => do pure [ofWords 2 (← p.field.add_products (← shorts s) (← shorts a) (← shorts b)).val]
  | "parse", [b] => do pure [ofWords 2 (← p.field.parse (← slice b)).val, (← p.field.serialize (← shorts b)).val]
  | "scale", [f, v] => do pure [ofBlocks [← line.scale p (word _ (number f)) (block v)]]
  | "batch", [m, z] => do pure [ofBlocks [← line.batch p (← shorts m) (← shorts z)]]
  | "point", [i] => do pure [ofWords 2 [← line.point (size i)]]
  | "fold", [s] => do pure [ofBlocks (flat (← line.fold p (← arrays _ (blockList s))))]
  | "line", [f] => do
    let l ← line.Line.new p (← arrays _ (blockList f))
    pure [ofBlocks l.key_sum.val, ofWords 2 l.x0.val, ofBlocks l.u.val]
  | "interleave", [v] => do pure [ofWords 2 (← equations.interleave (← arrays _ (words _ 2 v))).val]
  | "vectors", [c] => do
    let _ ← equations.Vectors.new p.field (← shorts c)
    pure []
  | "key", [salt, b] => do
    let (e, i) := (size (b.take 8), size (b.drop 8))
    let keys ← [.Commit b[8]!, .Derive i, .Expand i].mapM fun u => tree.key (block salt) e u
    pure [ofBlocks [← tree.psi (block salt)], ofBlocks keys]
  | "leaves", [salt, e, l] => do
    pure [ofBlocks (flat (← tree.commit (block salt) (size e) (← blockSlice l))),
      ofBlocks (flat (← tree.streams (block salt) (size e) (← blockSlice l)))]
  | "roots", [salt, master] => do pure [ofBlocks (← tree.roots p (block salt) (block master)).val]
  | "expand", [salt, e, root, delta] => do
    let (leaves, sums) ← tree.expand p (block salt) (size e) (block root) (block delta)
    pure [ofBlocks leaves.val, ofBlocks sums.val]
  | "expand_except", [salt, e, hidden, path, sums] => do
    let (leaves, path) ← tree.expand_except p (block salt) (size e) (size hidden) (← blockSlice path) (number sums = 1)
    pure [ofBlocks leaves.val, ofBlocks path.val]
  | "select", [hidden, table] => do pure [ofBlocks (← tree.select p (← sizes hidden) (← blockSlice table)).val]
  | "message", [m] => do pure [(← hash.message (← slice m)).val]
  | "commitments", [salt, l, c] => do pure [flat (← hash.commitments p (block salt) (← slice l) (← blockSlice c))]
  | "batching_matrix", [d] => do pure [ofWords 2 (← hash.batching_matrix p (← array _ d)).val]
  | "prefix", [key, commitments, answers, hidden, m] => do
    let key ← publicKey p key
    let first ← hash.Prefix.new key (← arrays _ commitments) (← blockSlice answers)
    let again ← hash.Prefix.from_bytes p (← array _ (← first.to_bytes).val)
    let id (x : hash.Prefix) : M Bytes := do pure (← x.signature_id (← array _ (blockList hidden)) (← array _ m)).val
    pure [(← key.to_bytes).val, (← first.to_bytes).val, ← id first, ← id again]
  | "find", [id] => do pure (ofChallenge (← challenge.Challenge.find p (← array _ id)))
  | "derive", [id, nonce] => do pure (ofChallenge (← challenge.Challenge.derive p (← array _ id) (word _ (number nonce))))
  | "public", [key, salt, l, c, commitments, answers] => do
    let x ← presignature.Public.new (← publicKey p key) (block salt) (← slice l) ⟨← blockSlice c⟩ (← arrays _ commitments)
      (← blockSlice answers)
    pure [(← x.to_bytes).val, (← (← presignature.Public.states x).to_bytes).val]
  | "finish", [x, hidden, table, m] => do
    let some x ← presignature.Public.from_bytes p (← slice x) | pure []
    let some s ← presignature.Presignature.finish ⟨x, ← array _ (blockList hidden), ⟨← blockSlice table⟩⟩ (← array _ m) | throw "none"
    pure [(← x.to_bytes).val, s.val]
  | "encode", [x, hidden, id, l, selected] => do
    let some x ← presignature.Public.from_bytes p (← slice x) | throw "none"
    pure [(← x.encode (← array _ (blockList hidden)) ⟨← array _ id, 0x01020304#u32, ⟨← sizes l⟩⟩ (← blockSlice selected)).val]
  | "new", [x, seed] => do
    let key ← keys.SecretKey.new p (← array _ x) (← array _ seed)
    pure [(← (← key.public_key).to_bytes).val, key.x.val]
  | "presign", [key, x, roots, salt] => do
    let s ← (← secretKey p key x).presign (← blockSlice roots) (block salt)
    pure [(← s.public.to_bytes).val, ofBlocks s.hidden.val, ofBlocks s.table.val]
  | "sign", [key, x, master, salt, m] => do pure [(← (← secretKey p key x).sign_with (block master) (block salt) (← slice m)).val]
  | "verify", [key, m, s] => do pure [[if ← (← publicKey p key).verify (← slice m) (← slice s) then 1#u8 else 0#u8]]
  | "first", [pads, digest, quorum, [me], masks] => do
    pure [ofBlocks (← mqom_threshold.answer.first (← blockSlice pads) (← array _ (blockList digest)) (← slice quorum) me
      (← blockSlice masks)).val]
  | "authentic", [key, a, digest, mac] => do
    let valid ← mqom_threshold.answer.authentic (← array _ (blockList key)) (← array _ (blockList a)) (← array _ (blockList digest))
      (block mac)
    pure [[if valid then 1#u8 else 0#u8]]
  | label, arguments => Rounds.answer p label arguments

def labels := ["sets", "sizes", "embed", "mul", "dot", "add_products", "parse", "scale", "batch", "point", "fold", "line",
  "interleave", "vectors", "key", "leaves", "roots", "expand", "expand_except", "select", "message", "commitments",
  "batching_matrix", "prefix", "find", "derive", "public", "finish", "encode", "new", "presign", "sign", "verify",
  "first", "authentic", "consent", "release", "record", "tickets", "combine", "summands", "of_trees", "batched", "label",
  "tagged", "equal", "set", "deal", "shares", "children", "psi", "left_sums", "decode", "factors", "coefficients"]

def unhex (s : String) : Bytes := (chunks 2 (s.toList.drop 1)).map fun p =>
  word _ (p.foldl (fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)
def hex (b : Bytes) : String := "x" ++ .join (b.map fun x => .ofList [(x.val / 16).digitChar, (x.val % 16).digitChar])
def shown : M (List Bytes) → List String | .ok v => v.map hex | .error e => [e]

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines args.head!).toList.map fun l => (l.splitOn " ").filter (· ≠ "")
  let runs := lines.map fun w => (w.head!, Task.spawn fun _ =>
    let arguments := ((w.drop 1).takeWhile (· ≠ ":")).map unhex
    shown (answer (toParams arguments.head!) w.head! arguments.tail) == (w.dropWhile (· ≠ ":")).drop 1)
  for label in labels do
    let mine := runs.filter (·.1 == label)
    IO.println s!"{label} cases {mine.length} differ {mine.countP (!·.2.get)}"
  let bad := runs.countP (!·.2.get) + labels.countP (· ∉ runs.map (·.1))
  IO.println s!"cases {lines.length} faults {bad}"
  return if bad = 0 then 0 else 1
