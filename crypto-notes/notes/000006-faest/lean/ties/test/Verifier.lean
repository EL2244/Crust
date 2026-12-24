import FaestRust.Funs
/-! The program of verifier.sh. It runs the translation on the lines that src/bin/verifier.rs prints, and compares each result. -/
open Aeneas Aeneas.Std faest

/-- Cases run in a separate monad, since Aeneas gives `do` a narrower form at `Result`. -/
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
def numbers (l : List Usize) : Bytes := l.flatMap fun x => bytes 4 x.val

def answer (id : Bytes) (label : String) (arguments : List Bytes) : M (List Bytes) := do
  let some p := [params.FAEST_128S, params.FAEST_128F, params.EM_128S, params.EM_128F].find? (·.id = id[1]!) | throw "shape"
  let s : params.Scheme := { params := p, variant := if id[0]! = 0#u8 then .V3 else .Prime }
  let key (b : Bytes) : M keys.PublicKey := do keys.PublicKey.from_bytes s (← array _ b)
  let secret (k x : Bytes) : M (Option keys.SecretKey) := do keys.SecretKey.new s (← array _ k) (← array _ x)
  match label, arguments with
  | "sizes", [] =>
    let vectors ← (List.range p.tau.val).flatMapM fun i => do
      let i := word .Usize i
      pure [(← p.columns i).end, ← p.leaf_node i (word _ ((← p.vector_leaves i).val - 1)), ← p.leaf_index i 3#usize]
    pure [numbers [p.ell, p.t_open, ← p.nodes, ← p.stream_bits, ← p.signature_bytes, ← p.constraints], numbers vectors]
  | "tables", [] =>
    let t ← p.tables
    let matrices ← [t.w_crt, t.w_mask, t.w_tree, t.w_gate, t.f, t.g].mapM fun m => do
      pure (bytes 4 m.rows ++ bytes 4 m.lanes ++ (← m.to_bytes).val)
    pure ((t.moduli.val.flatMap fun x => bytes 4 x.val) :: matrices)
  | "nodes", [b] =>
    let some c ← challenge.Chall3.from_bytes p (← array _ b) | pure []
    let hidden := (← c.hidden_nodes).val.zipIdx.filterMap fun (x, i) => if x then some (word .Usize i) else none
    pure [numbers (← c.revealed_nodes).val, numbers hidden]
  | "parse", [k, m, b] =>
    let some s ← signature.Signature.parse (← key k) (← (← key k).mu (← slice m)) (← slice b) | pure []
    let matrices ← [s.c, s.c_mult, s.d].mapM fun m => do pure (← m.to_bytes).val
    let blocks := [s.u_tilde.val, s.a.val, s.opening.nodes.val].map (·.flatMap fun x => bytes 16 x.val.toNat)
    pure (matrices ++ blocks ++ [s.opening.hidden_commitments.val, s.iv_pre.val, bytes 4 s.ctr.val])
  | "key", [k, x] => do (← secret k x).toList.mapM fun sk => do pure (← (← sk.public_key).to_bytes).val
  | "sign", [k, x, m, rho] =>
    let some sk ← secret k x | throw "shape"
    pure [(← scheme.SecretKey.sign_with sk (← slice m) (← array _ rho)).val]
  | "coins", [k, x, mu, root, iv] =>
    let some sk ← secret k x | throw "shape"
    pure [(← scheme.SecretKey.sign_with_coins sk (← array _ mu) ⟨⟨.ofNat _ (number root)⟩, ← array _ iv⟩).val]
  | "verify", [k, m, b] => pure [[if ← verify.PublicKey.verify (← key k) (← slice m) (← slice b) then 1#u8 else 0#u8]]
  | _, _ => throw "shape"
def labels := ["sizes", "tables", "nodes", "parse", "key", "sign", "coins", "verify"]

def unhex (s : String) : Bytes := (chunks 2 (s.toList.drop 1)).map fun p =>
  word _ (p.foldl (fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)
def hex (b : Bytes) : String := "x" ++ .join (b.map fun x => .ofList [(x.val / 16).digitChar, (x.val % 16).digitChar])
def shown : M (List Bytes) → List String | .ok v => v.map hex | .error e => [e]

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines args.head!).toList.map fun l => (l.splitOn " ").filter (· ≠ "")
  let runs := lines.map fun w => (w.head!, Task.spawn fun _ =>
    let arguments := ((w.drop 1).takeWhile (· ≠ ":")).map unhex
    shown (answer arguments.head! w.head! arguments.tail) == (w.dropWhile (· ≠ ":")).drop 1)
  for label in labels do
    let mine := runs.filter (·.1 == label)
    IO.println s!"{label} cases {mine.length} differ {mine.countP (!·.2.get)}"
  let bad := runs.countP (!·.2.get) + labels.countP (· ∉ runs.map (·.1))
  IO.println s!"cases {lines.length} faults {bad}"
  return if bad = 0 then 0 else 1
