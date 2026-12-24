import Small.Glue
import Small.Face
import Small.LowDef
import Small.Image
import Small.X64
import Small.A64
/-! The data that come with an image, their checks, and the leakage of a call. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Ir

/-- A function or stub: its part of the image, the number of its operations, and the hints. -/
structure Piece where
  (part count hints : Nat)
/-- An entry: its part, the number of its operations, and its workspace w + w'. -/
structure Gate where
  (part count w w' : Nat)
/-- Keys are key name for procedures, bodies of entries, tables and hash functions, and 1 and 2 for the stubs. Each part of code ends
with span bytes that are not code. hooks: key, place, function, number of parts. tabs: part of each table. -/
structure Data where
  T : Target
  both : Bool
  parts : List (Nat × Nat)
  stack : Nat
  hooks : List (Nat × Nat × Dom × Nat)
  info : List (Nat × Info)
  pieces : List (Nat × Piece)
  gates : List (Nat × Gate)
  tabs : List (Nat × Nat)
  gap : List (Nat × Nat)

variable (D : Data) (vec : Proc → Option (Fn × (Dyn → K Unit)))
def Data.image : Image := ⟨unpack D.parts, D.stack, D.hooks.map (·.2)⟩
/-- The place of part k. -/
def Data.off (k : Nat) : Nat := ((D.parts.take k).map (·.1)).sum
def Data.cfg : Cfg := ⟨D.both, D.tabs.map fun t => (t.1, D.off t.2), D.gap, vec⟩
def Data.tbl (f : Nat) : Option Info := D.info.lookup f
/-- Part k holds code. -/
def Data.code {α : Type} (k : Nat) (f : Nat → Nat → Nat → Option α) : Option α :=
  match D.parts[k]? with
  | some (n, v) => force (D.off k) fun a =>
    if v < 2 ^ (8 * n) ∧ (D.T.pushes ∨ a % 4 = 0) ∧ D.image.hooks.all (fun h => h.1 ≤ a || a + n ≤ h.1 + D.T.span) then f a n v else none
  | none => none
def Data.ops (k count : Nat) : Option (Nat × Ops) := D.code k fun a n v => some (a, decodes D.T count n v)
/-- The check of the function q with the key f. -/
def Data.frag (f : Nat) (q : Fn) : Option Frag := do
  let i ← D.tbl f
  let u ← D.pieces.lookup f
  D.code u.part fun a n v => if a = i.at_ ∧ ranked D.tbl i q then walkFn D.tbl i D.T q u.count n v u.hints else none
def Data.hook (f : Nat) : Option (Nat × Dom × Nat) := D.hooks.lookup f
def isOut (f : Nat) : Bool := 1 ≤ f && f ≤ 2
/-- Entries, the procedures that they call, and the hash functions with the procedures that these call, by key. -/
structure Source where
  (E L H : List (Nat × Proc))
variable (S : Source)
def Data.proc (C : Cfg) (L : List (Nat × Proc)) (f : Nat) : Option Fn :=
  (L.lookup f).bind fun p => if inline p.head p.body then none else fnOf C p
/-- The code of the entry or procedure with the key f. -/
def Data.fn (f : Nat) : Option Fn :=
  match S.E.lookup f with
  | some p => (lowFn (D.cfg vec) true p).map (·.1)
  | none => Data.proc (D.cfg vec) S.L f
/-- The code of the hash functions. -/
def Data.hfn (f : Nat) : Option Fn := Data.proc (D.cfg fun _ => none) S.H f
def Data.callee (f : Nat) : Option Callee :=
  if isOut f then some (.out f) else
  match D.hook f with
  | some h => some (.hook h.2.1 h.2.2)
  | none => (D.fn vec S f).map .proc
def Data.frags (f : Nat) : Option Frag :=
  match D.callee vec S f with
  | some (.proc q) => D.frag f q
  | _ => none
def Data.piece (f : Nat) : Option (Nat × Ops) := (D.pieces.lookup f).bind fun u => D.ops u.part u.count
def Data.outs (P : Place) (f : Nat) (fp sp ra : Nat) : K Unit :=
  if isOut f then match D.piece f with
    | some (a, L) => stubLeak D.T P f a L fp sp ra
    | none => pure ()
  else hookLeak P.code ((D.hook f).elim 0 (·.1)) fp sp ra
/-- The number of arguments of an entry with head h that lie on the stack. -/
def onStack (T : Target) (h : Head) : Nat := 2 + (h.params.map fun p => if p.size.isSome then 1 else 2).sum - T.args.length

/-! The checks. -/
/-- The entry or procedure with the key f, if it has code of its own. -/
def Data.fnOk (f : Nat) : Bool :=
  match D.fn vec S f with
  | some q => (D.frag f q).isSome && (D.tbl f).all fun i => (D.image.hooks.lookup i.at_).isNone
  | none => (S.E.lookup f).isNone && (S.L.lookup f).any fun p => inline p.head p.body
def Data.hfnOk (f : Nat) : Bool :=
  match D.hfn S f with
  | some q => (D.frag f q).isSome
  | none => (S.H.lookup f).any fun p => inline p.head p.body
def Data.stubOk (k : Nat) : Bool :=
  match D.tbl k, D.piece k with
  | some i, some (a, L) => a == i.at_ && isStub D.T k a L && (D.image.hooks.lookup a).isNone && 40 ≤ i.room && 16 ≤ i.deep && 100 ≤ i.cost
  | _, _ => false
def Data.hooksOk : Bool := D.hooks.all fun (f, h) =>
  f == key (hasher h.2.1 h.2.2).head.name && D.hook f == some h && D.image.hooks.lookup h.1 == some h.2 && !isOut f &&
    (D.hfn S f).isSome && h.1 < (D.parts.map (·.1)).sum && (D.tbl f).any fun i => i.at_ == h.1 && 24 + 16 * h.2.2 ≤ i.room && 1 ≤ i.cost
def Data.tabOk (t : Table) : Bool :=
  match (D.tabs.lookup (key t.name)).bind (D.parts[·]?) with
  | some (n, v) => t.data.size * nb t.w ≤ n && t.data.toList.all (· < t.w.lim) &&
    v % 2 ^ (8 * (t.data.size * nb t.w)) == t.data.toList.foldr (fun x a => x + t.w.lim * a) 0
  | none => false
def Data.gate (h : Head) : Option (Gate × Nat × Ops) := do
  let g ← D.gates.lookup (key h.name)
  pure (g, ← D.ops g.part g.count)
def Data.gateOk (p : Proc) : Bool :=
  let f := key p.head.name
  match D.tbl f, D.gate p.head with
  | some i, some (g, a, L) => isEntry D.T (onStack D.T p.head) g.w g.w' (burnt D.T D.stack) i.at_ a L && (D.image.hooks.lookup a).isNone &&
      (D.hook f).isNone && !isOut f && i.room ≤ g.w + g.w' && (g.w + g.w') % 16 == 0 && g.w + g.w' < 2 ^ 32 && 128 ≤ i.room &&
      pace D.T * (stored D.T).length + over D.T + i.deep ≤ D.stack && i.cost ≤ 2 ^ 1000 &&
      D.stack % 16 == 0 && 512 ≤ D.stack && D.stack < 2 ^ 19
  | _, _ => false

/-- The source is closed: keys match names, entries are well formed, callees are found, and hash functions show nothing. -/
structure Source.Ok (S : Source) : Prop where
  keys : ∀ x ∈ S.E ++ S.L ++ S.H, x.1 = key x.2.head.name
  entry : ∀ x ∈ S.E, S.E.lookup x.1 = some x.2 ∧ x.2.shape = true ∧ (∃ sc, x.2.body.wf x.2.head true [] [] = .ok sc) ∧
    x.2.head.params.map (·.size.isSome) ∈ [[false, false, false, true], [false, false, false, false]]
  calls : ∀ x ∈ S.E ++ S.L, ∀ q ∈ x.2.body.direct, S.E.lookup (key q.head.name) = none ∧ S.L.lookup (key q.head.name) = some q
  inner : ∀ x ∈ S.H, x.2.body.hashes = [] ∧ ∀ q ∈ x.2.body.direct, S.H.lookup (key q.head.name) = some q
  quiet : ∀ x ∈ S.H, x.2.body.speaks = false ∧ x.2.fine = true
/-- All checks pass. -/
structure Data.Ok : Prop where
  two : D.T = X64.target ∨ D.T = A64.target
  fns : ∀ x ∈ S.E ++ S.L, D.fnOk vec S x.1 = true ∧ isOut x.1 = false ∧ D.hook x.1 = none
  hfns : ∀ x ∈ S.H, D.hfnOk S x.1 = true
  stubs : ∀ k ∈ [1, 2], D.stubOk k = true
  hooks : D.hooksOk S = true
  hashes : ∀ x ∈ S.E ++ S.L, ∀ h ∈ x.2.body.hashes, ∃ a, D.hook (key (hasher h.1 h.2).head.name) = some (a, h)
  hashers : ∀ x ∈ D.hooks, S.H.lookup x.1 = some (hasher x.2.2.1 x.2.2.2)
  tabs : ∀ x ∈ S.E ++ S.L ++ S.H, ∀ t ∈ x.2.tables, D.tabOk t = true
  gates : ∀ x ∈ S.E, D.gateOk x.2 = true

def Data.binary {ε : Type} (code : ε → Proc) : Binary ε :=
  ⟨D.T, D.image, fun e => ((D.gate (code e).head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)⟩
/-- The leakage of the machine from what the entry p shows. -/
def Data.tr (p : Proc) (P : Place) : Tr :=
  match lowFn (D.cfg vec) true p, frameOf (D.cfg vec) true p.head p.body, D.tbl (key p.head.name), D.gate p.head with
  | some (_, flow), some (y, _), some i, some (g, a, ops) =>
    (flow (Dyn.enter ⟨P.code, P.io, 0, []⟩ P.work y P.arr) fun _ => .done).comp
      (entryLeak D.T P (onStack D.T p.head) g.w g.w' D.stack a ops
        (leaks D.T P.code (D.frags vec S) (D.outs P) (i.deep + 1) (key p.head.name)))
  | _, _, _, _ => .done

end Small
