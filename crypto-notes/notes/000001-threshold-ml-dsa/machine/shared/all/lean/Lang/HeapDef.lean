import Lang.Trace
/-! A second semantics, close to C and Rust: one memory of blocks, and arrays passed by reference. A state holds the variables
of the running procedure and all blocks; ρ gives the place (block, offset, length) of each array of the running procedure. -/
namespace Threshold.Lang

abbrev Places := List Region
def Places.at (ρ : Places) (a : Nat) : Region := ρ.getD a ⟨0, 0, 0⟩
/-- The place of a part of an array. -/
def Places.ptr (ρ : Places) (r : Region) : Region := ⟨(ρ.at r.a).a, (ρ.at r.a).off + r.off, r.len⟩
/-- What the running procedure reads through its references. -/
def Places.view (ρ : Places) (m : St) : St := ⟨m.vars, (ρ.map m.read).toArray⟩
/-- Copies entry by entry, in place. -/
def copy (d s : Region) (m : St) : St :=
  (List.range d.len).foldl (fun m i => m.change d.a (wr · (d.off + i) (rd (m.arr s.a) (s.off + i)))) m
/-- New blocks for local arrays, from block n on. -/
def fresh (n : Nat) (l : List Arr) : Places := l.zipIdx.map fun (a, k) => ⟨n + k, 0, a.size.getD 0⟩

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)

def hexec : Stmt → Places → St → OptionT m St
  | .skip, _, s => pure s
  | .seq a b, ρ, s => do hexec b ρ (← hexec a ρ s)
  | .set x e, ρ, s => do pure (s.set x (← value emit (ρ.view s) e))
  | .put a i e, ρ, s => do
    let j ← shown emit (ρ.view s) i
    let v ← value emit (ρ.view s) e
    check emit (j < (ρ.at a).len)
    pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v))
  | .ite c a b, ρ, s => do if (← shown emit (ρ.view s) c) = 0 then hexec b ρ s else hexec a ρ s
  | .for i lo hi body, ρ, s => do
    let l ← shown emit (ρ.view s) lo
    let h ← shown emit (ρ.view s) hi
    loop (fun k s => hexec body ρ (s.set i k)) (h - l) l s
  | .call h body res x args arrs, ρ, s => do
    let vs ← args.mapM (value emit (ρ.view s))
    let rs ← arrs.mapM (region emit (ρ.view s))
    check emit (h.fits vs.length (rs.map (·.len)))
    let ρ' : Places := rs.map ρ.ptr ++ fresh s.arrs.size h.locals
    let t ← hexec body ρ' ⟨(h.frame vs []).vars, s.arrs ++ (h.frame vs []).arrs⟩
    let v ← value emit (ρ'.view t) res
    let s : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩
    pure (match x with | some x => s.set x v | none => s)
  | .xof d dst parts, ρ, s => do
    let rs ← parts.mapM (region emit (ρ.view s))
    let r ← region emit (ρ.view s) dst
    emit (.hash d (rs.map (·.len)) r.len)
    let y ← OptionT.lift (xof ask d (rs.flatMap fun r => (s.read (ρ.ptr r)).toList) r.len)
    pure (s.write (ρ.ptr r) y.toArray)
  | .reveal x e, ρ, s => do let v ← value emit (ρ.view s) e; emit (.reveal [v]); pure (s.set x v)
  | .reveals dst src, ρ, s => do
    let r ← region emit (ρ.view s) dst
    let r' ← region emit (ρ.view s) src
    check emit (r.len = r'.len)
    let s := copy (ρ.ptr r) (ρ.ptr r') s
    emit (.reveal (s.read (ρ.ptr r)).toList)
    pure s
  | .commit dst src b, ρ, s => do
    let r ← region emit (ρ.view s) dst
    let r' ← region emit (ρ.view s) src
    check emit (r.len = r'.len)
    let s := copy (ρ.ptr r) (ρ.ptr r') s
    emit (.commit ((s.read (ρ.at r.a)).toList, (s.read (ρ.at b)).toList))
    pure s
  | .reply a b, ρ, s => do
    let r ← region emit (ρ.view s) a
    let r' ← region emit (ρ.view s) b
    emit (.reply (s.read (ρ.ptr r)).toList (s.read (ρ.ptr r')).toList)
    pure s
  | .stop, _, _ => failure

/-- One call of an entry. Each input and each local array is a block of its own. -/
def Proc.hrun (p : Proc) (ins : List Bytes) : m Unit := do
  let _ ← OptionT.run do
    check emit (p.head.fits 0 (ins.map (·.length)))
    hexec ask emit p.body (ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals)
      (p.head.frame [] (ins.map (·.toArray)))

/-- All events of one call, with arrays passed by reference. -/
def heapTrace (O : Oracle) (p : Proc) (ins : List Bytes) : Events := ((p.hrun (askO O) keepAll ins).run []).2

end Threshold.Lang
