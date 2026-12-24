import Lang.CDef
import Lang.HeapDef
/-! Statements of C99 as the printer writes them: trees, their runs on the memory of Lang/HeapDef, and their text. Undefined
behaviour, and all that this subset does not cover, is the event fault. -/
namespace Threshold.Lang.C

/-- The pointer name + off to len entries; shown: len is passed too (else it is the declared size of the parameter). -/
structure Span where
  (name : String) (a : Nat) (off len : E) (shown : Bool)
/-- A scalar object; new: it is declared here. -/
structure Obj where
  (name : String) (t : Ty) (x : Nat) (new : Bool)
/-- Of a function: name, whether io is passed, types of the scalars, restrict marks of the arrays, number of objects, local arrays. -/
structure Sig where
  (name : String) (io : Bool) (ps : List Ty) (only : List Bool) (nv : Nat) (locals : List Arr)
inductive S
  | skip | ret
  | seq (a b : S)
  | set (x : Obj) (o : Option B) (e : E)
  | put (name : String) (t : Ty) (a : Nat) (i : E) (o : Option B) (e : E)
  | ite (c : E) (a b : S)
  /-- for (uint64_t i = lo, last = hi; i < last; i++), or with hi in the test -/
  | for (i : String) (x : Nat) (lo hi : E) (last : Option String) (body : S)
  /-- the function ends with return res, if it has a result -/
  | call (f : Sig) (body : S) (res : Option (Ty × E)) (dst : Option Obj) (args : List E) (arrs : List Span)
  | xof (d : Dom) (dst : Span) (parts : List Span)
  | reveal (x : Obj) (e : E)
  | reveals (wide : Bool) (dst src : Span)
  | patch (dst src : Span)
  | commit (pub sec : Span)
  | reply (a b : Span)

/-- The content of an object without a value: no type holds it. -/
def junk : Nat := 2 ^ 128
def Obj.enter (x : Obj) (s : St) : St := if x.new then s.set x.x junk else s
/-- The end of a block ends the objects that it declared. -/
def S.leave : S → St → St
  | .seq a b, s => a.leave (b.leave s)
  | .set x .., s | .reveal x _, s | .call _ _ _ (some x) .., s => x.enter s
  | _, s => s
def apart (r q : Region) : Bool := r.a != q.a || r.len == 0 || q.len == 0 || r.off + r.len ≤ q.off || q.off + q.len ≤ r.off

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)
def defined {α : Type} : Option α → OptionT m α | some v => pure v | none => do emit .fault; failure
/-- What is shown, as words. -/
def tell (l : List (Option Int)) : OptionT m Unit := emit (.leak (l.map (·.elim 0 fun v => 2 * v.natAbs + if v < 0 then 0 else 1)))
/-- A value that shows itself: a condition, an index, an offset, a length. -/
def E.open (s : St) (e : E) : OptionT m Int := do tell emit (e.eval s :: e.shows s); defined emit (e.eval s)
def store (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : OptionT m Int := do
  tell emit (e.shows s ++ o.elim [] (·.shows t.up e.ty.up (some x) (e.eval s)))
  defined emit (stored s t x o e)
def Span.place (ρ : Places) (s : St) (y : Span) : OptionT m Region := do
  let o ← y.off.open emit (ρ.view s)
  let n ← y.len.open emit (ρ.view s)
  check emit (0 ≤ o ∧ 0 ≤ n ∧ o + n ≤ (ρ.at y.a).len)
  pure (ρ.ptr ⟨y.a, o.toNat, n.toNat⟩)
/-- Test, body and i++, where the counter x holds k. The subset has no body that changes the counter and no counter that wraps. -/
def rounds (x : Nat) (test : St → OptionT m Int) (body : St → OptionT m St) (k : Nat) (s : St) : OptionT m St := do
  if (← test s) = 0 then pure (s.set x junk) else
    let s ← body s
    if s.var x = k ∧ k + 1 < 2 ^ 64 then rounds x test body (k + 1) (s.set x (k + 1)) else defined emit none
termination_by 2 ^ 64 - k
def copied (ρ : Places) (s : St) (dst src : Span) : OptionT m (Region × St) := do
  let q ← src.place emit ρ s
  let r ← { dst with len := src.len }.place emit ρ s
  check emit (apart r q)
  pure (r, copy r q s)

/-- top: in the body of an entry. -/
def S.exec : S → Bool → Places → St → OptionT m St
  | .skip, _, _, s => pure s
  | .ret, top, _, _ => do check emit top; failure
  | .seq a b, top, ρ, s => do b.exec top ρ (← a.exec top ρ s)
  | .set x o e, _, ρ, s => do pure (s.set x.x (← store emit (ρ.view (x.enter s)) x.t (s.var x.x) o e).toNat)
  | .put _ t a i o e, _, ρ, s => do
    let j ← i.open emit (ρ.view s)
    check emit (0 ≤ j ∧ j < (ρ.at a).len)
    let v ← store emit (ρ.view s) t (rd ((ρ.view s).arr a) j.toNat) o e
    pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j.toNat) v.toNat))
  | .ite c a b, top, ρ, s => do
    if (← c.open emit (ρ.view s)) = 0 then pure (b.leave (← b.exec top ρ s)) else pure (a.leave (← a.exec top ρ s))
  | .for i x lo hi last body, top, ρ, s => do
    let k := (← store emit (ρ.view (s.set x junk)) .u64 0 none lo).toNat
    let s := s.set x k
    let hi ← if last.isSome then (do pure (.cast .u64 (.lit (← store emit (ρ.view s) .u64 0 none hi).toNat))) else pure hi
    rounds emit x (fun s => (E.bin .lt (.var i .u64 x) hi).open emit (ρ.view s)) (fun s => do pure (body.leave (← body.exec top ρ s))) k s
  | .call f body res dst args arrs, _, ρ, s => do
    let s := dst.elim s (·.enter s)
    tell emit (E.showsAll (ρ.view s) args)
    let vs ← defined emit (E.pass (ρ.view s) f.ps args)
    let rs ← arrs.mapM (Span.place emit ρ s)
    check emit (rs.length = f.only.length ∧ (rs.zipIdx.zip f.only).all fun ((r, j), only) => !only || rs.zipIdx.all fun (q, k) => j == k || apart r q)
    let ρ' : Places := rs ++ fresh s.arrs.size f.locals
    let t ← body.exec false ρ' ⟨(vs ++ .replicate (f.nv - vs.length) junk).toArray, s.arrs ++ (f.locals.map fun l => zeros (l.size.getD 0)).toArray⟩
    tell emit (res.elim [] (·.2.shows (ρ'.view t)))
    let v ← defined emit (res.mapM fun (r, e) => stored (ρ'.view t) r 0 none e)
    let s : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩
    match dst with
    | some x => pure (s.set x.x (← defined emit (v >>= x.t.conv)).toNat)
    | none => pure s
  | .xof d dst parts, _, ρ, s => do
    let rs ← parts.mapM (Span.place emit ρ s)
    let r ← dst.place emit ρ s
    pure (s.write r (← OptionT.lift (Threshold.xof ask d (rs.flatMap fun r => (s.read r).toList) r.len)).toArray)
  | .reveal x e, _, ρ, s => do
    let v ← store emit (ρ.view (x.enter s)) .u64 0 none e
    emit (.reveal [v.toNat])
    pure (s.set x.x (← defined emit (x.t.conv v)).toNat)
  | .reveals _ dst src, _, ρ, s => do let (r, s) ← copied emit ρ s dst src; emit (.reveal (s.read r).toList); pure s
  | .patch dst src, _, ρ, s => do pure (← copied emit ρ s dst src).2
  | .commit a b, top, ρ, s => do
    check emit top
    emit (.commit ((s.read (← a.place emit ρ s)).toList, (s.read (← b.place emit ρ s)).toList))
    pure s
  | .reply a b, _, ρ, s => do emit (.reply (s.read (← a.place emit ρ s)).toList (s.read (← b.place emit ρ s)).toList); pure s

/-- All events of the body c of an entry with nv objects and these local arrays, on disjoint inputs; leak events hold what is shown. -/
def S.timed (c : S) (nv : Nat) (locals : List Arr) (O : Oracle) (ins : List Bytes) : Events :=
  ((c.exec (askO O) keepAll true (ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length locals)
    ⟨.replicate nv junk, (ins.map (·.toArray) ++ locals.map fun l => zeros (l.size.getD 0)).toArray⟩).run.run []).2

def Span.ptr (y : Span) : String := match y.off with | .lit 0 => y.name | off => s!"{y.name} + {wrap (off.level < 13) off.text}"
def Span.text (y : Span) : String := if y.shown then s!"{y.ptr}, {y.len.text}" else y.ptr
def Obj.text (x : Obj) : String := if x.new then s!"{x.t.text} {x.name}" else x.name
def sign (o : Option B) : String := (o.map (·.text.1)).getD "" ++ "="
def domName : Dom → String | .shake256 => "PROG_SHAKE256" | .shake128 => "PROG_SHAKE128" | .cshake => "PROG_CSHAKE"
def commas (l : List String) : String := ", ".intercalate l
/-- Lines at indentation d. -/
def S.lines (d : String) : S → List String
  | .skip => []
  | .ret => [d ++ "return;"]
  | .seq a b => a.lines d ++ b.lines d
  | .set x o e => [s!"{d}{x.text} {sign o} {e.text};"]
  | .put n _ _ i o e => [s!"{d}{n}[{i.text}] {sign o} {e.text};"]
  | .ite c a b =>
    let l := b.lines (d ++ "  ")
    [s!"{d}if ({c.text}) \{"] ++ a.lines (d ++ "  ") ++ match b, b.lines d with
      | .ite .., x :: xs => s!"{d}} else {x.drop d.length}" :: xs
      | _, _ => (if l.isEmpty then [] else s!"{d}} else \{" :: l) ++ [d ++ "}"]
  | .for i _ lo hi last body =>
    let head := match last with | some n => s!"{lo.text}, {n} = {hi.text}; {i} < {n}" | none => s!"{lo.text}; {i} < {wrap (hi.level ≤ 10) hi.text}"
    [s!"{d}for (uint64_t {i} = {head}; {i}++) \{"] ++ body.lines (d ++ "  ") ++ [d ++ "}"]
  | .call f _ _ dst args arrs =>
    [s!"{d}{dst.elim "" (·.text ++ " = ")}{f.name}({commas ((if f.io then ["io"] else []) ++ args.map (·.text) ++ arrs.map (·.text))});"]
  | .xof dm y ys =>
    let parts := if ys.isEmpty then "0, 0" else
      s!"(const uint8_t *const[])\{{commas (ys.map (·.ptr))}}, (const uint64_t[])\{{commas (ys.map (·.len.text))}}"
    [s!"{d}prog_xof({domName dm}, {y.text}, {ys.length}, {parts});"]
  | .reveal x e => [s!"{d}{x.text} = ({x.t.text})reveal64(io, {e.text});"]
  | .reveals wide y z => [s!"{d}reveal{if wide then "32" else ""}(io, {y.ptr}, {z.text});"]
  | .patch y z => [s!"{d}patch({y.ptr}, {z.text});"]
  | .commit y z => [s!"{d}if (!commit(io, {y.text}, {z.text})) return;"]
  | .reply y z => [s!"{d}io->reply(io->ctx, {y.text}, {z.text});"]

end Threshold.Lang.C
