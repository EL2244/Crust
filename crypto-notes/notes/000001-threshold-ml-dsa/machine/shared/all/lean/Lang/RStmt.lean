import Lang.RDef
import Lang.HeapDef
/-! Statements of Rust as the printer writes them: trees, their runs on the memory of Lang/HeapDef (a borrow is a reference to a
part of a block), and their text. A panic, and all that this subset does not cover, is the event fault. -/
namespace Threshold.Lang.Rust

/-- The array itself; part(a, off), whose length n is that of the parameter; cut(a, off, len). -/
inductive Kind | whole | part (n : Nat) | cut
/-- A borrow of array a, written ref. out: mutable. early: offset, length are bound by let before the call. -/
structure Span where
  (ref : String) (a : Nat) (out : Bool) (kind : Kind) (off len : E) (early : Bool × Bool)
/-- A variable; new: it is declared here, mutable or not. -/
structure Obj where
  (name : String) (t : Ty) (x : Nat) (new mutable : Bool)
/-- Of a function: name, whether io is passed, types of the scalars, number of variables, local arrays. -/
structure Sig where
  (name : String) (io : Bool) (ps : List Ty) (nv : Nat) (locals : List Arr)
inductive S
  | skip | ret
  | seq (a b : S)
  | set (x : Obj) (o : Option B) (e : E)
  | put (name : String) (t : Ty) (a : Nat) (i : E) (o : Option B) (e : E)
  | ite (c : E) (a b : S)
  | for (i : String) (x : Nat) (lo hi : E) (body : S)
  /-- the function ends with the value res, if it has a result; else dst gets 0 -/
  | call (f : Sig) (body : S) (res : Option (Ty × E)) (dst : Option Obj) (args : List E) (arrs : List Span)
  | xof (d : Dom) (dst : Span) (parts : List Span)
  | reveal (x : Obj) (e : E)
  | reveals (f : String) (dst src : Span)
  | patch (dst src : Span)
  | commit (pub sec : Span)
  | reply (a b : Span)

/-- The content of a variable that is not in scope: no type holds it. -/
def junk : Nat := 2 ^ 128
def Obj.enter (x : Obj) (s : St) : St := if x.new then s.set x.x junk else s
/-- The end of a block ends the variables that it declared. -/
def S.leave : S → St → St
  | .seq a b, s => a.leave (b.leave s)
  | .set x .., s | .reveal x _, s | .call _ _ _ (some x) .., s => x.enter s
  | _, s => s

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)
def defined {α : Type} : Option α → OptionT m α | some v => pure v | none => do emit .fault; failure
/-- What is shown, as words. -/
def tell (l : List (Option Nat)) : OptionT m Unit := emit (.leak (l.map (·.elim 0 (· + 1))))
/-- A value that shows itself: a condition, an index, a bound, an offset, a length. -/
def E.open (s : St) (t : Ty) (e : E) : OptionT m Nat := do tell emit (e.eval s t :: e.shows s); defined emit (e.eval s t)
def store (s : St) (t : Ty) (x : Nat) (o : Option B) (e : E) : OptionT m Nat := do
  tell emit (e.shows s ++ o.elim [] (·.shows t (some x) (e.eval s t)))
  defined emit (stored s t x o e)
def Span.place (ρ : Places) (s : St) (y : Span) : OptionT m Region :=
  match y.kind with
  | .whole => pure (ρ.at y.a)
  | k => do
    let o ← y.off.open emit (ρ.view s) .u64
    let n ← match k with | .part n => pure n | _ => y.len.open emit (ρ.view s) .u64
    check emit (o ≤ (ρ.at y.a).len ∧ n ≤ (ρ.at y.a).len - o)
    pure (ρ.ptr ⟨y.a, o, n⟩)
/-- dst.copy_from_slice(src) -/
def copied (ρ : Places) (s : St) (dst src : Span) : OptionT m (Region × St) := do
  let r ← dst.place emit ρ s
  let q ← src.place emit ρ s
  check emit (r.len = q.len ∧ dst.a ≠ src.a)
  pure (r, copy r q s)

/-- top: in the body of an entry. -/
def S.exec : S → Bool → Places → St → OptionT m St
  | .skip, _, _, s => pure s
  | .ret, top, _, _ => do check emit top; failure
  | .seq a b, top, ρ, s => do b.exec top ρ (← a.exec top ρ s)
  | .set x o e, _, ρ, s => do pure (s.set x.x (← store emit (ρ.view (x.enter s)) x.t (s.var x.x) o e))
  | .put _ t a i o e, _, ρ, s => do
    let j ← i.open emit (ρ.view s) .usize
    check emit (j < (ρ.at a).len)
    let v ← store emit (ρ.view s) t (rd ((ρ.view s).arr a) j) o e
    pure (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v))
  | .ite c a b, top, ρ, s => do
    if (← c.open emit (ρ.view s) .bool) = 0 then pure (b.leave (← b.exec top ρ s)) else pure (a.leave (← a.exec top ρ s))
  | .for _ x lo hi body, top, ρ, s => do
    let l ← lo.open emit (ρ.view s) .u64
    let h ← hi.open emit (ρ.view s) .u64
    check emit (hi.ty = some .u64)
    pure ((← loop (fun k s => do pure (body.leave (← body.exec top ρ (s.set x k)))) (h - l) l s).set x junk)
  | .call f body res dst args arrs, _, ρ, s => do
    let s := dst.elim s (·.enter s)
    tell emit (E.showsAll (ρ.view s) args)
    let vs ← defined emit (E.pass (ρ.view s) (f.ps.map (·, false)) args)
    let rs ← arrs.mapM (Span.place emit ρ s)
    let ρ' : Places := rs ++ fresh s.arrs.size f.locals
    let t ← body.exec false ρ' ⟨(vs ++ .replicate (f.nv - vs.length) junk).toArray, s.arrs ++ (f.locals.map fun l => zeros (l.size.getD 0)).toArray⟩
    tell emit (res.elim [] (·.2.shows (ρ'.view t)))
    let v ← defined emit (res.mapM fun (r, e) => e.eval (ρ'.view t) r)
    check emit (dst.all fun x => res.all fun r => widens r.1 x.t)
    let s : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩
    pure (dst.elim s fun x => s.set x.x (v.getD 0))
  | .xof d dst parts, _, ρ, s => do
    let r ← dst.place emit ρ s
    let rs ← parts.mapM (Span.place emit ρ s)
    pure (s.write r (← OptionT.lift (Threshold.xof ask d (rs.flatMap fun r => (s.read r).toList) r.len)).toArray)
  | .reveal x e, _, ρ, s => do
    tell emit (e.shows (ρ.view (x.enter s)))
    let v ← defined emit (e.eval (ρ.view (x.enter s)) .u64)
    emit (.reveal [v])
    pure (s.set x.x (v % x.t.lim))
  | .reveals _ dst src, _, ρ, s => do let (r, s) ← copied emit ρ s dst src; emit (.reveal (s.read r).toList); pure s
  | .patch dst src, _, ρ, s => do pure (← copied emit ρ s dst src).2
  | .commit a b, top, ρ, s => do
    check emit top
    emit (.commit ((s.read (← a.place emit ρ s)).toList, (s.read (← b.place emit ρ s)).toList))
    pure s
  | .reply a b, _, ρ, s => do emit (.reply (s.read (← a.place emit ρ s)).toList (s.read (← b.place emit ρ s)).toList); pure s

/-- All events of the body c of an entry with nv variables and these local arrays; leak events hold what is shown. -/
def S.timed (c : S) (nv : Nat) (locals : List Arr) (O : Oracle) (ins : List Bytes) : Events :=
  ((c.exec (askO O) keepAll true (ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length locals)
    ⟨.replicate nv junk, (ins.map (·.toArray) ++ locals.map fun l => zeros (l.size.getD 0)).toArray⟩).run.run []).2

/-- The call f on these borrows, after the lets that they need. -/
def apply (f : List String → String) (ys : List Span) : String :=
  let parts := ys.zipIdx.map fun (y, k) =>
    let bind (v : String) (early : Bool) (e : E) := if early then (s!"let {v}{k}_ = {e.text}; ", s!"{v}{k}_") else ("", e.text)
    let (o, n) := (bind "off" y.early.1 y.off, bind "len" y.early.2 y.len)
    let m := if y.out then "_mut" else ""
    match y.kind with
    | .whole => ("", y.ref)
    | .part _ => (o.1, s!"part{m}({y.ref}, {o.2})")
    | .cut => (o.1 ++ n.1, s!"cut{m}({y.ref}, {o.2}, {n.2})")
  let lets := String.join (parts.map (·.1))
  if lets.isEmpty then f (parts.map (·.2)) else s!"\{ {lets}{f (parts.map (·.2))} }"
def Obj.text (x : Obj) : String := if x.new then s!"let {if x.mutable then "mut " else ""}{x.name}: {x.t.text}" else x.name
def sign (o : Option B) : String := (o.map (·.text.1)).getD "" ++ "="
def domain : Dom → String | .shake256 => "Dom::Shake256" | .shake128 => "Dom::Shake128" | .cshake => "Dom::Cshake256"
/-- Lines at indentation d. -/
def S.lines (d : String) : S → List String
  | .skip => []
  | .ret => [d ++ "return;"]
  | .seq a b => a.lines d ++ b.lines d
  | .set x o e => [s!"{d}{x.text} {sign o} {e.text};"]
  | .put n _ _ i o e => [s!"{d}{n}[{i.text}] {sign o} {e.text};"]
  | .ite c a b =>
    let l := b.lines (d ++ "    ")
    [s!"{d}if {c.text} \{"] ++ a.lines (d ++ "    ") ++ match b, b.lines d with
      | .ite .., x :: xs => s!"{d}} else {x.drop d.length}" :: xs
      | _, _ => (if l.isEmpty then [] else s!"{d}} else \{" :: l) ++ [d ++ "}"]
  | .for i _ lo hi body =>
    [s!"{d}for {i} in {wrap (lo.level < 5) lo.text}..{wrap (hi.level < 5) hi.text} \{"] ++ body.lines (d ++ "    ") ++ [d ++ "}"]
  | .call f _ res dst args arrs =>
    let c := apply (fun l => s!"{f.name}({commas ((if f.io then ["io"] else []) ++ args.map (·.text) ++ l)})") arrs
    match dst, res with
    | none, _ => [s!"{d}{c};"]
    | some x, none => [s!"{d}{x.text} = \{ {c}; 0 };"]
    | some x, some r => [s!"{d}{x.text} = {if r.1 = x.t then c else s!"{x.t.text}::from({c})"};"]
  | .xof dm y ys => [s!"{d}{apply (fun l => s!"io.xof({domain dm}, {l.headD ""}, &[{commas l.tail}])") (y :: ys)};"]
  | .reveal x e => [s!"{d}{x.text} = reveal64(io, {e.text}){if x.t = .u64 then "" else s!" as {x.t.text}"};"]
  | .reveals f y z => [s!"{d}{apply (fun l => s!"{f}(io, {commas l})") [y, z]};"]
  | .patch y z => [s!"{d}{apply (fun l => s!"patch({commas l})") [y, z]};"]
  | .commit y z => [s!"{d}if !{apply (fun l => s!"io.commit({commas l})") [y, z]} \{ return; }"]
  | .reply y z => [s!"{d}{apply (fun l => s!"io.reply({commas l})") [y, z]};"]

end Threshold.Lang.Rust
