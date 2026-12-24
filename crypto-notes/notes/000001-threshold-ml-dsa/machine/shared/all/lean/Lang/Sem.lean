import Lang.Syntax
/-! Semantics. Values are natural numbers; none stands for a fault. A statement runs in any monad with an oracle (ask) and a
sink of events (emit), and yields none when the call ends early. -/
namespace Threshold.Lang

abbrev Store := Bytes × Bytes

def rd (a : Array Nat) (i : Nat) : Nat := a.getD i 0
def wr (a : Array Nat) (i v : Nat) : Array Nat := a.setIfInBounds i v
def zeros (n : Nat) : Array Nat := Array.replicate n 0
def slice (a : Array Nat) (off len : Nat) : Array Nat := a.extract off (off + len)
/-- a with b written over it from off on -/
def splice (a : Array Nat) (off : Nat) (b : Array Nat) : Array Nat := (List.range b.size).foldl (fun a i => wr a (off + i) (rd b i)) a
def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def given (p : Prop) [Decidable p] (v : Nat) : Option Nat := if p then some v else none

structure St where
  vars : Array Nat
  arrs : Array (Array Nat)
def St.var (s : St) (x : Nat) : Nat := rd s.vars x
def St.arr (s : St) (a : Nat) : Array Nat := s.arrs.getD a #[]
def St.set (s : St) (x v : Nat) : St := { s with vars := wr s.vars x v }
def St.change (s : St) (a : Nat) (f : Array Nat → Array Nat) : St := { s with arrs := s.arrs.modify a f }

def Op.eval (w : W) (a b : Nat) : Op → Option Nat
  | .add => given (a + b < w.lim) (a + b)
  | .sub => given (b ≤ a) (a - b)
  | .mul => given (a * b < w.lim) (a * b)
  | .shl => given (b < w.bits ∧ a <<< b < w.lim) (a <<< b)
  | .wadd => some ((a + b) % w.lim)
  | .wsub => some ((a + w.lim - b) % w.lim)
  | .wmul => some (a * b % w.lim)
  | .wshl => given (b < w.bits) (a <<< b % w.lim)
  | .mulhi => some (a * b / w.lim)
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shr => given (b < w.bits) (a >>> b)
  | .rotl => given (b < w.bits) (a <<< b % w.lim ||| a >>> (w.bits - b))
  | .div => given (b ≠ 0) (a / b)
  | .mod => given (b ≠ 0) (a % b)
  | .lt => some (bit (a < b))
  | .le => some (bit (a ≤ b))
  | .eq => some (bit (a = b))
  | .ne => some (bit (a ≠ b))

def Expr.eval (s : St) : Expr → Option Nat
  | .lit n => some n
  | .var x => some (s.var x)
  | .len a => some (s.arr a).size
  | .get a i => do let j ← i.eval s; given (j < (s.arr a).size) (rd (s.arr a) j)
  | .tab T i => do let j ← i.eval s; given (j < T.data.size) (rd T.data j)
  | .bin op w a b => do op.eval w (← a.eval s) (← b.eval s)
  | .sel c a b => do let c ← c.eval s; let a ← a.eval s; let b ← b.eval s; given (c ≤ 1) (if c = 1 then a else b)
  | .low w e => do some ((← e.eval s) % w.lim)
  | .fit w e => do let v ← e.eval s; given (v < w.lim) v

/-- What the time of an operation may depend on. Some processors end a product of 64-bit words early. -/
def Op.leak (w : W) (a b : Nat) : Op → List Nat
  | .shl | .wshl | .shr | .rotl => [b]
  | .div | .mod => [a, b]
  | .mul | .wmul | .mulhi => if w = .u64 then [a / 2 ^ 32, b / 2 ^ 32] else []
  | _ => []

def Expr.leak (s : St) : Expr → List Nat
  | .lit _ | .var _ | .len _ => []
  | .get _ i | .tab _ i => i.leak s ++ [(i.eval s).getD 0]
  | .bin op w a b => a.leak s ++ b.leak s ++ op.leak w ((a.eval s).getD 0) ((b.eval s).getD 0)
  | .sel c a b => c.leak s ++ a.leak s ++ b.leak s
  | .low _ e | .fit _ e => e.leak s

/-- A slice after evaluation. -/
structure Region where
  a : Nat
  off : Nat
  len : Nat
def St.read (s : St) (r : Region) : Array Nat := slice (s.arr r.a) r.off r.len
def St.write (s : St) (r : Region) (b : Array Nat) : St := s.change r.a (splice · r.off b)

/-- The arguments match the parameters in number and size. -/
def Head.fits (h : Head) (nargs : Nat) (lens : List Nat) : Bool :=
  nargs == h.nargs && lens.length == h.params.length && (h.params.zip lens).all fun (p, n) => p.size.all (· == n)
def Head.frame (h : Head) (vs : List Nat) (as : List (Array Nat)) : St :=
  ⟨(vs ++ List.replicate (h.vars.length - h.nargs) 0).toArray, (as ++ h.locals.map fun l => zeros (l.size.getD 0)).toArray⟩
/-- Copies the arrays j, j + 1, ... of the callee back where they are parameters marked out. -/
def back (t : St) : Nat → List Arr → List Region → St → St
  | j, p :: ps, r :: rs, s => back t (j + 1) ps rs (if p.out then s.write r (t.arr j) else s)
  | _, _, _, s => s

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (emit : Ev Store → m Unit)

@[inline] def check (b : Bool) : OptionT m Unit := if b then pure () else do emit .fault; failure
@[inline] def value (s : St) (e : Expr) : OptionT m Nat := do
  emit (.leak (e.leak s))
  match e.eval s with
  | some v => pure v
  | none => do emit .fault; failure
/-- A value that shows in the timing. -/
@[inline] def shown (s : St) (e : Expr) : OptionT m Nat := do let v ← value emit s e; emit (.leak [v]); pure v
@[specialize] def region (s : St) (x : Slice) : OptionT m Region := do
  let off ← shown emit s x.off
  let len ← shown emit s x.len
  check emit (off + len ≤ (s.arr x.a).size)
  pure ⟨x.a, off, len⟩
@[specialize] def loop (f : Nat → St → OptionT m St) : Nat → Nat → St → OptionT m St
  | 0, _, s => pure s
  | n + 1, k, s => do loop f n (k + 1) (← f k s)

@[specialize] def exec : Stmt → St → OptionT m St
  | .skip, s => pure s
  | .seq a b, s => do exec b (← exec a s)
  | .set x e, s => do pure (s.set x (← value emit s e))
  | .put a i e, s => do
    let j ← shown emit s i
    let v ← value emit s e
    check emit (j < (s.arr a).size)
    pure (s.change a (wr · j v))
  | .ite c a b, s => do if (← shown emit s c) = 0 then exec b s else exec a s
  | .for i lo hi body, s => do
    let l ← shown emit s lo
    let h ← shown emit s hi
    loop (fun k s => exec body (s.set i k)) (h - l) l s
  | .call h body res x args arrs, s => do
    let vs ← args.mapM (value emit s)
    let rs ← arrs.mapM (region emit s)
    check emit (h.fits vs.length (rs.map (·.len)))
    let t ← exec body (h.frame vs (rs.map s.read))
    let v ← value emit t res
    let s := back t 0 h.params rs s
    pure (match x with | some x => s.set x v | none => s)
  | .xof d dst parts, s => do
    let rs ← parts.mapM (region emit s)
    let r ← region emit s dst
    emit (.hash d (rs.map (·.len)) r.len)
    let y ← OptionT.lift (xof ask d (rs.flatMap fun r => (s.read r).toList) r.len)
    pure (s.write r y.toArray)
  | .reveal x e, s => do let v ← value emit s e; emit (.reveal [v]); pure (s.set x v)
  | .reveals dst src, s => do
    let r ← region emit s dst
    let r' ← region emit s src
    check emit (r.len = r'.len)
    emit (.reveal (s.read r').toList)
    pure (s.write r (s.read r'))
  | .commit dst src b, s => do
    let r ← region emit s dst
    let r' ← region emit s src
    check emit (r.len = r'.len)
    let s := s.write r (s.read r')
    emit (.commit ((s.arr r.a).toList, (s.arr b).toList))
    pure s
  | .reply a b, s => do
    let r ← region emit s a
    let r' ← region emit s b
    emit (.reply (s.read r).toList (s.read r').toList)
    pure s
  | .stop, _ => failure

/-- One call of an entry on byte strings. Only its events remain. -/
@[specialize] def Proc.run (p : Proc) (ins : List Bytes) : m Unit := do
  let _ ← OptionT.run do
    check emit (p.head.fits 0 (ins.map (·.length)))
    exec ask emit p.body (p.head.frame [] (ins.map (·.toArray)))

end Threshold.Lang
