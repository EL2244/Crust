import Lang.Sem
/-! A faster evaluation without leakage, proved equal to the semantics, for the interpreter. No theorem of the chain uses it. -/
namespace Threshold.Lang

/-- Stands for "look again": the result of a fault, and now and then a true value. -/
@[always_inline, inline] def again : Nat := 4111222333
@[noinline] def two32 : Nat := 2 ^ 32
@[noinline] def two64 : Nat := 2 ^ 64
@[always_inline, inline] def W.top : W → Nat | .u8 => 256 | .u16 => 65536 | .u32 => two32 | .u64 => two64
@[always_inline, inline] def W.cut (w : W) (v : Nat) : Nat :=
  match w with | .u8 => v &&& 255 | .u16 => v &&& 65535 | .u32 => v &&& 4294967295 | .u64 => v.toUInt64.toNat
@[always_inline, inline] def Op.fast (w : W) (a b : Nat) : Op → Nat
  | .add => let r := a + b; if r < w.top then r else again
  | .sub => if b ≤ a then a - b else again
  | .mul => let r := a * b; if r < w.top then r else again
  | .wadd => w.cut (a.toUInt64 + b.toUInt64).toNat
  | .wsub => if b < w.top then w.cut (a.toUInt64 - b.toUInt64).toNat else again
  | .wmul => w.cut (a.toUInt64 * b.toUInt64).toNat
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shr => if b < w.bits then (if a < two64 then (a.toUInt64 >>> b.toUInt64).toNat else again) else again
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .eq => if a = b then 1 else 0
  | .ne => if a = b then 0 else 1
  | op => (op.eval w a b).getD again

def Expr.fast (s : @& St) : @& Expr → Nat
  | .lit n => n
  | .var x => s.vars.getD x 0
  | .len a => (s.arr a).size
  | .get a i =>
    let j := i.fast s
    if h : a < s.arrs.size then (if h' : j < s.arrs[a].size then (if j = again then again else s.arrs[a][j]) else again) else again
  | .tab T i => let j := i.fast s; if h : j < T.data.size then (if j = again then again else T.data[j]) else again
  | .bin op w a b =>
    let x := a.fast s
    let y := b.fast s
    if x = again then again else if y = again then again else op.fast w x y
  | .sel c a b =>
    let z := c.fast s
    let x := a.fast s
    let y := b.fast s
    if x = again then again else if y = again then again else if z = 1 then x else if z = 0 then y else again
  | .low w e => let v := e.fast s; if v = again then again else w.cut v
  | .fit w e => let v := e.fast s; if v < w.top then v else again

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk) (mark : Ev Store → m Unit)

/-- The sink that drops leakage. -/
def hush (e : Ev Store) : m Unit := if e.isLeak then pure () else mark e

@[always_inline, inline] def valueQ (s : @& St) (e : @& Expr) (k : Nat → OptionT m St) : OptionT m St :=
  let v := e.fast s
  if v = again then value (hush mark) s e >>= k else k v

@[specialize] def execQ : Stmt → St → OptionT m St
  | .seq a b, s => do execQ b (← execQ a s)
  | .set x e, s => valueQ mark s e fun v => pure { s with vars := s.vars.setIfInBounds x v }
  | .put a i e, s => valueQ mark s i fun j => valueQ mark s e fun v =>
    if j < (s.arr a).size then pure { s with arrs := s.arrs.modify a (·.setIfInBounds j v) } else check (hush mark) false *> pure s
  | .ite c a b, s => valueQ mark s c fun v => if v = 0 then execQ b s else execQ a s
  | .for i lo hi body, s => valueQ mark s lo fun l => valueQ mark s hi fun h => loop (fun k s => execQ body (s.set i k)) (h - l) l s
  | .call h body res x args arrs, s => do
    let vs ← args.mapM (value (hush mark) s)
    let rs ← arrs.mapM (region (hush mark) s)
    check (hush mark) (h.fits vs.length (rs.map (·.len)))
    let t ← execQ body (h.frame vs (rs.map s.read))
    valueQ mark t res fun v =>
      let s := back t 0 h.params rs s
      pure (match x with | some x => s.set x v | none => s)
  | c, s => exec ask (hush mark) c s

@[specialize] def Proc.runQ (p : Proc) (ins : List Bytes) : m Unit := do
  let _ ← OptionT.run do
    check (hush mark) (p.head.fits 0 (ins.map (·.length)))
    execQ ask mark p.body (p.head.frame [] (ins.map (·.toArray)))

end Threshold.Lang
