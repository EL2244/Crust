import Small.LowerC
/-! Code with lanes for procedures that add up pure terms over literal ranges. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir

/-- Variable of the program (or literal) and the variable with lanes that holds it. -/
abbrev VMap := List (Nat × Nat)
/-- The addresses that a round reads, from the index of its first lane. -/
abbrev Adrs := Dyn → Nat → List Nat
def Adrs.seq (f g : Adrs) : Adrs := fun d j => f d j ++ g d j
/-- Width of the lanes, the counter of the loop, and the literals. -/
structure VCtx where
  C : Cfg
  w : W
  iv : Nat
  pool : VMap

/-- The index is i + k. -/
def offsetOf (i : Option Nat) : Expr → Option Nat
  | .var y => if i = some y then some 0 else none
  | .bin .add .u64 (.var y) (.lit k) | .bin .add .u64 (.lit k) (.var y) => if i = some y then some k else none
  | _ => none
def laneOp (w : W) : Op → Option Alu
  | .add | .wadd => some .add | .sub | .wsub => some .sub | .and => some .and | .or => some .or | .xor => some .xor
  | .mul | .wmul => if w = .u16 then some .mul else none
  | _ => none
/-- Bitwise operations are read with lanes of 64 bits. -/
def laneW (o : Alu) (w : W) : Nat := match o with | .and | .or | .xor => 64 | _ => w.bits
def laneShift : Op → Option Alu | .shl | .wshl => some .shl | .shr => some .shr | _ => none

/-- The place of 16 bytes at base + disp + (v + k) 2^s. -/
def vplace (both : Bool) (base : Option Nat) (disp s v k n : Nat) : Code × Ref × Nat :=
  if both then (.skip, ⟨base, some v, s, disp + k <<< s⟩, n) else (.ins (.lea n ⟨base, some v, s, 0⟩), ⟨some n, none, 0, disp + k <<< s⟩, n + 1)

/-- Products of bytes that stay below 256: low and high bytes of lanes of 16 bits apart; the result is in n. -/
def bytesMul (u v n : Nat) : Code :=
  .seq (.ins (.vec .shl 16 n u (.lit 8))) (.seq (.ins (.vec .shr 16 n n (.lit 8))) (.seq (.ins (.vec .shl 16 (n + 1) v (.lit 8)))
    (.seq (.ins (.vec .shr 16 (n + 1) (n + 1) (.lit 8))) (.seq (.ins (.vec .mul 16 n n (.var (n + 1)))) (.seq (.ins (.vec .shr 16 (n + 1) u (.lit 8)))
      (.seq (.ins (.vec .shr 16 (n + 2) v (.lit 8))) (.seq (.ins (.vec .mul 16 (n + 1) (n + 1) (.var (n + 2))))
        (.seq (.ins (.vec .shl 16 (n + 1) (n + 1) (.lit 8))) (.ins (.vec .add 16 n n (.var (n + 1))))))))))))

variable (V : VCtx)
/-- Code, the variable with the result, the next free variable and the addresses. -/
def vecE (x : Ctx) (i : Option Nat) (m : VMap) : Expr → Nat → Option (Code × Nat × Nat × Adrs)
  | .lit k, n => if k = 0 then some (.ins (.mov n (.lit 0)), n, n + 1, fun _ _ => []) else
      (V.pool.lookup k).map fun v => (.skip, v, n, fun _ _ => [])
  | .var y, n => (m.lookup y).map fun v => (.skip, v, n, fun _ _ => [])
  | .get a ix, n => do
    let c ← x.acc a
    let k ← offsetOf i ix
    guard ((x.h.arr a).w = V.w)
    let (q, r, n) := vplace V.C.both c.base c.disp (sh V.w) V.iv k n
    pure (.seq q (.ins (.get 16 n r)), n, n + 1, fun d j => [d.ad.getD a 0 + (j + k) <<< sh V.w])
  | .tab T ix, n => do
    let off ← V.C.tab.lookup (key T.name)
    let k ← offsetOf i ix
    guard (T.w = V.w)
    let (q, r, m) := vplace V.C.both (some n) 0 (sh V.w) V.iv 0 (n + 1)
    pure (.seq (.ins (.tab n (off + k <<< sh V.w))) (.seq q (.ins (.get 16 m r))), m, m + 1,
      fun d j => [d.base + off + (j + k) <<< sh V.w])
  | .bin op w a b, n => do
    guard (w = V.w)
    let (p, u, n, f) ← vecE x i m a n
    match laneShift op with
    | some o => do
      let k ← lit? b
      pure (.seq p (.ins (.vec o w.bits n u (.lit k))), n, n + 1, f)
    | none => do
      let (q, v, n, g) ← vecE x i m b n
      if op = .mul ∧ w = .u8 then pure (.seq p (.seq q (bytesMul u v n)), n, n + 3, f.seq g) else
      let o ← laneOp w op
      pure (.seq p (.seq q (.ins (.vec o (laneW o w) n u (.var v)))), n, n + 1, f.seq g)
  | .fit _ e, n => vecE x i m e n
  | _, _ => none
def vecArgs (x : Ctx) (i : Option Nat) (m : VMap) : List Expr → Nat → Option (Code × List Nat × Nat × Adrs)
  | [], n => some (.skip, [], n, fun _ _ => [])
  | e :: es, n => do
    let (p, v, n, f) ← vecE V x i m e n
    let (q, vs, n, g) ← vecArgs x i m es n
    pure (.seq p q, v :: vs, n, f.seq g)
/-- The term that y := y + e adds. -/
def added (w : W) (y : Nat) : Expr → Option Expr
  | .bin op w' (.var z) e => if (op = .add ∨ op = .wadd) ∧ w' = w ∧ z = y then some e else none
  | _ => none
def result (x : Ctx) (i : Option Nat) (acc m : VMap) (v : Nat) : Option Nat → Option VMap
  | some z => if z < x.h.vars.length ∧ i ≠ some z ∧ acc.lookup z = none then some ((z, v) :: m) else none
  | none => some m
/-- The body of a round. acc: the sums; m: the variables that can be read. -/
def vecS : Stmt → Ctx → Option Nat → VMap → VMap → Nat → Option (Code × VMap × Nat × Adrs)
  | .skip, _, _, _, m, n => some (.skip, m, n, fun _ _ => [])
  | .seq a b, x, i, acc, m, n => do
    let (p, m, n, f) ← vecS a x i acc m n
    let (q, m, n, g) ← vecS b x i acc m n
    pure (.seq p q, m, n, f.seq g)
  | .set y e, x, i, acc, m, n => do
    guard (y < x.h.vars.length ∧ i ≠ some y)
    match acc.lookup y with
    | some a => do
      let (p, v, n, f) ← vecE V x i m (← added V.w y e) n
      pure (.seq p (.ins (.vec .add V.w.bits a a (.var v))), m, n, f)
    | none => do
      let (p, v, n, f) ← vecE V x i m e n
      pure (p, (y, v) :: m, n, f)
  | .call g body res dst args arrs, x, i, acc, m, n => do
    guard (arrs.isEmpty ∧ g.locals.isEmpty ∧ args.length ≤ g.vars.length)
    let (p, vs, n, f) ← vecArgs V x i m args n
    let y : Ctx := { x with h := g, arr := [] }
    let (q, m', n, f') ← vecS body y none [] ((List.range vs.length).zip vs) n
    let (r, v, n, f'') ← vecE V y none m' res n
    let m ← result x i acc m v dst
    pure (.seq p (.seq q r), m, n, f.seq (f'.seq f''))
  | _, _, _, _, _, _ => none

/-- Assigned variables, read variables, literals in lanes, sums, and the number of events of a round. -/
def sets : Stmt → List Nat
  | .seq a b => sets a ++ sets b
  | .set y _ | .call _ _ _ (some y) .. => [y]
  | _ => []
def readsE : Expr → List Nat
  | .var y => [y]
  | .get _ e | .tab _ e | .low _ e | .fit _ e => readsE e
  | .bin _ _ a b => readsE a ++ readsE b
  | .sel c a b => readsE c ++ readsE a ++ readsE b
  | _ => []
def reads : Stmt → List Nat
  | .seq a b => reads a ++ reads b
  | .set _ e => readsE e
  | .call _ _ _ _ args _ => args.flatMap readsE
  | _ => []
def litsE : Expr → List Nat
  | .lit k => if k = 0 then [] else [k]
  | .fit _ e => litsE e
  | .bin op _ a b => litsE a ++ if op.isShift then [] else litsE b
  | _ => []
def lits : Stmt → List Nat
  | .seq a b => lits a ++ lits b
  | .set _ e => litsE e
  | .call _ b r _ args _ => args.flatMap litsE ++ lits b ++ litsE r
  | _ => []
def sums (w : W) : Stmt → List Nat
  | .seq a b => sums w a ++ sums w b
  | .set y e => if (added w y e).isSome then [y] else []
  | _ => []
def count : Stmt → Nat
  | .seq a b => count a + count b
  | .set .. => 1
  | .call _ b _ _ args _ => args.length + count b + 1
  | _ => 0

/-- Variable v gets o in all lanes of width w; v + 1 is free. -/
def spread (w : W) (v : Nat) (o : Opd) : Code :=
  if w = .u16 then .seq (.ins (.alu .mul 32 (v + 1) o (.lit 65537))) (.ins (.dup 32 v (v + 1)))
  else if w = .u8 then .seq (.ins (.alu .mul 32 (v + 1) o (.lit 16843009))) (.ins (.dup 32 v (v + 1)))
  else .seq (.ins (.mov (v + 1) o)) (.ins (.dup w.bits v (v + 1)))
/-- Numbers from n on, in steps of two. -/
def number : List Nat → Nat → VMap
  | [], _ => []
  | y :: l, n => (y, n) :: number l (n + 2)
def each (f : Nat → Nat → Code) : VMap → Code
  | [] => .skip
  | (y, v) :: l => .seq (f y v) (each f l)
/-- Adds the lanes 0 to k - 1 in the frame to variable y; t is free. -/
def gather (w : W) (scr y t : Nat) : Nat → Code
  | 0 => .skip
  | k + 1 => .seq (gather w scr y t k)
    (.seq (.ins (.get (nb w) t ⟨none, none, 0, scr + k <<< sh w⟩)) (.ins (.alu .add 64 y (.var y) (.var t))))
def total (w : W) (scr y v : Nat) : Code :=
  .seq (.ins (.put 16 ⟨none, none, 0, scr⟩ (.var v))) (.seq (gather w scr y (v + 1) (16 / nb w)) (.ins (.low (nb w) y y)))
def K.skip (n : Nat) : K Unit := K.rep (fun _ => do let _ ← K.get) n 0
def K.puts (l : List Nat) : K Unit := l.forM fun a => K.put [a]

/-- A loop with lanes of width w; dead: the variables whose values the code does not keep. -/
def vecLoop (C : Cfg) (x : Ctx) (dead : List Nat) (w : W) (i lo hi : Nat) (body : Stmt) (n : Nat) : Option (Code × (Dyn → K Unit)) := do
  let L := 16 / nb w
  let good (y : Nat) : Bool := y < x.h.vars.length && (x.h.var y).w = w && y != i && !dead.contains y
  let acc := number (sums w body) (n + 1)
  let inv := number ((reads body).eraseDups.filter fun y => good y && !(sets body).contains y) (n + 1 + 2 * acc.length)
  let pool := number (lits body).eraseDups (n + 1 + 2 * acc.length + 2 * inv.length)
  guard (w ≠ .u8 ∧ lo < hi ∧ hi < 2 ^ 32 ∧ (hi - lo) % L = 0 ∧ i < x.h.vars.length ∧ (sums w body).all good ∧ (sums w body).Nodup ∧
    (lits body).all (· < w.lim))
  let (b, _, _, f) ← vecS ⟨C, w, n, pool⟩ body x (some i) acc inv (n + 1 + 2 * acc.length + 2 * inv.length + 2 * pool.length)
  pure (.seq (each (fun _ v => .ins (.mov v (.lit 0))) acc) (.seq (each (fun y v => spread w v (.var (x.vb + y))) inv)
    (.seq (each (fun k v => spread w v (.lit k)) pool) (.seq (.ins (.mov n (.lit lo)))
      (.seq (.loop n (.lit hi) L (.seq b (.ins (.alu .add 64 n (.var n) (.lit L))))) (each (fun y v => total w x.scr (x.vb + y) v) acc))))),
    fun d => do
      K.skip 4; K.put [(hi - lo) / L]
      K.rep (fun r => do K.skip (L * count body); K.puts (f d (lo + L * r))) ((hi - lo) / L) 0
      acc.forM fun _ => K.puts ((d.fp + x.scr) :: (List.range L).map fun k => d.fp + x.scr + k <<< sh w))
/-- The width of the first variable that is assigned. -/
def laneWidth (h : Head) (c : Stmt) : W := (h.var ((sets c).headD 0)).w
/-- The statements of the procedure: assignments and loops with lanes. -/
def vecTop (C : Cfg) (x : Ctx) (n : Nat) : Stmt → List Nat → Option (Code × List Nat × (Dyn → K Unit))
  | .skip, dead => some (.skip, dead, fun _ => pure ())
  | .seq a b, dead => do
    let (p, dead, f) ← vecTop C x n a dead
    let (q, dead, g) ← vecTop C x n b dead
    pure (.seq p q, dead, fun d => do f d; g d)
  | .set y e, dead => do
    guard ((readsE e).all (!dead.contains ·))
    let (p, o, _, f) ← lowE C x false e n
    pure (.seq p (← assign x y (e.width x.h) o), dead.filter (· != y), f.run)
  | .for i (.lit lo) (.lit hi) body, dead => do
    let w := laneWidth x.h body
    let (p, f) ← vecLoop C x dead w i lo hi body n
    pure (p, i :: (sets body).filter (!(sums w body).contains ·) ++ dead, f)
  | _, _ => none
/-- No arrays are passed, nothing is stored. -/
def plain : Stmt → Bool
  | .skip | .set .. => true
  | .seq a b => plain a && plain b
  | .for _ _ _ b => plain b
  | .call g b _ _ _ arrs => arrs.isEmpty && g.locals.isEmpty && plain b
  | _ => false
def _root_.Small.lowVec (C : Cfg) (p : Proc) : Option (Fn × (Dyn → K Unit)) := do
  let h := p.head
  guard (plain p.body ∧ h.locals.isEmpty)
  let gap ← C.gap.lookup (key h.name)
  let (ps, vs, n) := paramAcc h.params (1 + h.vars.length)
  let x : Ctx := ⟨h, 1, ps, gap, gap + 16, false⟩
  let (b, dead, f) ← vecTop C x n p.body []
  guard ((readsE p.res).all (!dead.contains ·))
  let (r, o, _, g) ← lowE C x false p.res n
  pure (⟨List.range (1 + h.nargs) ++ vs, .seq (.zero gap 16) (.seq b r), o, gap, gap + 16⟩, fun d => do f d; g.run d)
/-- Array a is read at i + k only. -/
def onlyAt (a i k : Nat) : Expr → Bool
  | .lit _ | .var _ => true
  | .get b ix => match offsetOf (some i) ix with | some k' => b != a || k' == k | none => false
  | .bin _ _ x y => onlyAt a i k x && onlyAt a i k y
  | .fit _ e => onlyAt a i k e
  | _ => false
/-- A procedure that is one loop with one store. -/
def _root_.Small.lowMap (C : Cfg) (p : Proc) : Option (Fn × (Dyn → K Unit)) :=
  match p.body, p.res with
  | .for i (.lit lo) (.lit hi) (.put a ix e), .lit 0 => do
    let h := p.head
    let gap ← C.gap.lookup (key h.name)
    let pa := paramAcc h.params (1 + h.vars.length)
    let (x, n, w) : Ctx × Nat × W := (⟨h, 1, pa.1, gap, gap, false⟩, pa.2.2, (h.arr a).w)
    let L := 16 / nb w
    let c ← x.acc a
    let k ← offsetOf (some i) ix
    let I := (readsE e).eraseDups.filter fun y => y < h.vars.length && (h.var y).w = w && y != i
    let P := (litsE e).eraseDups
    guard (h.locals.isEmpty ∧ w ≠ .u8 ∧ lo < hi ∧ hi < 2 ^ 32 ∧ (hi - lo) % L = 0 ∧ i < h.vars.length ∧ P.all (· < w.lim) ∧ (h.arr a).out ∧
      onlyAt a i k e ∧ e.tables.isEmpty)
    let (b, v, m, f) ← vecE ⟨C, w, n, number P (n + 1 + 2 * I.length)⟩ x (some i) (number I (n + 1)) e (n + 1 + 2 * I.length + 2 * P.length)
    let q := vplace C.both c.base c.disp (sh w) n k m
    pure (⟨List.range (1 + h.nargs) ++ pa.2.1, .seq (each (fun y v => spread w v (.var (1 + y))) (number I (n + 1)))
      (.seq (each (fun k v => spread w v (.lit k)) (number P (n + 1 + 2 * I.length))) (.seq (.ins (.mov n (.lit lo)))
        (.loop n (.lit hi) L (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v))))) (.ins (.alu .add 64 n (.var n) (.lit L))))))), .lit 0, gap, gap⟩,
      fun d => do
        K.skip 4; K.put [(hi - lo) / L]
        K.rep (fun r => do K.skip (L * 3); K.puts (f d (lo + L * r) ++ [d.ad.getD a 0 + (lo + L * r + k) <<< sh w])) ((hi - lo) / L) 0
        K.skip 1)
  | _, _ => none
/-- The same from 0 to the length of an array: whole rounds in lanes up to the bound in n + 1, then entry by entry. -/
def _root_.Small.lowSpan (C : Cfg) (p : Proc) : Option (Fn × (Dyn → K Unit)) :=
  match p.body, p.res with
  | .for i (.lit lo) (.len a0) (.put a ix e), .lit 0 => do
    let h := p.head
    let gap ← C.gap.lookup (key h.name)
    let pa := paramAcc h.params (1 + h.vars.length)
    let (x, n, w) : Ctx × Nat × W := (⟨h, 1, pa.1, gap, gap, false⟩, pa.2.2, (h.arr a).w)
    let L := 16 / nb w
    let c ← x.acc a
    let c0 ← x.acc a0
    let k ← offsetOf (some i) ix
    let I := (readsE e).eraseDups.filter fun y => y < h.vars.length && (h.var y).w = w && y != i
    let P := (litsE e).eraseDups
    guard (lo = 0 ∧ h.locals.isEmpty ∧ i < h.vars.length ∧ (h.var i).w = .u64 ∧ P.all (· < w.lim) ∧ (h.arr a).out ∧ onlyAt a i k e ∧
      e.tables.isEmpty ∧ fits h e w)
    let N := n + 4 + 2 * I.length + 2 * P.length
    let (b, v, m, f) ← vecE ⟨C, w, n, number P (n + 4 + 2 * I.length)⟩ x (some i) (number I (n + 4)) e N
    let (s, o, m', g) ← lowE C x false e N
    let q := vplace C.both c.base c.disp (sh w) n k m
    let q' := vplace C.both c.base c.disp (sh w) (n + 2) k m'
    let tail := counted (n + 2) (.var (n + 1)) c0.len (n + 3)
      (.seq (.ins (.mov (1 + i) (.var (n + 2)))) (.seq s (.seq q'.1 (.ins (.put (nb w) q'.2.1 o)))))
    pure (⟨List.range (1 + h.nargs) ++ pa.2.1, .seq (each (fun y v => spread w v (.var (1 + y))) (number I (n + 4)))
      (.seq (each (fun k v => spread w v (.lit k)) (number P (n + 4 + 2 * I.length)))
        (.seq (.ins (.alu .and 64 (n + 1) c0.len (.lit (L - 1)))) (.seq (.ins (.alu .sub 64 (n + 1) c0.len (.var (n + 1))))
          (.seq (.ins (.mov n (.lit 0))) (.seq (.ite .lt (.var n) (.var (n + 1)) (.loop n (.var (n + 1)) L
            (.seq (.seq b (.seq q.1 (.ins (.put 16 q.2.1 (.var v))))) (.ins (.alu .add 64 n (.var n) (.lit L))))) .skip) tail.1))))),
        .lit 0, gap, gap⟩,
      fun d => do
        K.skip 3
        let len := (← K.get).headD 0
        (if 0 < len / L then do K.put [1]; K.put [len / L] else K.put [0] : K Unit)
        K.rep (fun r => do K.skip (L * 3); K.puts (f d (0 + L * r) ++ [d.ad.getD a 0 + (0 + L * r + k) <<< sh w])) (len / L) 0
        tail.2 (L * (len / L)) len
        K.rep (fun j => do K.skip 2; g.run d; K.put [d.ad.getD a 0 + (j + k) <<< sh w]) (len - L * (len / L)) (L * (len / L))
        K.skip 1)
  | _, _ => none
/-- C with code in lanes for the procedures with these keys. -/
def _root_.Small.Cfg.lanes (C : Cfg) (names : List Nat) : Cfg :=
  { C with vec := fun p => if names.contains (key p.head.name) then (lowVec C p).or ((lowMap C p).or (lowSpan C p)) else none }

end Small.Vec
