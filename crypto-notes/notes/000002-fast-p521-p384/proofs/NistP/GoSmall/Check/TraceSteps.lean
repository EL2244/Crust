import NistP.GoSmall.Check.TraceSym
/-!
# The run on unknowns (not trusted: `Trace/Sound.lean`)

Each cell has a mark: 0 if nothing is known, 1 for a zero, and 1024 v + 16 c + k for limb k of value number v, of class c.
-/
namespace NistP.GoSmall.Trace

structure Sym where
  mem : Mem
  env : Tab DT 16
  next : Nat        -- the number of the next value
  fresh : Nat       -- and of the next datum
  known : Nat       -- the atoms whose conditions hold

/-- A product, sum or difference (1, 2, 3) of elements in consecutive cells. -/
structure Quick where
  op : Nat
  w : Nat
  z : Nat × Nat
  x : Nat × Nat
  y : Nat × Nat

def consecutive (w : Nat) (a : Nat × Nat) : Src := ⟨(List.range w).map (a.1 + ·), a.2⟩
def Quick.act (q : Quick) : Act :=
  { lanes := [(consecutive q.w q.z, (if q.op = 1 then Elem.mul else if q.op = 2 then .add else .sub) (consecutive q.w q.x) (consecutive q.w q.y))] }

/-- The layout in forms that suit the kernel. -/
structure Ways extends Layout where
  opened : (List Nat → Nat) → String → List Arg → Nat → Nat → Option Act
  quick : (Nat → Nat) → String → List Arg → Option Quick
  wide : String → List Arg → Option (Nat × Nat)      -- cells among which lies all junk
  free : String → Bool

def kindOf (name : String) (args : List Arg) : Kind :=
  match name, args with
  | "copy", [.cells d n, .cells a _] => .copy d a n
  | "clear", [.cells d n] | "make", [.cells d n] => .zero d n
  | "pooled", _ => .skip
  | _, _ => .prim

def onBytesC (f : String → Bool) (s : String) : Bool := f s
noncomputable def onBytes (f : String → Bool) (s : String) : Bool := String.rec (fun b h => f ⟨b, h⟩) s
@[csimp] theorem onBytes_eq : @onBytes = @onBytesC := rfl

def each {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: r => match f a with
    | none => none
    | some b => match each f r with
      | none => none
      | some l => some (b :: l)

/-- The cells have the marks `m`, `m + d`, .., and there are `n` of them. -/
def marked (mem : Mem) (d : Nat) : List Nat → Nat → Nat → Bool
  | [], _, n => Nat.beq n 0
  | a :: r, m, n => Nat.beq (mem.get a) m && (Nat.blt 0 n && marked mem d r (m + d) (n - 1))
def mark (d : Nat) : List Nat → Mem → Nat → Mem
  | [], mem, _ => mem
  | a :: r, mem, m => mark d r (mem.put a m) (m + d)
def classOf (m : Nat) : Nat := Nat.land (Nat.shiftRight m 4) 63

section
variable (L : Ways) (O : Oracle)

def Sym.datum (s : Sym) (h : Nat) : DT := bif Nat.blt h 65536 then datumAt s.env h else .bad
def Sym.arg (s : Sym) : Arg → DT
  | .int i => .num i.toNat | .const n | .items n => .num n
  | .dat h | .tab h .. => s.datum h
  | _ => .nil
def DT.good : DT → Bool
  | .bad => false | _ => true

def Sym.read (s : Sym) (a : Src) : Option Poly :=
  let m := s.mem.get (a.cells.headD 0)
  bif Nat.beq m 1 then bif marked s.mem 0 a.cells 1 (L.limbs a.cls) then some [] else none
  else bif Nat.ble 1024 m && (Nat.beq (Nat.land m 15) 0 && (L.le (classOf m) a.cls && marked s.mem 1 a.cells m (L.limbs (classOf m)))) then some (O.value (Nat.shiftRight m 10)) else none

def Ways.suits (w c k : Nat) : Bool := bif L.le k c && Nat.beq w (L.limbs k) then true else false
def Ways.takes (w c : Nat) : Bool := bif Nat.blt c 64 && (Nat.ble (L.limbs c) 16 && Nat.beq w (L.limbs c)) then true else false

def Sym.readRun (s : Sym) (w a c : Nat) : Option Poly :=
  let t := s.mem.near a w
  let m := Nat.land t 4294967295
  bif Nat.beq m 1 then bif Nat.beq t (Mem.ones w) && Nat.beq w (L.limbs c) then some [] else none
  else bif Nat.ble 1024 m && (Nat.beq (Nat.land m 15) 0 && (forced (classOf m) (L.suits w c) && Nat.beq t (Mem.risingFrom m w))) then some (O.value (Nat.shiftRight m 10)) else none

def total (n : Nat) : List Poly → Poly
  | [] => []
  | a :: r => a.add n (total n r)

def Sym.cast (s : Sym) (f : String) (args : List Arg) : Option Poly := castOf O L.p (callOf O f 0 (args.map s.arg))

def Sym.elem (s : Sym) : Elem → Option Poly
  | .mul a b => (O.sig L.p).mul (s.read L O a) (s.read L O b)
  | .add a b => (O.sig L.p).add (s.read L O a) (s.read L O b)
  | .sub a b => (O.sig L.p).sub (s.read L O a) (s.read L O b)
  | .cast f args => s.cast L O f args
  | .lin a b => (O.sig L.p).sub ((each (s.read L O) a).map (total L.p)) ((each (s.read L O) b).map (total L.p))
  | .join l f args => (s.cast L O f args).filter fun q => l.all fun a => (s.read L O a).any (·.same q)
  | .scale a f args => (O.sig L.p).mul (s.read L O a) (s.cast L O f args)
  | .chain c l j => let r := c.run (O.sig L.p).toOps (l.map (s.read L O))
    bif l.all (fun a => (s.read L O a).isSome) && r.2.all (fun e => (two (fun a b => bif a.same b then some a else none) e.1 e.2).isSome) then r.1.getD j none else none

def Sym.out (s : Sym) : Out → Option DT
  | .fn f j args => some (callOf O f j (args.map s.arg))
  | .get a => (s.read L O a).map .get
  | .table secret n l => (each (s.read L O) l).map fun r => callOf O "table" 0 (.num secret :: .num n :: r.map .get)

def Act.asks (a : Act) : List (String × List Arg) :=
  (a.lanes.filterMap fun | (_, .cast f args) | (_, .scale _ f args) | (_, .join _ f args) => some (f, args) | _ => none) ++
  ((a.outs.filterMap fun | .fn f _ args => some (f, args) | _ => none) ++ a.needs)

def Sym.meets (s : Sym) (x : String × List Arg) : Bool :=
  let l := x.2.map s.arg
  onBytes L.free x.1 || (residue x.1 l || (O.look (.call x.1 l)).any fun y => s.known.testBit y.1)

def Sym.room (s : Sym) (c : Nat) : Bool := Nat.blt c 64 && (Nat.ble (L.limbs c) 16 && Nat.blt s.next 1048576)

def Sym.write (s : Sym) : List (Src × Elem) → List Poly → Option Sym
  | (d, _) :: r, p :: l =>
    bif s.room L d.cls && (Nat.beq d.cells.length (L.limbs d.cls) && O.put s.next p) then
      Sym.write { s with mem := mark 1 d.cells s.mem (1024 * s.next + 16 * d.cls), next := s.next + 1 } r l else none
  | _, _ => some s

def enter : List DT → Tab DT 16 → Nat → Tab DT 16
  | [], env, _ => env
  | d :: r, env, h => enter r (withDatum env h d) (h + 1)

def Sym.prim (s : Sym) (name : String) (args : List Arg) (first count : Nat) : Option Sym :=
  match L.opened (fun l => classOf (s.mem.get (l.headD 0))) name args first count with
  | none => none
  | some a => match each (fun x => s.elem L O x.2) a.lanes with
    | none => none
    | some ps => match each (s.out L O) a.outs with
      | none => none
      | some ds =>
        bif (Nat.beq count 0 || Nat.beq first s.fresh) && (Nat.beq count ds.length && (Nat.ble (s.fresh + count) 65536 &&
            (args.all (fun x => (s.arg x).good) && a.asks.all (s.meets L O)))) then
          match (match L.wide name args with | some (d, n) => s.mem.fill 0 (Mem.turns n) d n | none => some (mark 0 a.junk s.mem 0)) with
          | none => none
          | some mem => Sym.write L O { s with mem, env := enter ds s.env s.fresh, fresh := s.fresh + count } a.lanes ps
        else none

def Sym.quick (s : Sym) : Quick → Option Sym
  | ⟨op, w, (z, c), (x, cx), (y, cy)⟩ =>
    let a := s.readRun L O w x cx
    let b := s.readRun L O w y cy
    match bif Nat.beq op 1 then (O.sig L.p).mul a b else bif Nat.beq op 2 then (O.sig L.p).add a b else (O.sig L.p).sub a b with
    | none => none
    | some p => bif forced c (L.takes w) && (Nat.blt s.next 1048576 && O.put s.next p) then
        some { s with mem := s.mem.putNear z w (Mem.risingFrom (1024 * s.next + 16 * c) w), next := s.next + 1 } else none

def Quick.near (q : Quick) : Bool := (Nat.blt 0 q.w && Nat.ble q.w 16) && Mem.inside q.z.1 q.w && (Mem.inside q.x.1 q.w && Mem.inside q.y.1 q.w)

def Sym.step (s : Sym) : Call → Option Sym
  | ⟨name, args, first, count⟩ =>
    match L.quick (fun a => classOf (s.mem.get a)) name args with
    | some q => bif Nat.beq count 0 && q.near then s.quick L O q else s.prim L O name args first count
    | none => match kindOf name args with
      | .copy d a n => bif Mem.inside d n && Mem.inside a n then some { s with mem := s.mem.putNear d n (s.mem.near a n) }
          else (s.mem.copy (Mem.turns n) s.mem d a n).map fun mem => { s with mem }
      | .zero d n => (s.mem.fill 1 (Mem.turns n) d n).map fun mem => { s with mem }
      | .skip => some s
      | .prim => s.prim L O name args first count

def Sym.knowing (s : Sym) (k next : Nat) : Sym := { s with known := Nat.lor s.known k, next := max s.next next }
def Sym.ends (s : Sym) (keep : List Src) (vs : List Arg) (v : List DT) : Bool :=
  keep.all (fun a => (s.read L O a).any (·.isEmpty)) && sames (vs.map s.arg) v

/-- The number of the next value, if the trees agree.  What the expected tree does not follow is not run. -/
def Sym.tree (keep : List Src) : Tree → XTree → Sym → Option Nat
  | _, .more, s => some s.next
  | .ret calls vs, .ret k v, s => (calls.foldlM (Sym.step L O) (s.knowing k 0)).bind fun t => bif t.ends L O keep vs v then some t.next else none
  | .fork calls h a b, .fork k c x y, s => (calls.foldlM (Sym.step L O) (s.knowing k 0)).bind fun t =>
    bif (t.datum h).same c then (Sym.tree keep a x t).bind fun n => Sym.tree keep b y (t.knowing 0 n) else none
  | _, _, _ => none

/-- At the start the elements `keep` are zero; nothing is known of the other cells. -/
def Sym.start (keep : List Src) (inputs : List Nat) : Option Sym :=
  Sym.write L O ⟨Tab.const 0 7, inputs.foldl (fun e h => withDatum e h (.inp h)) (Tab.const .bad 16), 1, 1000, 0⟩ (keep.map (·, .lin [] [])) (keep.map fun _ => [])
end

/-! ## The atoms are in order -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n
def Poly.divides (c : Nat) : Poly → Bool
  | [] => true
  | (_, m) :: p => Nat.beq (c % m) 0 && Poly.divides c p
def DT.under (c i : Nat) : DT → Bool
  | .get p => p.divides c | .out k _ => Nat.blt k i | _ => true
def product (q : Nat) : List Nat → Nat
  | [] => 1
  | a :: r => bif Nat.blt a q then a * product q r else 0
def Entry.fine (e : Entry) (i last : Nat) : Bool :=
  let c := product e.name e.factors ^ 24
  Nat.blt last e.name && (Nat.blt 0 c && match e.atom with
    | .call _ l => l.all (·.under c i)
    | .poly p => p.divides c && (Nat.blt e.name 16777216 && Nat.beq (Nat.gcd e.name (factorial 4096)) 1)
    | .cast d => d.under c i && (Nat.blt e.name 16777216 && Nat.beq (Nat.gcd e.name (factorial 4096)) 1))
def Book.turn (T : Book) (x : Nat × Nat) : Option (Nat × Nat) :=
  match T.atom x.1 with
  | e@⟨name, _, _⟩ => bif e.fine x.1 x.2 then some (x.1 + 1, name) else none
def Book.from (T : Book) : Nat → Nat × Nat → Bool
  | 0, _ => true
  | n + 1, x => (T.turn x).any (T.from n)
def Book.fine (T : Book) : Bool := Nat.ble T.count 524288 && T.from T.count (0, 4096)

def check (L : Ways) (T : Book) (keep out : List Src) (inputs : List Nat) (t : Tree) (expected : Sig (Option Poly) DT → RTree DT) : Bool :=
  inputs.all (· < 1000) && T.fine && (Sym.start L (T.oracle L.p) keep inputs).any fun s =>
    (Sym.tree L (T.oracle L.p) out t ((expected ((T.oracle L.p).sig L.p)).sets (T.oracle L.p)) s).isSome

end NistP.GoSmall.Trace
