import Graupel.LockHides.Proof.Lead
import Graupel.Statement.Circuit.Follows
noncomputable section
namespace Graupel.Proof.Noise.Shapes
open Graupel.Proof.Rows

structure Form where (level special e : ℕ) (sub idle near free : Bool)
def Form.settled (x : Form) : Bool := x.special.beq 0 && x.idle
def Form.same (x y : Form) : Bool := x.level.beq y.level && x.special.beq y.special && x.e.beq y.e &&
  !(x.sub ^^ y.sub) && !(x.idle ^^ y.idle) && !(x.near ^^ y.near) && !(x.free ^^ y.free)
def Has (x : Wire) (f : Form) : Prop := x.level = f.level ∧ x.special = f.special ∧ x.e = f.e ∧ x.sub = f.sub ∧
  (f.idle → x.key = 0) ∧ (f.near → x.claim.ms = []) ∧ (f.free → x.claim.seeds = 0)
def strict {β : Type} (n : ℕ) (f : ℕ → β) : β := n.rec (f 0) fun m _ => f m.succ
def fitsSum (o x : Form) : Bool := o.level.ble x.level && x.special.beq o.special && x.e.beq o.e && !(x.sub ^^ o.sub) &&
  (!o.idle || x.idle) && (!o.free || x.free)
def fitsImage (n : Name) (o x : Form) : Bool := x.settled && !x.sub && n.shape.1 ≠ .square && x.level.ble n.shape.2.1 &&
  o.special.ble n.shape.2.2.1 && o.same { x with special := o.special, sub := n.sub, idle := false, near := false }
def fitsKey (n : Name) (o : Form) : Bool := n.shape.1 = .square && o.level.ble n.shape.2.1 && o.special.ble n.shape.2.2.1 &&
  !o.sub && !o.idle && !o.near
def fitsProduct (o x : Form) : Bool := x.settled && !x.sub && o.level.ble x.level && x.e.beq o.e && x.near && x.free
def fitsExtend (o x : Form) : Bool := x.settled && o.special.ble 5 && o.same { x with special := o.special }
def fitsDown (e l d : ℕ) (o x : Form) : Bool := x.e.beq e && x.level.beq l && d.ble l &&
  o.same { x with level := l - d, special := 0, idle := true }
def fitsRaise (k : ℕ) (o x : Form) : Bool := x.settled && o.same { x with e := x.e + k }
def fitsFold (o x : Form) : Bool := o.same { x with near := true }
def fitsAbsorb (o x : Form) : Bool := o.same { x with free := true }
def fitsBy (test : ℕ → (Form → Bool) → Bool) (o : Form) : Step → Bool
  | .seed _ => o.same ⟨29, 0, 1, false, true, true, false⟩
  | .sbar _ => o.same ⟨8, 0, 4, false, true, true, true⟩
  | .sum t _ => o.level.ble 29 && o.special.ble 5 && !o.near && t.all fun j => test j.1 (fitsSum o)
  | .image x n => test x (fitsImage n o)
  | .product t n => fitsKey n o && (t.map (·.1) ++ t.map (·.2)).all (test · (fitsProduct o))
  | .extend x => test x (fitsExtend o)
  | .down x e l d => strict e fun e => strict l fun l => strict d fun d => test x (fitsDown e l d o)
  | .raise x k | .widen x k => test x (fitsRaise k o)
  | .fold x => test x (fitsFold o)
  | .absorb x _ => test x (fitsAbsorb o)
  | .cover x => test x o.same
def fits (T : ℕ → Form) : Form → Step → Bool := fitsBy fun j g => g (T j)

def cell (S i : ℕ) : ℕ := (S.shiftRight (Nat.mul 16 i.succ)).mod 65536
def form (c : ℕ) : Form := ⟨c.mod 32, (c.div 32).mod 8, (c.div 256).mod 8, (c.land 0x800).beq 0x800,
  (c.land 0x1000).beq 0x1000, (c.land 0x2000).beq 0x2000, (c.land 0x4000).beq 0x4000⟩
def read (S i : ℕ) : Form := form (cell S i)
def wanted (later : Program) : ℕ → Option ℕ := later.rec (fun _ => none) fun t _ rest i => match t with
  | .down x _ l _ => bif x.beq i then some l else none
  | .cover x | .fold x | .image x _ => bif x.beq i then rest (i + 1) else none
  | _ => none
def guess (T : ℕ → ℕ) (i : ℕ) (later : Program) : Step → ℕ
  | .seed _ => 0x311D
  | .sbar _ => 0x7408
  | .sum t _ => (t.foldr (fun j c => (T j.1).land c) 0x5FE0).add
      ((wanted later i).getD (t.foldr (fun j l => min ((T j.1).mod 32) l) 29))
  | .image x n => ((T x).land 0x471F).add ((Nat.mul 32 n.shape.2.2.1).add (bif n.sub then 0x800 else 0))
  | .product t n => ((t.foldr (fun j c => (T j.1).land c) 0x4700).add (Nat.mul 32 n.shape.2.2.1)).add
      ((wanted later i).getD (t.foldr (fun j l => min (min ((T j.1).mod 32) ((T j.2).mod 32)) l) n.shape.2.1))
  | .extend x => (T x).add (match later with | .image _ n :: _ => Nat.mul 32 n.shape.2.2.1 | _ => (T (i - 2)).land 0xE0)
  | .down x _ l d => (((T x).land 0x6F00).lor 0x1000).add (l - d)
  | .raise x k | .widen x k => (T x).add (Nat.mul 256 k)
  | .fold x => (T x).lor 0x2000
  | .absorb x _ => (T x).lor 0x4000
  | .cover x => T x
def forms (P : Program) : ℕ → ℕ := P.rec id fun t later rest S => strict (S.mod 65536) fun i =>
  strict (S.succ.add ((guess (cell S) i later t).shiftLeft (Nat.mul 16 i.succ))) rest
def table (P : Program) : ℕ := forms P 0

def test (S j : ℕ) (g : Form → Bool) : Bool := strict (strict j (cell S)) fun c => g (form c) && true
def allFit (S : ℕ) (P : Program) : ℕ → Bool := P.rec (fun _ => true) fun t _ rest i =>
  t.inputs.all (·.blt i) && test S i (fitsBy (test S) · t) && strict (i + 1) rest
def final (T : ℕ → Form) (n i : ℕ) (sub : Bool) : Bool :=
  i < n && (T i).level = 6 && (T i).settled && (T i).e = 4 && (T i).sub = sub && (T i).free
def ends (T : ℕ → Form) (n : ℕ) (O : Outputs) : Bool := final T n (O.x 0) true && final T n (O.x 1) true &&
  (List.finRange 7).all (fun k => final T n (O.u k) false && final T n (O.heads k) false) && final T n O.holder false
def check (P : Program) (O : Outputs) : Bool := strict (table P) fun S => allFit S P 0 && ends (read S) P.length O
end Graupel.Proof.Noise.Shapes
