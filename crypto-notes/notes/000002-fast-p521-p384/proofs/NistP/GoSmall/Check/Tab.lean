import Lean
/-! # Tables of 2^n places, and marks packed into numbers (not trusted; written for the kernel) -/
namespace NistP.GoSmall

structure Two (α : Type) where
  l : α
  r : α

def Tab (α : Type) (n : Nat) : Type := Nat.rec α (fun _ β => Two β) n

namespace Tab
variable {α : Type}
def get : (n : Nat) → Tab α n → Nat → α
  | 0, t, _ => t
  | n + 1, t, k => get n (bif Nat.beq (Nat.land k (2 ^ n)) 0 then t.1 else t.2) k
def set : (n : Nat) → Tab α n → Nat → α → Tab α n
  | 0, _, _, x => x
  | n + 1, t, k, x => bif Nat.beq (Nat.land k (2 ^ n)) 0 then ⟨set n t.1 k x, t.2⟩ else ⟨t.1, set n t.2 k x⟩
def const (x : α) : (n : Nat) → Tab α n
  | 0 => x
  | n + 1 => let t := const x n; ⟨t, t⟩
/-- The values of `f` below `size`. -/
def of (f : Nat → α) (size : Nat) (x : α) : (n : Nat) → Nat → Tab α n
  | 0, a => f a
  | n + 1, a => if size ≤ a then const x (n + 1) else ⟨of f size x n a, of f size x n (a + 2 ^ n)⟩

end Tab

open Lean Meta Elab

/-- `Tab.get n` and `Tab.set n` without recursion. -/
def unrolled (α : Expr) (n : Nat) (set : Bool) : MetaM Expr := do
  let ty (i : Nat) := mkApp2 (mkConst ``Tab) α (mkRawNatLit i)
  let pair (i : Nat) := mkApp (mkConst ``Two) (ty i)
  let pick (t a b c : Expr) := mkApp4 (mkConst ``Bool.rec [1]) (.lam `b (mkConst ``Bool) t .default) a b c
  withLocalDeclD `t (ty n) fun t => withLocalDeclD `k (mkConst ``Nat) fun k => withLocalDeclD `x α fun x => do
    let zero (i : Nat) := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.land) k (mkRawNatLit (2 ^ i))) (mkRawNatLit 0)
    if set then
      let rec go : Nat → Expr → MetaM Expr
        | 0, _ => pure x
        | i + 1, e => withLocalDeclD `u (pair i) fun u => withLocalDeclD `c (mkConst ``Bool) fun c => withLocalDeclD `r (ty i) fun r => do
          let mk := mkApp3 (mkConst ``Two.mk) (ty i)
          let back ← mkLambdaFVars #[r] (pick (pair i) (mk (.proj ``Two 0 u) r) (mk r (.proj ``Two 1 u)) c)
          let down ← go i (pick (ty i) (.proj ``Two 1 u) (.proj ``Two 0 u) c)
          return mkApp2 (← mkLambdaFVars #[u, c] (mkApp back down)) e (zero i)
      mkLambdaFVars #[t, k, x] (← go n t)
    else
      let mut e := t
      for j in [0:n] do
        let i := n - 1 - j
        e := mkApp (← withLocalDeclD `u (pair i) fun u => mkLambdaFVars #[u] (pick (ty i) (.proj ``Two 1 u) (.proj ``Two 0 u) (zero i))) e
      mkLambdaFVars #[t, k] e

elab "get% " α:term:max n:num : term => do unrolled (← Term.elabType α) n.getNat false
elab "set% " α:term:max n:num : term => do unrolled (← Term.elabType α) n.getNat true

theorem get_step {α : Type} (n w : Nat) (e : w = 2 ^ n) {U : Tab α n → Nat → α} (h : U = Tab.get n) :
    (fun (t : Two (Tab α n)) k => U ((fun (u : Two (Tab α n)) => Bool.rec u.2 u.1 (Nat.beq (Nat.land k w) 0)) t) k) = Tab.get (n + 1) := by
  subst e; funext t k; simp only [Tab.get, h]; cases Nat.beq (Nat.land k (2 ^ n)) 0 <;> rfl

theorem set_step {α : Type} (n w : Nat) (e : w = 2 ^ n) {U : Tab α n → Nat → α → Tab α n} (h : U = Tab.set n) : (fun (t : Two (Tab α n)) k x =>
    (fun (u : Two (Tab α n)) (c : Bool) => (fun r => (Bool.rec ⟨u.1, r⟩ ⟨r, u.2⟩ c : Two (Tab α n))) (U (Bool.rec u.2 u.1 c) k x)) t (Nat.beq (Nat.land k w) 0)) = Tab.set (n + 1) := by
  subst e; funext t k x; simp only [Tab.set, h]; cases Nat.beq (Nat.land k (2 ^ n)) 0 <;> rfl

/-- That the unrolled form is the function, level by level. -/
def unrolledEq (α : Expr) (n : Nat) (set : Bool) : MetaM Expr := do
  let f (i : Nat) := mkApp2 (mkConst (if set then ``Tab.set else ``Tab.get)) α (mkRawNatLit i)
  let mut h ← mkEqRefl (f 0)
  for i in [0:n] do
    let name ← mkAuxDeclName (.mkSimple s!"level{i}")
    addDecl (.thmDecl { name, levelParams := [], type := ← mkEq (← unrolled α (i + 1) set) (f (i + 1))
                        value := mkApp6 (mkConst (if set then ``set_step else ``get_step)) α (mkRawNatLit i) (mkRawNatLit (2 ^ i)) (← mkEqRefl (mkRawNatLit (2 ^ i))) (← unrolled α i set) h })
    h := mkConst name
  pure h
elab "unrolled_eq " α:term:max n:num set:num : tactic => Tactic.liftMetaFinishingTactic fun g => do
  let name ← mkAuxDeclName `all
  addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars (← g.getType), value := ← unrolledEq (← (Term.elabType α).run') n.getNat (set.getNat == 1) })
  g.assign (mkConst name)

/-- `tab_access g s : α, n` defines the unrolled forms, with `g_eq` and `s_eq`. -/
macro "tab_access " g:ident s:ident " : " α:term:max ", " n:num : command => do
  let id (x : Ident) (t : String) := mkIdent (x.getId.appendAfter t)
  `(def $(id g "C") : Tab $α $n → Nat → $α := Tab.get $n
    noncomputable def $g : Tab $α $n → Nat → $α := get% $α $n
    @[csimp] theorem $(id g "_eq") : @$g = @$(id g "C") := by unrolled_eq $α $n 0
    def $(id s "C") : Tab $α $n → Nat → $α → Tab $α $n := Tab.set $n
    noncomputable def $s : Tab $α $n → Nat → $α → Tab $α $n := set% $α $n
    @[csimp] theorem $(id s "_eq") : @$s = @$(id s "C") := by unrolled_eq $α $n 1)

/-- `k n`; the kernel passes the number itself, and so finds results that it has kept. -/
def forcedC {α : Type} (n : Nat) (k : Nat → α) : α := k n
noncomputable def forced {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m) (Nat.add n 1)
@[csimp] theorem forced_eq : @forced = @forcedC := rfl

/-! ## Marks: 128 parts of 4096 numbers of 32 bits -/
abbrev Mem := Tab Nat 7
tab_access Mem.part Mem.withPart : Nat, 7

namespace Mem
/-- `n` marks from `a` on, within one part. -/
def near (m : Mem) (a n : Nat) : Nat := forced (Nat.shiftRight a 12) fun j => Nat.mod (Nat.shiftRight (part m j) (Nat.mul 32 (Nat.land a 4095))) (Nat.pow 2 (Nat.mul 32 n))
def putNear (m : Mem) (a n x : Nat) : Mem :=
  forced (Nat.shiftRight a 12) fun j => withPart m j (Nat.xor (part m j) (Nat.shiftLeft (Nat.xor (m.near a n) x) (Nat.mul 32 (Nat.land a 4095))))
def inside (a n : Nat) : Bool := Nat.ble (Nat.add (Nat.land a 4095) n) 4096 && Nat.ble (Nat.add a n) 524288
def get (m : Mem) (a : Nat) : Nat := bif Nat.ble 524288 a then 0 else m.near a 1
def put (m : Mem) (a x : Nat) : Mem := bif Nat.ble 524288 a then m else m.putNear a 1 x
/-- Copies `n` marks from `a` in `o` to `d` in `m`, in as many steps as the list is long; each goes to the end of a part. -/
def copy (o : Mem) : List Unit → Mem → Nat → Nat → Nat → Option Mem
  | [], m, _, _, n => bif Nat.beq n 0 then some m else none
  | _ :: r, m, d, a, n =>
    let k := min n (min (4096 - Nat.land d 4095) (4096 - Nat.land a 4095))
    bif inside d k && inside a k then copy o r (m.putNear d k (o.near a k)) (d + k) (a + k) (n - k) else none
def ones (n : Nat) : Nat := Nat.div (Nat.pow 2 (Nat.mul 32 n)) 4294967295
/-- Sets `n` marks from `d` on to `x`, which is 0 or 1. -/
def fill (x : Nat) : List Unit → Mem → Nat → Nat → Option Mem
  | [], m, _, n => bif Nat.beq n 0 then some m else none
  | _ :: r, m, d, n =>
    let k := min n (4096 - Nat.land d 4095)
    bif inside d k then fill x r (m.putNear d k (x * ones k)) (d + k) (n - k) else none
def turns (n : Nat) : List Unit := .replicate (2 * (n / 4096) + 3) ()
/-- The marks `x`, `x + 1`, .. -/
def rising : Nat → Nat → Nat
  | _, 0 => 0
  | x, n + 1 => x + 4294967296 * rising (x + 1) n
def risingFrom (x n : Nat) : Nat := Nat.add (Nat.mul x (ones n)) (rising 0 n)
end Mem
end NistP.GoSmall
