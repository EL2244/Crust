import NistP.Edge.Core
/-!
# Big-step semantics of C

`Ev` is the semantics of the language of `Edge/Core.lean`, without a bound on steps: from variables and a memory, a task ends
with values or a jump, new variables, a new memory and a leakage trace (latest event first). An external function acts by `X`
and leaks `Λ` besides its arguments. `Proof/Top/BigAgree.lean` proves that `Ev` is deterministic and agrees with the interpreter.
-/
namespace PQ
open NistP.Edge

/-- The operands of an operation, evaluated from left to right. -/
def operands : Code → Option (List Code)
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .brk | .cont => some []
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => some [a]
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b => some [a, b]
  | .copy _ a b c | .fill a b c => some [a, b, c]
  | .apart a b c d => some [a, b, c, d]
  | _ => none

/-- The effect of an operation on the values of its operands. -/
def action : Code → List Val → M Val
  | .unset, [] => pure .unset
  | .num n, [] => pure (.int n)
  | .fn f, [] => pure (.fn f)
  | .glob g, [] => do let n ← must (← look (·[g]?.map (·.cells.size))); pure (.ptr ⟨g, 0, n, 0⟩)
  | .get x, [] => act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)
  | .brk, [] => throw .brk
  | .cont, [] => throw .cont
  | .ret _, [v] => throw (.ret v)
  | .set x _, [v] => do assign x v; pure v
  | .cast s t _, [.int a] => pure (.int (t.pat (s.val a)))
  | .load n _, [.ptr p] => do must (decode (← fetch p n n))
  | .alloca _, [.int n] => do see [.word n]; birth n 16
  | .bin o t _ _, [.int a, .int b] => do let r ← must (o.eval t a b); see (o.shows a b r); pure (.int r)
  | .step size t _ _, [.ptr p, .int i] =>
    let o := p.off + size * t.val i
    if p.lo ≤ o ∧ o ≤ p.hi then pure (.ptr { p with off := o.toNat }) else stuck
  | .narrow .., [.ptr p, .int n] =>
    if p.lo ≤ p.off ∧ p.off + n ≤ p.hi then pure (.ptr { p with lo := p.off, hi := p.off + n }) else stuck
  | .store n _ _, [.ptr p, v] => do put p (← must (encode n v)) n; pure v
  | .copy over _ _ _, [.ptr d, .ptr s, .int n] =>
    if over || d.apart n s n then do put d (← fetch s n 1) 1; pure (.ptr d) else stuck
  | .fill .., [.ptr d, .int v, .int n] => do put d (.replicate n (.byte (UInt8.ofNat v))) 1; pure (.ptr d)
  | .apart .., [.ptr p, .int n, .ptr q, .int k] => if p.apart n q k then pure .unset else stuck
  | _, _ => stuck

def arguments : Code → List Code
  | .arg a r => a :: arguments r
  | _ => []

def closed : Code → Bool
  | .arg _ r => closed r
  | .nil => true
  | _ => false

inductive Task where
  | code (c : Code)
  | list (l : List Code)
  | call (f : String) (args : List Val)

abbrev End := Except Jump (List Val)

def End.outlive (b : Nat) : End → End
  | .ok l => .ok (l.map (·.outlive b))
  | .error (.ret v) => .error (.ret (v.outlive b))
  | e => e

/-- The result of a loop after an iteration; `none` if the loop continues. -/
def End.leaves : End → Option End
  | .ok _ => none
  | .error .brk => some (.ok [.unset])
  | e => some e

/-- The return value of a function, from the result of its body. -/
def End.value : End → Option Val
  | .ok _ => some .unset
  | .error (.ret v) => some v
  | _ => none

abbrev Leak := String → List Val → Mem → List Event

inductive Ev (P : Program) (X : Outside) (Λ : Leak) : Task → Array Val → Mem → End → Array Val → Mem → List Event → Prop
  | nil {v m} : Ev P X Λ (.list []) v m (.ok []) v m []
  | cons {a r v m x v1 m1 l1 e v2 m2 l2} : Ev P X Λ (.code a) v m (.ok [x]) v1 m1 l1 → Ev P X Λ (.list r) v1 m1 e v2 m2 l2 →
      Ev P X Λ (.list (a :: r)) v m (e.map (x :: ·)) v2 m2 (l2 ++ l1)
  | consJump {a r v m j v1 m1 l1} : Ev P X Λ (.code a) v m (.error j) v1 m1 l1 → Ev P X Λ (.list (a :: r)) v m (.error j) v1 m1 l1
  | op {c a v m xs v1 m1 l1 e v2 m2 l2} : operands c = some a → Ev P X Λ (.list a) v m (.ok xs) v1 m1 l1 →
      action c xs ⟨v1, m1, []⟩ = some (e, ⟨v2, m2, l2⟩) → Ev P X Λ (.code c) v m (e.map ([·])) v2 m2 (l2 ++ l1)
  | opJump {c a v m j v1 m1 l1} : operands c = some a → Ev P X Λ (.list a) v m (.error j) v1 m1 l1 →
      Ev P X Λ (.code c) v m (.error j) v1 m1 l1
  | seq {a b v m x v1 m1 l1 e v2 m2 l2} : Ev P X Λ (.code a) v m (.ok x) v1 m1 l1 → Ev P X Λ (.code b) v1 m1 e v2 m2 l2 →
      Ev P X Λ (.code (.seq a b)) v m e v2 m2 (l2 ++ l1)
  | ite {c a b v m x t v1 m1 l1 e v2 m2 l2} : Ev P X Λ (.code c) v m (.ok [x]) v1 m1 l1 → x.truth = some t →
      Ev P X Λ (.code (if t then a else b)) v1 m1 e v2 m2 l2 → Ev P X Λ (.code (.ite c a b)) v m e v2 m2 (l2 ++ .turn t :: l1)
  | scope {x n al body v m k v1 m1 l1 e v2 m2 l2} : Ev P X Λ (.code n) v m (.ok [.int k]) v1 m1 l1 → x < v1.size →
      Ev P X Λ (.code body) (v1.setIfInBounds x (.ptr ⟨m1.size, 0, k, 0⟩)) (m1.push ⟨.replicate k .unset, true, al, none, 0⟩) e v2 m2 l2 →
      Ev P X Λ (.code (.scope x n al body)) v m (e.outlive m1.size) (v2.map (·.outlive m1.size)) (m2.shrink m1.size) (l2 ++ .word k :: l1)
  /-- A jump out of the first part of a sequence, a condition, a size or a callee. -/
  | jump {c a v m j v1 m1 l1} : (∃ b, c = .seq a b) ∨ (∃ b d, c = .ite a b d) ∨ (∃ x al b, c = .scope x a al b) ∨ (∃ b, c = .call a b) →
      Ev P X Λ (.code a) v m (.error j) v1 m1 l1 → Ev P X Λ (.code c) v m (.error j) v1 m1 l1
  | leave {body next v m j e v1 m1 l1} : Ev P X Λ (.code body) v m (.error j) v1 m1 l1 → j ≠ .cont → End.leaves (.error j) = some e →
      Ev P X Λ (.code (.loop body next)) v m e v1 m1 l1
  | leaveNext {body next v m e1 v1 m1 l1 e2 e v2 m2 l2} : Ev P X Λ (.code body) v m e1 v1 m1 l1 → e1.isOk ∨ e1 = .error .cont →
      Ev P X Λ (.code next) v1 m1 e2 v2 m2 l2 → e2.leaves = some e → Ev P X Λ (.code (.loop body next)) v m e v2 m2 (l2 ++ l1)
  | again {body next v m e1 v1 m1 l1 x v2 m2 l2 e v3 m3 l3} : Ev P X Λ (.code body) v m e1 v1 m1 l1 → e1.isOk ∨ e1 = .error .cont →
      Ev P X Λ (.code next) v1 m1 (.ok x) v2 m2 l2 → Ev P X Λ (.code (.loop body next)) v2 m2 e v3 m3 l3 →
      Ev P X Λ (.code (.loop body next)) v m e v3 m3 (l3 ++ (l2 ++ l1))
  | call {f args g v m v1 m1 l1 xs v2 m2 l2 e v3 m3 l3} : Ev P X Λ (.code f) v m (.ok [.fn g]) v1 m1 l1 → closed args = true →
      Ev P X Λ (.list (arguments args)) v1 m1 (.ok xs) v2 m2 l2 → .unset ∉ xs → Ev P X Λ (.call g xs) v2 m2 e v3 m3 l3 →
      Ev P X Λ (.code (.call f args)) v m e v3 m3 (l3 ++ (l2 ++ l1))
  | callJump {f args g v m v1 m1 l1 j v2 m2 l2} : Ev P X Λ (.code f) v m (.ok [.fn g]) v1 m1 l1 →
      Ev P X Λ (.list (arguments args)) v1 m1 (.error j) v2 m2 l2 → Ev P X Λ (.code (.call f args)) v m (.error j) v2 m2 (l2 ++ l1)
  | outside {f args v m r m'} : P.funcs.lookup f = none → X f args m = some (r, m') →
      Ev P X Λ (.call f args) v m (.ok [r]) v m' (Λ f args m ++ [.call f args])
  | inside {f args F v m e r v1 m1 l1} : P.funcs.lookup f = some F → args.length = F.params → F.params ≤ F.vars →
      Ev P X Λ (.code F.body) (args.toArray ++ Array.replicate (F.vars - F.params) .unset) m e v1 m1 l1 → e.value = some r →
      Ev P X Λ (.call f args) v m (.ok [r.outlive m.size]) v (m1.shrink m.size) (l1 ++ [.call f []])

end PQ
