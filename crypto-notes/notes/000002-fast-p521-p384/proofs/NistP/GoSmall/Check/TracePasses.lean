import NistP.GoSmall.Check.TraceKernel
/-! # The passes over calls that follow secrets, in forms that suit the kernel (not trusted) -/
namespace NistP.GoSmall.Trace
open Lean Meta Elab Isa.Kernel

def bitsAt (s a n : Nat) : Nat := Nat.mod (Nat.shiftRight s a) (Nat.pow 2 n)
def putBits (s d n x : Nat) : Nat := Nat.xor s (Nat.shiftLeft (Nat.xor (bitsAt s d n) x) d)

def putRun (s a n : Nat) (b : Bool) : Nat := putBits s a n (bif b then Nat.pow 2 n - 1 else 0)
/-- `Secrets.mark`, a run of numbers at a time; the `n` from `a` on are still to be set to `b`. -/
def putAll : List (Nat × Bool) → Nat → Nat → Bool → Nat → Nat
  | [], a, n, b, s => putRun s a n b
  | (i, c) :: r, a, n, b, s => bif Nat.beq i (a + n) && (bif c then b else !b) then forced (n + 1) (putAll r a · b s) else forced (putRun s a n b) (putAll r i 1 c)

def Secrets.prim (L : Ways) (T : Secrets) (name : String) (args : List Arg) (first count : Nat) : Option Secrets := do
  let a ← L.opened (fun _ => 0) name args first count
  let given := Call.takes ⟨name, args, first, count⟩ T.data
  let among (l : List Src) := given || l.any (·.cells.any T.cells.testBit)
  let lanes := a.lanes.map fun x => (x.1.cells, among <| match x.2 with
    | .mul a b | .add a b | .sub a b => [a, b] | .lin a b => a ++ b | .cast .. => [] | .join l .. | .chain _ l _ => l | .scale a .. => [a])
  let reads := given || lanes.any (·.2) || a.outs.any fun | .get a => among [a] | .table _ _ l => among l | .fn .. => given
  guard (!reads || Call.quiet ⟨name, args, first, count⟩ || finishes.contains name)
  forced (putAll (a.junk.map (·, true) ++ lanes.flatMap fun x => x.1.map (·, x.2)) 0 0 false T.cells) fun cells =>
  forced (if reads then T.data.more first count else T.data) fun data => pure ⟨data, cells⟩

def Secrets.fast (L : Ways) (T : Secrets) : Call → Option Secrets
  | ⟨name, args, first, count⟩ =>
    match L.quick (fun _ => 0) name args with
    | some ⟨_, w, (z, _), (x, _), (y, _)⟩ =>
      bif Nat.beq count 0 && quietNames.contains name then
        forced (putBits T.cells z w (bif Nat.beq (bitsAt T.cells x w) 0 && Nat.beq (bitsAt T.cells y w) 0 then 0 else Nat.pow 2 w - 1)) fun cells => some ⟨T.data, cells⟩
      else T.prim L name args first count
    | none => match kindOf name args with
      | .copy d a n => forced (putBits T.cells d n (bitsAt T.cells a n)) fun cells => some ⟨T.data, cells⟩
      | .zero d n => forced (putBits T.cells d n 0) fun cells => some ⟨T.data, cells⟩
      | .skip => some T
      | .prim => T.prim L name args first count

def Secrets.fastBlind (L : Ways) (T : Secrets) : Call → Option Secrets
  | ⟨name, args, first, count⟩ =>
    bif !scans.contains name || args.any (fun | .tab h .. => T.data.testBit h | _ => false) then
      T.fast L ⟨name, args, first, count⟩ else none

def keepsFast (L : Ways) (out : Bits) : Call → Bool
  | ⟨name, args, first, count⟩ =>
    match L.quick (fun _ => 0) name args with
    | some q => Nat.beq count 0 && Nat.beq (bitsAt out q.z.1 q.w) 0
    | none => match kindOf name args with
      | .copy d _ n => Nat.beq (bitsAt out d n) 0
      | .prim => (L.opened (fun _ => 0) name args first count).any fun a => (a.lanes.flatMap (·.1.cells) ++ if name = "lent" then [] else a.junk).all (!out.testBit ·)
      | _ => true

def test (f : Call → Bool) (_ : Unit) (c : Call) : Option Unit := bif f c then some () else none
theorem all_of_fold {f : Call → Bool} : ∀ {l : List Call} {u}, l.foldlM (test f) () = some u → l.all f = true
  | [], _, _ => rfl
  | c :: l, _, h => by
    simp only [List.foldlM_cons, test, List.all_cons] at h ⊢
    cases e : f c <;> rw [e] at h
    · cases h
    · exact all_of_fold h

variable {L : Layout} {g b : Secrets → Call → Option Secrets}
theorem guards_ret (e : Secrets.step L = g) {last T a v U} (h : a.foldlM g T = some U) : Tree.guards L last T [] (.ret a v) = true := by simp [Tree.guards, Secrets.after, e, h]
theorem guards_last {last T a h y n} (k : last (.fork a h y n) = true) : Tree.guards L last T [] (.fork a h y n) = true := k
def refusal (v : List Arg) : Bool := v.contains (.items 0) && v.all (· matches .items _ | .int _ | .const 0)
theorem refuses_ret (e : Secrets.step L = g) {T c v V} (x : refusal v = true) (w : c.foldlM g T = some V) : Tree.refuses L T (.ret c v) = true := by
  simp only [Tree.refuses, Secrets.after, e, w, Option.isSome_some, Bool.and_true]; exact x
theorem guards_free (e : Secrets.step L = g) {last T r a h y n U} (x : a.foldlM g T = some U) (z : (!U.data.testBit h) = true)
    (w : y.refuses L U = true) (k : Tree.guards L last U r n = true) : Tree.guards L last T ("" :: r) (.fork a h y n) = true := by
  simp [Tree.guards, Secrets.after, e, x, w, k, ← Bool.not_eq_true', z]
theorem guards_not (e : Secrets.step L = g) {last T r a h y n U} (x : a.foldlM g T = some U) (z : (!U.data.testBit h) = true)
    (w : n.refuses L U = true) (k : Tree.guards L last U r y = true) : Tree.guards L last T ("!" :: r) (.fork a h y n) = true := by
  simp [Tree.guards, Secrets.after, e, x, w, k, ← Bool.not_eq_true', z]
theorem guards_asked (e : Secrets.step L = g) {last T f r a h y n U} (o : (f != "" && f != "!") = true) (x : a.dropLast.foldlM g T = some U) (z : asked f a h = true)
    (w : y.refuses L U = true) (k : Tree.guards L last U r n = true) : Tree.guards L last T (f :: r) (.fork a h y n) = true := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at o
  have : (f == "" || f == "!") = false := by simp [o]
  simp [Tree.guards, Secrets.after, e, this, o.2, x, z, w, k]
theorem blinded_ret (e : Secrets.blind L = b) {T a v U} (h : a.foldlM b T = some U) : Tree.blinded L T (.ret a v) = true := by simp [Tree.blinded, e, h]
theorem blinded_fork (e : Secrets.blind L = b) {T a h y n U} (x : a.dropLast.foldlM b T = some U) (k : y.blinded L U = true) (l : n.blinded L U = true) :
    Tree.blinded L T (.fork a h y n) = true := by
  simp [Tree.blinded, e, x, k, l]
theorem keeps_fork {out a h y n} (x : a.all (Call.keeps L out) = true) (p : y.keeps L out = true) (q : n.keeps L out = true) : (Tree.fork a h y n).keeps L out = true := by
  simp only [Tree.keeps, x, p, q, Bool.and_self]
theorem spares_more {n s d} : Tree.spares n .more s d = true := rfl
theorem spares_ret {n a v s d u} (h : a.foldlM (spare n) (s, d) = some u) : Tree.spares n (.ret a v) s d = true := by simp [Tree.spares, h]
theorem spares_fork {n a h y z s d u} (x : a.foldlM (spare n) (s, d) = some u) (p : y.spares n u.1 u.2 = true) (q : z.spares n u.1 u.2 = true) :
    Tree.spares n (.fork a h y z) s d = true := by simp [Tree.spares, x, p, q]

end NistP.GoSmall.Trace
