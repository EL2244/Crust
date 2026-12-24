import NistP.Arith.Spec
/-!
# Sparse integer polynomials, intervals and tries for the arithmetic checker

A monomial is a number whose base-2^20 digits are the variables (largest first); variable 0 stands
for 1.  Polynomials are kept sorted so that equal monomials meet, but no theorem depends on that.
All functions are structurally recursive so that the kernel can run them.
-/
namespace NistP.Arith

/-! ## Tries keyed by numbers -/

/-- A search tree.  `gap lo d g` is an empty tree that is going to hold the keys from `lo` to `lo + 2^d`
and, if `g`, beyond; this only serves to keep the tree balanced. -/
inductive Trie (α : Type) where
  | gap (lo d : Nat) (grow : Bool)
  | val (k : Nat) (v : α)
  | node (p : Nat) (l r : Trie α)

/-- The empty map. -/
def Trie.leaf : Trie α := .gap 0 6 true

instance : Inhabited (Trie α) := ⟨.leaf⟩

def Trie.getC : Trie α → Nat → Option α
  | .gap .., _ => none
  | .val j v, k => if j = k then some v else none
  | .node p l r, k => if p ≤ k then r.getC k else l.getC k

def Trie.closedC (x : α) (k : Nat) : Nat → Nat → Trie α
  | 0, _ => .val k x
  | d + 1, lo => if lo + 1 <<< d ≤ k then .node (lo + 1 <<< d) (.gap lo d false) (Trie.closedC x k d (lo + 1 <<< d))
      else .node (lo + 1 <<< d) (Trie.closedC x k d lo) (.gap (lo + 1 <<< d) d false)

def Trie.openC (x : α) (k : Nat) : Nat → Nat → Nat → Trie α
  | 0, _, _ => .val k x
  | f + 1, lo, d => if lo + 1 <<< d ≤ k then .node (lo + 1 <<< d) (.gap lo d false) (Trie.openC x k f (lo + 1 <<< d) (d + 2))
      else .node (lo + 1 <<< d) (Trie.closedC x k d lo) (.gap (lo + 1 <<< d) (d + 2) true)

def Trie.setC (x : α) : Trie α → Nat → Trie α
  | .gap lo d g, k => if g then Trie.openC x k 32 lo d else Trie.closedC x k d lo
  | .val j v, k => if j = k then .val k x else if j ≤ k then .node k (.val j v) (.val k x)
      else .node j (.val k x) (.val j v)
  | .node p l r, k => if p ≤ k then .node p l (r.setC x k) else .node p (l.setC x k) r

/-! ## Intervals -/

def Rng.Has (r : Rng) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi
def Rng.pt (c : Int) : Rng := ⟨c, c⟩
def Rng.addC (a b : Rng) : Rng := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Rng.subC (a b : Rng) : Rng := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Rng.scaleC (c : Int) (a : Rng) : Rng := if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩
def Rng.mulC (a b : Rng) : Rng :=
  if 0 ≤ a.lo && 0 ≤ b.lo then ⟨a.lo * b.lo, a.hi * b.hi⟩ else
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
def Rng.sq (a : Rng) : Rng :=
  if 0 ≤ a.lo then ⟨a.lo * a.lo, a.hi * a.hi⟩ else if a.hi ≤ 0 then ⟨a.hi * a.hi, a.lo * a.lo⟩
  else ⟨0, max (a.lo * a.lo) (a.hi * a.hi)⟩
def Rng.meetC (a b : Rng) : Rng := ⟨max a.lo b.lo, min a.hi b.hi⟩
/-- The hull; an empty interval is ignored. -/
def Rng.join (a b : Rng) : Rng :=
  if a.hi < a.lo then b else if b.hi < b.lo then a else ⟨min a.lo b.lo, max a.hi b.hi⟩
def Rng.empty : Rng := ⟨1, 0⟩
def Rng.withinC (a : Rng) (lo hi : Int) : Bool := lo ≤ a.lo && a.hi ≤ hi
/-- Range of `x / d` (floor) for `x` in the range, `d > 0`. -/
def Rng.fdivC (a : Rng) (d : Int) : Rng := ⟨a.lo / d, a.hi / d⟩
/-- Range of `y` for `d * y` in the range, `d > 0`. -/
def Rng.exactDiv (a : Rng) (d : Int) : Rng := ⟨-((-a.lo) / d), a.hi / d⟩
/-- The members of the range that are congruent to `r` modulo `d > 0`. -/
def Rng.residue (a : Rng) (d r : Int) : Rng := ⟨a.lo + (r - a.lo) % d, a.hi - (a.hi - r) % d⟩

def pow2 (k : Nat) : Int := Int.ofNat (2 ^ k)

/-! ## Monomials -/

def monoBase : Nat := 1048576

def Mono.insC (v : Nat) : Nat → Nat → Nat
  | 0, m => m * 1048576 + v
  | f + 1, m => if m = 0 then v else if v ≤ m % 1048576 then m * 1048576 + v
      else Mono.insC v f (m / 1048576) * 1048576 + m % 1048576

def Mono.mulAuxC : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if b = 0 then a else Mono.mulAuxC f (Mono.insC (b % 1048576) a a) (b / 1048576)

def Mono.mulC (a b : Nat) : Nat := Mono.mulAuxC b a b

/-- Removes one occurrence of the variable `v`. -/
def Mono.remove (v : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, m => if m = 0 then none else if m % 1048576 = v then some (m / 1048576) else
      match Mono.remove v f (m / 1048576) with
      | none => none
      | some r => some (r * 1048576 + m % 1048576)

/-- All variables are below `n`. -/
def Mono.belowC (n : Nat) : Nat → Nat → Bool
  | 0, m => m = 0
  | f + 1, m => m = 0 || (m % 1048576 < n && Mono.belowC n f (m / 1048576))

def Mono.rangeC (at' : Trie Rng) : Nat → Nat → Option Rng
  | 0, m => if m = 0 then some (.pt 1) else none
  | f + 1, m =>
    if m = 0 then some (.pt 1) else
    match at'.getC (m % 1048576) with
    | none => none
    | some r =>
      if m / 1048576 = 0 then some r
      else if m / 1048576 % 1048576 = m % 1048576 then
        (Mono.rangeC at' f (m / 1048576 / 1048576)).map (Rng.mulC r.sq)
      else (Mono.rangeC at' f (m / 1048576)).map (Rng.mulC r)

/-! ## Polynomials -/

inductive Poly where
  | nil
  | cons (c : Int) (m : Nat) (rest : Poly)
  deriving DecidableEq, Repr, Inhabited

namespace Poly

def const (c : Int) : Poly := if c = 0 then .nil else .cons c 0 .nil
def var (v : Nat) : Poly := .cons 1 v .nil

def scaleAuxC (k : Int) : Poly → Poly
  | .nil => .nil
  | .cons c m p => .cons (k * c) m (scaleAuxC k p)

def scaleC (k : Int) (p : Poly) : Poly := if k = 0 then .nil else if k = 1 then p else scaleAuxC k p

/-- Merges the term `c m` and the rest `p` into a polynomial; `ih` does so for `p`. -/
def addGo (c : Int) (m : Nat) (p : Poly) (ih : Poly → Poly) : Poly → Poly
  | .nil => .cons c m p
  | .cons d n q =>
    if m = n then (if c + d = 0 then ih q else .cons (c + d) m (ih q))
    else if m ≤ n then .cons d n (addGo c m p ih q) else .cons c m (ih (.cons d n q))

def addC : Poly → Poly → Poly
  | .nil => fun q => q
  | .cons c m p => addGo c m p (addC p)

def addScaledGo (k c : Int) (m : Nat) (p : Poly) (ih : Poly → Poly) : Poly → Poly
  | .nil => .cons c m p
  | .cons d n q =>
    if m = n then (if c + k * d = 0 then ih q else .cons (c + k * d) m (ih q))
    else if m ≤ n then .cons (k * d) n (addScaledGo k c m p ih q) else .cons c m (ih (.cons d n q))

def addScaledC (k : Int) : Poly → Poly → Poly
  | .nil => scaleAuxC k
  | .cons c m p => addScaledGo k c m p (addScaledC k p)

def subC (p q : Poly) : Poly := addScaledC (-1) p q
/-- `p + k * q`. -/
def addMulC (p : Poly) (k : Int) (q : Poly) : Poly :=
  if k = 0 then p else if k = 1 then addC p q else addScaledC k p q

def mulTermC (k : Int) (n : Nat) : Poly → Poly
  | .nil => .nil
  | .cons c m p => .cons (k * c) (Mono.mulC m n) (mulTermC k n p)

def mulC (p : Poly) : Poly → Poly
  | .nil => .nil
  | .cons d n q => addC (mulTermC d n p) (mulC p q)

/-- Every coefficient is a multiple of `d` (for `d = 0`: is zero). -/
def allDvdC (d : Int) : Poly → Bool
  | .nil => true
  | .cons c _ p => c % d == 0 && allDvdC d p

def divBy (d : Int) : Poly → Poly
  | .nil => .nil
  | .cons c m p => .cons (c / d) m (divBy d p)

/-- Coefficients modulo `d`, zero terms dropped; small ones are left alone. -/
def reduceC (d : Int) : Poly → Poly
  | .nil => .nil
  | .cons c m p =>
    if -d < c && c < d then .cons c m (reduceC d p)
    else if c % d = 0 then reduceC d p else .cons (c % d) m (reduceC d p)

def varsLtC (n : Nat) : Poly → Bool
  | .nil => true
  | .cons _ m p => Mono.belowC n m m && varsLtC n p

def rangeC (at' : Trie Rng) : Poly → Option Rng
  | .nil => some (.pt 0)
  | .cons c m p =>
    match Mono.rangeC at' m m, rangeC at' p with
    | some r, some s => some ((r.scaleC c).addC s)
    | _, _ => none

end Poly

/-! ## The same functions for the kernel

Written with recursors and the operations on natural numbers that the kernel computes directly, the
functions reduce several times faster.  Each is proved equal to its readable form, which the compiler uses. -/

theorem rec_cond {β : Type} (a b : β) (c : Bool) : (Bool.rec a b c : β) = if c = true then b else a := by
  cases c <;> rfl
theorem beq_true (a b : Nat) : (Nat.beq a b = true) = (a = b) := by simp
theorem ble_true (a b : Nat) : (Nat.ble a b = true) = (a ≤ b) := by simp
theorem land_one (k : Nat) : Nat.land k 1 = k % 2 := Nat.and_one_is_mod k
theorem shr_one (k : Nat) : Nat.shiftRight k 1 = k / 2 := Nat.shiftRight_eq_div_pow k 1
theorem land_digit (k : Nat) : Nat.land k 1048575 = k % 1048576 := Nat.and_two_pow_sub_one_eq_mod k 20
theorem shr_digit (k : Nat) : Nat.shiftRight k 20 = k / 1048576 := Nat.shiftRight_eq_div_pow k 20

noncomputable def subNat (m n : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub n (Nat.succ m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
noncomputable def negNat (m : Nat) : Int := Nat.rec (Int.ofNat 0) (fun p _ => Int.negSucc p) m
noncomputable def iadd (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => subNat m (Nat.succ n)) b)
    (fun m => Int.rec (fun n => subNat n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
noncomputable def ineg (a : Int) : Int := Int.rec (fun m => negNat m) (fun m => Int.ofNat (Nat.succ m)) a
noncomputable def isub (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => subNat m n) (fun n => Int.ofNat (Nat.succ (Nat.add m n))) b)
    (fun m => Int.rec (fun n => Int.negSucc (Nat.add m n)) (fun n => subNat n m) b) a
noncomputable def imul (a b : Int) : Int :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.mul m n)) (fun n => negNat (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => negNat (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a
noncomputable def ile (a b : Int) : Bool :=
  Int.rec (fun m => Int.rec (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => true) (fun n => Nat.ble n m) b) a
noncomputable def izero (a : Int) : Bool := Int.rec (fun m => Nat.beq m 0) (fun _ => false) a
noncomputable def iabs (a : Int) : Nat := Int.rec (fun m => m) (fun m => Nat.succ m) a
/-- Floor division by a natural number. -/
noncomputable def idiv (a : Int) (d : Nat) : Int :=
  Int.rec (fun m => Int.ofNat (Nat.div m d)) (fun m => Nat.rec (Int.ofNat 0) (fun _ _ => Int.negSucc (Nat.div m d)) d) a

theorem subNat_eq (m n : Nat) : subNat m n = (m : Int) - n := by
  simp only [subNat, rec_cond, ble_true, Nat.sub_eq, Int.ofNat_eq_natCast]; split <;> omega
theorem negNat_eq (m : Nat) : negNat m = -(m : Int) := by cases m <;> rfl
theorem iadd_eq (a b : Int) : iadd a b = a + b := by
  cases a <;> cases b <;> simp only [iadd, subNat_eq, Nat.add_eq, Int.ofNat_eq_natCast] <;> omega
theorem ineg_eq (a : Int) : ineg a = -a := by cases a <;> simp only [ineg, negNat_eq] <;> rfl
theorem isub_eq (a b : Int) : isub a b = a - b := by
  cases a <;> cases b <;> simp only [isub, subNat_eq, Nat.add_eq, Int.ofNat_eq_natCast] <;> omega
theorem imul_eq (a b : Int) : imul a b = a * b := by cases a <;> cases b <;> simp only [imul, negNat_eq] <;> rfl
theorem ile_eq (a b : Int) : ile a b = decide (a ≤ b) := by
  cases a <;> cases b <;> simp only [ile, Int.ofNat_eq_natCast] <;> rw [Bool.eq_iff_iff] <;>
    simp only [ble_true, decide_eq_true_eq, Bool.false_eq_true, false_iff, true_iff] <;> omega
theorem izero_eq (a : Int) : izero a = decide (a = 0) := by
  cases a <;> simp only [izero, Int.ofNat_eq_natCast] <;> rw [Bool.eq_iff_iff] <;>
    simp only [beq_true, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> omega
theorem iabs_eq (a : Int) : iabs a = a.natAbs := by cases a <;> rfl
theorem idiv_eq (a : Int) (d : Nat) : idiv a d = a / (d : Int) := by cases a <;> cases d <;> rfl
noncomputable def imin (a b : Int) : Int := Bool.rec b a (ile a b)
noncomputable def imax (a b : Int) : Int := Bool.rec a b (ile a b)
theorem imin_eq (a b : Int) : imin a b = min a b := by simp only [imin, rec_cond, ile_eq, decide_eq_true_eq]; omega
theorem imax_eq (a b : Int) : imax a b = max a b := by simp only [imax, rec_cond, ile_eq, decide_eq_true_eq]; omega

/-- Passes on the number as a literal. -/
noncomputable def lit {β : Type} (n : Nat) (k : Nat → β) : β := Nat.rec (k 0) (fun p _ => k p) (Nat.succ n)
theorem lit_eq {β : Type} (n : Nat) (k : Nat → β) : lit n k = k n := rfl

noncomputable def Trie.get (t : Trie α) (k : Nat) : Option α :=
  lit k fun k => Trie.rec (fun _ _ _ => none) (fun j v => Bool.rec none (some v) (Nat.beq j k))
    (fun p _ _ a b => Bool.rec a b (Nat.ble p k)) t
noncomputable def Trie.closed (x : α) (k d : Nat) : Nat → Trie α :=
  Nat.rec (motive := fun _ => Nat → Trie α) (fun _ => .val k x)
    (fun d ih lo => lit (Nat.add lo (Nat.shiftLeft 1 d)) fun p =>
      Bool.rec (.node p (ih lo) (.gap p d false)) (.node p (.gap lo d false) (ih p)) (Nat.ble p k)) d
noncomputable def Trie.open (x : α) (k f : Nat) : Nat → Nat → Trie α :=
  Nat.rec (motive := fun _ => Nat → Nat → Trie α) (fun _ _ => .val k x)
    (fun _ ih lo d => lit (Nat.add lo (Nat.shiftLeft 1 d)) fun p =>
      Bool.rec (.node p (Trie.closed x k d lo) (.gap p (Nat.add d 2) true)) (.node p (.gap lo d false) (ih p (Nat.add d 2)))
        (Nat.ble p k)) f
noncomputable def Trie.set (x : α) (t : Trie α) (k : Nat) : Trie α :=
  lit k fun k => Trie.rec (fun lo d g => Bool.rec (Trie.closed x k d lo) (Trie.open x k 32 lo d) g)
    (fun j v => Bool.rec (Bool.rec (.node j (.val k x) (.val j v)) (.node k (.val j v) (.val k x)) (Nat.ble j k))
      (.val k x) (Nat.beq j k))
    (fun p l r a b => Bool.rec (.node p a r) (.node p l b) (Nat.ble p k)) t

@[csimp] theorem Trie.get_eq : @Trie.get = @Trie.getC := by
  funext α t k
  induction t with
  | gap => rfl
  | val j v => rw [Trie.getC]; simp only [Trie.get, lit_eq, rec_cond, beq_true]
  | node p l r il ir => rw [Trie.getC, ← il, ← ir]; simp only [Trie.get, lit_eq, rec_cond, ble_true]
@[csimp] theorem Trie.closed_eq : @Trie.closed = @Trie.closedC := by
  funext α x k d
  induction d with
  | zero => rfl
  | succ f ih =>
    funext lo; rw [Trie.closedC, ← ih]; simp only [Trie.closed, lit_eq, rec_cond, ble_true]; rfl
@[csimp] theorem Trie.open_eq : @Trie.open = @Trie.openC := by
  funext α x k f
  induction f with
  | zero => rfl
  | succ f ih =>
    funext lo d; rw [Trie.openC, ← ih, ← Trie.closed_eq]; simp only [Trie.open, lit_eq, rec_cond, ble_true]; rfl
@[csimp] theorem Trie.set_eq : @Trie.set = @Trie.setC := by
  funext α x t k
  induction t with
  | gap lo d g => rw [Trie.setC, ← Trie.closed_eq, ← Trie.open_eq]; cases g <;> rfl
  | val j v => rw [Trie.setC]; simp only [Trie.set, lit_eq, rec_cond, beq_true, ble_true]
  | node p l r il ir => rw [Trie.setC, ← il, ← ir]; simp only [Trie.set, lit_eq, rec_cond, ble_true]

noncomputable def Rng.add (a b : Rng) : Rng :=
  Rng.rec (fun p q => Rng.rec (fun r s => ⟨iadd p r, iadd q s⟩) b) a
noncomputable def Rng.sub (a b : Rng) : Rng :=
  Rng.rec (fun p q => Rng.rec (fun r s => ⟨isub p s, isub q r⟩) b) a
noncomputable def Rng.scale (c : Int) (a : Rng) : Rng :=
  Rng.rec (fun p q => Int.rec (fun _ => ⟨imul c p, imul c q⟩) (fun _ => ⟨imul c q, imul c p⟩) c) a
noncomputable def Rng.mul (a b : Rng) : Rng :=
  Rng.rec (fun p q => Rng.rec (fun r s => Bool.rec
    ⟨imin (imin (imul p r) (imul p s)) (imin (imul q r) (imul q s)),
     imax (imax (imul p r) (imul p s)) (imax (imul q r) (imul q s))⟩ ⟨imul p r, imul q s⟩
    (Bool.rec false (ile (.ofNat 0) r) (ile (.ofNat 0) p))) b) a
noncomputable def Rng.meet (a b : Rng) : Rng :=
  Rng.rec (fun p q => Rng.rec (fun r s => ⟨imax p r, imin q s⟩) b) a
noncomputable def Rng.within (a : Rng) (lo hi : Int) : Bool :=
  Rng.rec (fun p q => Bool.rec false (ile q hi) (ile lo p)) a
noncomputable def Rng.fdiv (a : Rng) (d : Int) : Rng :=
  Rng.rec (fun p q => Int.rec (fun n => ⟨idiv p n, idiv q n⟩) (fun _ => ⟨p / d, q / d⟩) d) a

theorem and_rec (a b : Bool) : (Bool.rec false b a : Bool) = (a && b) := by cases a <;> rfl
theorem or_rec (a b : Bool) : (Bool.rec b true a : Bool) = (a || b) := by cases a <;> rfl
@[csimp] theorem Rng.add_eq : @Rng.add = @Rng.addC := by
  funext ⟨_, _⟩ ⟨_, _⟩; simp only [Rng.add, Rng.addC, iadd_eq]
@[csimp] theorem Rng.sub_eq : @Rng.sub = @Rng.subC := by
  funext ⟨_, _⟩ ⟨_, _⟩; simp only [Rng.sub, Rng.subC, isub_eq]
@[csimp] theorem Rng.scale_eq : @Rng.scale = @Rng.scaleC := by
  funext c ⟨_, _⟩; cases c <;> simp only [Rng.scale, Rng.scaleC, imul_eq] <;> rfl
@[csimp] theorem Rng.mul_eq : @Rng.mul = @Rng.mulC := by
  funext ⟨_, _⟩ ⟨_, _⟩
  simp only [Rng.mul, Rng.mulC, and_rec]
  simp only [imul_eq, imin_eq, imax_eq, ile_eq, rec_cond]; rfl
@[csimp] theorem Rng.meet_eq : @Rng.meet = @Rng.meetC := by
  funext ⟨_, _⟩ ⟨_, _⟩; simp only [Rng.meet, Rng.meetC, imin_eq, imax_eq]
@[csimp] theorem Rng.within_eq : @Rng.within = @Rng.withinC := by
  funext ⟨_, _⟩ _ _; simp only [Rng.within, Rng.withinC, and_rec, ile_eq]
@[csimp] theorem Rng.fdiv_eq : @Rng.fdiv = @Rng.fdivC := by
  funext ⟨_, _⟩ d; cases d <;> simp only [Rng.fdiv, Rng.fdivC, idiv_eq] <;> rfl

noncomputable def Mono.ins (v f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun m => Nat.add (Nat.mul m 1048576) v)
    (fun _ ih m => Bool.rec
      (Bool.rec (Nat.add (Nat.mul (ih (Nat.shiftRight m 20)) 1048576) (Nat.land m 1048575))
        (Nat.add (Nat.mul m 1048576) v) (Nat.ble v (Nat.land m 1048575))) v (Nat.beq m 0)) f
noncomputable def Mono.mulAux (f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun a _ => a)
    (fun _ ih a b => Bool.rec (ih (Mono.ins (Nat.land b 1048575) a a) (Nat.shiftRight b 20)) a (Nat.beq b 0)) f
noncomputable def Mono.mul (a b : Nat) : Nat := Mono.mulAux b a b
noncomputable def Mono.below (n f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun m => Nat.beq m 0)
    (fun _ ih m => Bool.rec (Bool.rec false (ih (Nat.shiftRight m 20)) (Nat.ble (Nat.succ (Nat.land m 1048575)) n))
      true (Nat.beq m 0)) f
noncomputable def Mono.range (t : Trie Rng) (f : Nat) : Nat → Option Rng :=
  Nat.rec (motive := fun _ => Nat → Option Rng) (fun m => Bool.rec none (some (.pt 1)) (Nat.beq m 0))
    (fun _ ih m => Bool.rec
      (Option.rec none (fun r => Bool.rec
        (Bool.rec (Option.rec none (fun s => some (r.mul s)) (ih (Nat.shiftRight m 20)))
          (Option.rec none (fun s => some (r.sq.mul s)) (ih (Nat.shiftRight (Nat.shiftRight m 20) 20)))
          (Nat.beq (Nat.land (Nat.shiftRight m 20) 1048575) (Nat.land m 1048575)))
        (some r) (Nat.beq (Nat.shiftRight m 20) 0)) (t.get (Nat.land m 1048575)))
      (some (.pt 1)) (Nat.beq m 0)) f

theorem map_rec {α β : Type} (f : α → β) (o : Option α) :
    (Option.rec none (fun s => some (f s)) o : Option β) = o.map f := by cases o <;> rfl
@[csimp] theorem Mono.ins_eq : @Mono.ins = @Mono.insC := by
  funext v f
  induction f with
  | zero => rfl
  | succ f ih =>
    funext m; rw [Mono.insC, ← ih]
    simp only [Mono.ins, rec_cond, beq_true, ble_true, land_digit, shr_digit, Nat.add_eq, Nat.mul_eq]
@[csimp] theorem Mono.mulAux_eq : @Mono.mulAux = @Mono.mulAuxC := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih =>
    funext a b; rw [Mono.mulAuxC, ← ih, ← Mono.ins_eq]
    simp only [Mono.mulAux, rec_cond, beq_true, land_digit, shr_digit]
@[csimp] theorem Mono.mul_eq : @Mono.mul = @Mono.mulC := by
  funext a b; rw [Mono.mul, Mono.mulC, Mono.mulAux_eq]
@[csimp] theorem Mono.below_eq : @Mono.below = @Mono.belowC := by
  funext n f
  induction f with
  | zero => funext m; rw [Mono.belowC, Bool.eq_iff_iff, decide_eq_true_eq, ← beq_true]; rfl
  | succ f ih =>
    funext m; rw [Mono.belowC, ← ih, Bool.eq_iff_iff]
    simp only [Mono.below, and_rec, or_rec, land_digit, shr_digit, Bool.or_eq_true, Bool.and_eq_true, beq_true,
      ble_true, decide_eq_true_eq, Nat.succ_le_iff]
@[csimp] theorem Mono.range_eq : @Mono.range = @Mono.rangeC := by
  funext t f
  induction f with
  | zero => funext m; rw [Mono.rangeC]; simp only [Mono.range, rec_cond, beq_true]; rfl
  | succ f ih =>
    funext m; rw [Mono.rangeC, ← ih, ← Trie.get_eq, ← Rng.mul_eq]
    simp only [Mono.range, map_rec, rec_cond, beq_true, land_digit, shr_digit]
    cases t.get (m % 1048576) <;> rfl

namespace Poly

noncomputable def scaleAux (k : Int) (p : Poly) : Poly :=
  Poly.rec .nil (fun c m _ ih => .cons (imul k c) m ih) p
noncomputable def scale (k : Int) (p : Poly) : Poly :=
  Int.rec (fun n => Bool.rec (Bool.rec (scaleAux k p) p (Nat.beq n 1)) .nil (Nat.beq n 0)) (fun _ => scaleAux k p) k
noncomputable def consNz (s : Int) (m : Nat) (r : Poly) : Poly := Bool.rec (.cons s m r) r (izero s)
noncomputable def add (p : Poly) : Poly → Poly :=
  Poly.rec (motive := fun _ => Poly → Poly) (fun q => q) (fun c m p' ih q => Poly.rec (.cons c m p')
    (fun d n q' ihq => Bool.rec (Bool.rec (.cons c m (ih (.cons d n q'))) (.cons d n ihq) (Nat.ble m n))
      (consNz (iadd c d) m (ih q')) (Nat.beq m n)) q) p
noncomputable def addScaled (k : Int) (p : Poly) : Poly → Poly :=
  Poly.rec (motive := fun _ => Poly → Poly) (scaleAux k) (fun c m p' ih q => Poly.rec (.cons c m p')
    (fun d n q' ihq => Bool.rec (Bool.rec (.cons c m (ih (.cons d n q'))) (.cons (imul k d) n ihq) (Nat.ble m n))
      (consNz (iadd c (imul k d)) m (ih q')) (Nat.beq m n)) q) p
noncomputable def sub (p q : Poly) : Poly := addScaled (.negSucc 0) p q
noncomputable def addMul (p : Poly) (k : Int) (q : Poly) : Poly :=
  Int.rec (fun n => Bool.rec (Bool.rec (addScaled k p q) (add p q) (Nat.beq n 1)) p (Nat.beq n 0))
    (fun _ => addScaled k p q) k
noncomputable def mulTerm (k : Int) (n : Nat) (p : Poly) : Poly :=
  Poly.rec .nil (fun c m _ ih => .cons (imul k c) (Mono.mul m n) ih) p
noncomputable def mul (p q : Poly) : Poly :=
  Poly.rec .nil (fun d n _ ih => add (mulTerm d n p) ih) q
noncomputable def allDvdNat (d : Nat) (p : Poly) : Bool :=
  Poly.rec true (fun c _ _ ih => Bool.rec false ih (Nat.beq (Nat.mod (iabs c) d) 0)) p
noncomputable def allDvd (d : Int) (p : Poly) : Bool := allDvdNat (iabs d) p
noncomputable def reduce (d : Int) (p : Poly) : Poly :=
  Poly.rec .nil (fun c m _ ih => Bool.rec (Bool.rec (.cons (c % d) m ih) ih (izero (c % d))) (.cons c m ih)
    (Bool.rec false (Bool.rec true false (ile d c)) (Bool.rec true false (ile c (ineg d))))) p
noncomputable def varsLt (n : Nat) (p : Poly) : Bool :=
  Poly.rec true (fun _ m _ ih => Bool.rec false ih (Mono.below n m m)) p
noncomputable def range (t : Trie Rng) (p : Poly) : Option Rng :=
  Poly.rec (some (.pt 0)) (fun c m _ ih => Option.rec none
    (fun r => Option.rec none (fun s => some ((r.scale c).add s)) ih) (Mono.range t m m)) p

@[csimp] theorem scaleAux_eq : @scaleAux = @scaleAuxC := by
  funext k p
  induction p with
  | nil => rfl
  | cons c m p ih => rw [scaleAuxC, ← ih, ← imul_eq]; rfl
@[csimp] theorem scale_eq : @scale = @scaleC := by
  funext k p
  rw [scaleC, ← scaleAux_eq]
  cases k with
  | ofNat n => simp only [scale, rec_cond, beq_true, Int.ofNat_eq_natCast, Int.natCast_eq_zero]; congr 2; simp; omega
  | negSucc n => rfl
@[csimp] theorem add_eq : @add = @addC := by
  funext p
  induction p with
  | nil => rfl
  | cons c m p ih =>
    funext q
    rw [addC, ← ih]
    induction q with
    | nil => rfl
    | cons d n q ihq =>
      rw [addGo, ← ihq]
      simp only [add, consNz, rec_cond, beq_true, ble_true, izero_eq, iadd_eq, decide_eq_true_eq]
@[csimp] theorem addScaled_eq : @addScaled = @addScaledC := by
  funext k p
  induction p with
  | nil => rw [addScaledC, ← scaleAux_eq]; rfl
  | cons c m p ih =>
    funext q
    rw [addScaledC, ← ih]
    induction q with
    | nil => rfl
    | cons d n q ihq =>
      rw [addScaledGo, ← ihq]
      simp only [addScaled, consNz, rec_cond, beq_true, ble_true, izero_eq, iadd_eq, imul_eq, decide_eq_true_eq]
@[csimp] theorem sub_eq : @sub = @subC := by funext p q; rw [sub, subC, addScaled_eq]; rfl
@[csimp] theorem addMul_eq : @addMul = @addMulC := by
  funext p k q
  rw [addMulC, ← addScaled_eq, ← add_eq]
  cases k with
  | ofNat n => simp only [addMul, rec_cond, beq_true, Int.ofNat_eq_natCast, Int.natCast_eq_zero]; congr 2; simp; omega
  | negSucc n => rfl
@[csimp] theorem mulTerm_eq : @mulTerm = @mulTermC := by
  funext k n p
  induction p with
  | nil => rfl
  | cons c m p ih => rw [mulTermC, ← ih, ← imul_eq, ← Mono.mul_eq]; rfl
@[csimp] theorem mul_eq : @mul = @mulC := by
  funext p q
  induction q with
  | nil => rfl
  | cons c m q ih => rw [mulC, ← ih, ← mulTerm_eq, ← add_eq]; rfl
@[csimp] theorem allDvd_eq : @allDvd = @allDvdC := by
  funext d p
  induction p with
  | nil => rfl
  | cons c m p ih =>
    rw [allDvdC, ← ih, ← and_rec]
    have : (c % d == 0) = Nat.beq (Nat.mod (iabs c) (iabs d)) 0 := by
      rw [Bool.eq_iff_iff, beq_true, beq_iff_eq, iabs_eq, iabs_eq, ← Int.dvd_iff_emod_eq_zero, ← Int.natAbs_dvd_natAbs]
      exact Nat.dvd_iff_mod_eq_zero ..
    rw [this]; rfl
@[csimp] theorem reduce_eq : @reduce = @reduceC := by
  funext d p
  induction p with
  | nil => rfl
  | cons c m p ih =>
    rw [reduceC, ← ih]
    simp only [reduce, rec_cond, ile_eq, ineg_eq, izero_eq, decide_eq_true_eq, Bool.and_eq_true]
    by_cases h1 : c ≤ -d <;> by_cases h2 : d ≤ c <;> simp [h1, h2, Int.not_lt.2, Int.not_le.1]
@[csimp] theorem varsLt_eq : @varsLt = @varsLtC := by
  funext n p
  induction p with
  | nil => rfl
  | cons c m p ih => rw [varsLtC, ← ih, ← and_rec, ← Mono.below_eq]; rfl
@[csimp] theorem range_eq : @range = @rangeC := by
  funext t p
  induction p with
  | nil => rfl
  | cons c m p ih =>
    rw [rangeC, ← ih, ← Mono.range_eq, ← Rng.scale_eq, ← Rng.add_eq]
    simp only [range]
    cases Mono.range t m m <;> cases h : range t p <;> simp only [range] at h <;> simp only [h]

def isConst : Poly → Option Int
  | .nil => some 0
  | .cons c 0 .nil => some c
  | _ => none

/-- `p = p.1 + v * p.2`. -/
def splitVar (v : Nat) : Poly → Poly × Poly
  | .nil => (.nil, .nil)
  | .cons c m p =>
    let r := splitVar v p
    match Mono.remove v m m with
    | none => (.cons c m r.1, r.2)
    | some n => (r.1, .cons c n r.2)

def substAux (v : Nat) (x : Int) : Nat → Poly → Poly
  | 0, p => p
  | f + 1, p =>
    match splitVar v p with
    | (a, .nil) => a
    | (a, b) => addMul a x (substAux v x f b)

/-- Puts numbers for variables. -/
def subst : List (Nat × Int) → Poly → Poly
  | [], p => p
  | (v, x) :: r, p => subst r (substAux v x 8 p)

end Poly
end NistP.Arith
