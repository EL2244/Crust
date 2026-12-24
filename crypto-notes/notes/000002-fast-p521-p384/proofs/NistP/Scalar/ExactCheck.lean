import NistP.Scalar.Coins
import NistP.Scalar.ScheduleCheck

/-!
# An exact test for schedules, without search

As in `ScheduleCheck`, every excluded relation is an affine form `f` in the bits of `x`.  In a comb each
bit occurs in one group, with a coefficient `± u 2 ^ t` for one number `u`, but for a few special bits.  With the special bits
fixed, whether `f(x)` is a given multiple of `n` for some `x` with given high bits is the closed form
`payable`.  With that test the solutions in an interval are listed from the least one up, and no choice
is ever undone.  For each relation the loops are bounded beforehand: at most `64` values of the special
bits, `4096` multiples of `n` in all, of which at most `64` remain, and `2 fix + 1` tests for each of
`cap + 1` solutions.  A test goes once through the groups of the form, and a step costs the
square of their number.  That number is not limited: it is at most four in the schedules of the designs, and
schedules with hundreds of unrelated weights are slow.

The definitions are written for evaluation in the kernel.  The theorems are in `ExactSound`.
-/
namespace NistP.Sched

/-! ## Listing the solutions, given an exact test for the numbers `x` with `x >>> j = q` -/

/-- The least solution with `x >>> j = q`, if there is one. -/
def least (t : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, q => q
  | j + 1, q => forceNat (Nat.mul 2 q) fun q =>
    test (t q j) (fun _ => least t j q) fun _ => forceNat (Nat.add q 1) fun q => least t j q

/-- The least solution with `q < x >>> j` and the bits of `q` from `r` on. -/
def climb (t : Nat → Nat → Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | r + 1, j, q =>
    test (Nat.beq (Nat.mod q 2) 0 && t (Nat.add q 1) j) (fun _ => some (least t j (Nat.add q 1))) fun _ =>
      forceNat (Nat.add j 1) fun j => forceNat (Nat.div q 2) fun q => climb t r j q

/-- The least `c` solutions from `a` to `hi`, all of which have the same bits from `fix` on. -/
def listFrom (t : Nat → Nat → Bool) (hi fix : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | c + 1, a =>
    test (Nat.ble a hi) (fun _ =>
      match (test (t a 0) (fun _ => some a) fun _ => climb t fix 0 a : Option Nat) with
      | none => []
      | some x => forceNat x fun x =>
        test (Nat.ble x hi) (fun _ => x :: forceNat (Nat.add x 1) fun a => listFrom t hi fix c a)
          fun _ => [])
    fun _ => []

/-! ## Layers -/

/-- `a`, a power of two, times the bits that `m` selects of `x >>> s`, or of its complement. -/
structure Layer where
  neg : Bool
  a : Nat
  s : Nat
  m : Nat

def Layer.part (l : Layer) (x : Nat) : Nat :=
  Nat.mul l.a (bif l.neg then Nat.xor l.m (Nat.land (Nat.shiftRight x l.s) l.m)
    else Nat.land (Nat.shiftRight x l.s) l.m)

/-- The mask for the bits of `x` below `j`. -/
def Layer.low (l : Layer) (j : Nat) : Nat := Nat.mod l.m (Nat.shiftLeft 1 (Nat.sub j l.s))

/-- The value of the bits from `j` on, which are those of `y`; the sum of the masks for the bits below
`j`, and the carries of that sum. -/
def cut {α : Type} (y j : Nat) : List Layer → (Nat → Nat → Nat → α) → α
  | [], k => k 0 0 0
  | l :: ls, k => cut y j ls fun v T C =>
    forceNat (Nat.sub j l.s) fun e => forceNat (Nat.shiftLeft 1 e) fun e =>
    forceNat (Nat.mod l.m e) fun m => forceNat (Nat.sub l.m m) fun h =>
    forceNat (Nat.shiftRight y l.s) fun z => forceNat (Nat.land z h) fun z =>
    forceNat (bif l.neg then Nat.xor h z else z) fun z => forceNat (Nat.mul l.a z) fun z =>
    forceNat (Nat.add z v) fun v => forceNat (Nat.mul l.a m) fun m => forceNat (Nat.add m T) fun T' =>
    forceNat (Nat.xor T' m) fun c => forceNat (Nat.xor c T) fun c => forceNat (Nat.lor c C) fun C =>
    k v T' C

/-- `if fitsPurse T C N then yes else no`, one operation at a time. -/
def fits {α : Type} (T C N : Nat) (yes no : Unit → α) : α :=
  test (Nat.ble N T) (fun _ =>
    forceNat (Nat.sub T N) fun W => forceNat (Nat.add N W) fun c => forceNat (Nat.xor c N) fun c =>
    forceNat (Nat.xor c W) fun c => forceNat (Nat.land c C) fun d => test (Nat.beq d c) yes no) no

/-- Some pair `(σ, N)` has special bits `σ` that agree with `q` from `j` on, and `N - v` can be paid. -/
def anyFits (sp q j v T C : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (σ, N) :: l =>
    forceNat (Nat.shiftRight sp j) fun a => forceNat (Nat.land q a) fun a =>
    forceNat (Nat.shiftRight σ j) fun b =>
    test (Nat.beq a b) (fun _ => test (Nat.ble v N)
      (fun _ => forceNat (Nat.sub N v) fun N =>
        fits T C N (fun _ => true) fun _ => anyFits sp q j v T C l)
      fun _ => anyFits sp q j v T C l) fun _ => anyFits sp q j v T C l

/-- Some `x` with `x >>> j = q` has, for a listed pair, the special bits `σ` and the sum of parts `N`. -/
def meets (sp : Nat) (ls : List Layer) (live : List (Nat × Nat)) (q j : Nat) : Bool :=
  forceNat q fun q => forceNat (Nat.shiftLeft q j) fun y =>
    cut y j ls fun v T C => anyFits sp q j v T C live

/-! ## From a form to layers -/

def isPow2 (a : Nat) : Bool := !Nat.beq a 0 && Nat.beq (Nat.land a (Nat.sub a 1)) 0

/-- The coefficient is `± u 2 ^ t`. -/
def Group.dyadic (u : Nat) (g : Group) : Bool :=
  Nat.beq (Nat.mod g.c.natAbs u) 0 && isPow2 (Nat.div g.c.natAbs u)

/-- The bits of `x` that occur. -/
def Groups.bits : Groups → Nat
  | [] => 0
  | g :: l => g.m <<< g.s ||| Groups.bits l

/-- The bits of `x` that occur twice, or with another coefficient. -/
def Groups.special (u : Nat) : Groups → Nat
  | [] => 0
  | g :: l => (bif g.dyadic u then g.m <<< g.s &&& Groups.bits l else g.m <<< g.s) ||| Groups.special u l

/-- The groups without the bits `sp`, the sum of their masks with its carries, and the sum over the
negative ones. -/
def Groups.layers {α : Type} (u sp : Nat) : Groups → (List Layer → Nat → Nat → Nat → α) → α
  | [], k => k [] 0 0 0
  | g :: l, k => Groups.layers u sp l fun ls T C neg =>
    forceNat (g.m ^^^ (g.m &&& sp >>> g.s)) fun m =>
    test (Nat.beq m 0) (fun _ => k ls T C neg) fun _ =>
    forceNat (g.c.natAbs / u) fun a => forceNat (a * m) fun w => forceNat (w + T) fun T' =>
    forceNat (Nat.lor (Nat.xor (Nat.xor T' w) T) C) fun C =>
    match g.c with
    | .ofNat _ => k (⟨false, a, g.s, m⟩ :: ls) T' C neg
    | .negSucc _ => forceNat (neg + w) fun neg => k (⟨true, a, g.s, m⟩ :: ls) T' C neg

/-- All parts of a mask of at most `fuel` ones. -/
def subsets : Nat → Nat → Option (List Nat)
  | 0, m => bif Nat.beq m 0 then some [0] else none
  | fuel + 1, m =>
    bif Nat.beq m 0 then some [0] else
    forceNat (m &&& (m - 1)) fun r => forceNat (m ^^^ r) fun b =>
    bif isPow2 b then (subsets fuel r).map fun l => l ++ l.map (· ||| b) else none

/-- The sums `v / u` that can be paid, for `v`, `v + n`, .. (`cnt` of them). -/
def liveFrom {α : Type} (n u T C σ : Nat) (k : List (Nat × Nat) → α) :
    Nat → Nat → List (Nat × Nat) → α
  | 0, _, acc => k acc
  | cnt + 1, v, acc =>
    forceNat (Nat.add v n) fun v' =>
    test (Nat.beq (Nat.mod v u) 0) (fun _ => forceNat (Nat.div v u) fun N =>
      fits T C N (fun _ => liveFrom n u T C σ k cnt v' ((σ, N) :: acc))
        fun _ => liveFrom n u T C σ k cnt v' acc)
    fun _ => liveFrom n u T C σ k cnt v' acc

/-- For each value `σ` of the special bits, the sums of parts that make the form a multiple of `n`. -/
def liveAll {α : Type} (n u T C neg : Nat) (f : Form) (k : List (Nat × Nat) → α) :
    List Nat → List (Nat × Nat) → α
  | [], acc => k acc
  | σ :: l, acc => forceNat σ fun σ =>
    forceNat (((u * neg : Nat) - f.eval σ) % (n : Int)).toNat fun d =>
    forceNat ((u * T + n - d) / n) fun cnt =>
    liveFrom n u T C σ (liveAll n u T C neg f k l) cnt d acc

/-- `cap + 1` numbers `x` of the range with `n ∣ f(x)`, or all of them if there are fewer;
`none` if the form is outside the limits. -/
def Form.solve (R : Range) (n u cap : Nat) (f : Form) : Option (List Nat) :=
  f.force fun f => forceNat (f.groups.special u) fun sp =>
  match subsets 6 sp with
  | none => none
  | some σs => f.groups.layers u sp fun ls T C neg =>
    test (Nat.ble (σs.length * (u * T / n + 1)) 4096) (fun _ =>
      liveAll n u T C neg f (fun live =>
        match live with
        | [] => some []
        | live => test (Nat.ble live.length 64)
          (fun _ => forceNat R.lo fun lo => forceNat R.hi fun hi =>
            some (listFrom (meets sp ls live) hi R.fix (cap + 1) lo)) fun _ => none) σs [])
    fun _ => none

/-! ## Schedules -/

/-- The forms that must not vanish at a step whose result is `f`. -/
def Step.relations (env : List (Form × Bool)) (len : Nat) (s : Step) (f : Form) : List Form :=
  ((s.forbid.filter fun l => !l.known env len).map (Lin.form env len)) ++
    bif s.mayVanish then [] else [f]

/-- The forms of all registers, and all forms that must not vanish. -/
def allForms {α : Type} (R : Range) (tables : List Table) (fail : α)
    (k : List (Form × Bool) → Nat → List (List Form) → α) :
    List Step → List (Form × Bool) → Nat → List (List Form) → α
  | [], env, len, acc => k env len acc
  | s :: ss, env, len, acc =>
    match s.form R tables env len with
    | none => fail
    | some f => f.force fun f => forceNat (len + 1) fun len' =>
      allForms R tables fail k ss ((f, !s.mayVanish) :: env) len' (s.relations env len f :: acc)

inductive Verdict where
  /-- the result is right, and these are exactly the exceptional `x` of the range -/
  | exact (E : List Nat)
  /-- the result is right, and these are more than `cap` exceptional `x` of the range -/
  | many (E : List Nat)
  /-- the result is right, and a relation is outside the limits of the test -/
  | outside
  /-- the result is not shown to be right, or the schedule or the range is malformed -/
  | value
  deriving Repr, DecidableEq

def solveAll (R : Range) (n u cap : Nat) : List Form → List Nat → Verdict
  | [], acc => .exact acc
  | f :: fs, acc =>
    match f.solve R n u cap with
    | none => .outside
    | some [] => solveAll R n u cap fs acc
    | some l => test (Nat.blt cap l.length) (fun _ => .many l) fun _ => solveAll R n u cap fs (l ++ acc)

/-- The exact test.  The result is tested first. -/
def Schedule.decide (S : Schedule) (n u : Nat) (R : Range) (goal : Goal) (cap : Nat) : Verdict :=
  forceNat n fun n =>
  bif R.ok && Nat.blt 0 n && Nat.blt 0 u then
    allForms R S.tables .value (fun env len acc =>
      bif ((goal.form R).addMul (-1) (reg env len S.out).1).allDvd n R.fix then
        solveAll R n u cap acc.flatten []
      else .value) S.steps [] 0 []
  else .value

end NistP.Sched
