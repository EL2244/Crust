import NistP.Scalar.Schedule

/-!
# The schedule checker

Every register of a schedule holds `f(x) • H` with `f` an affine form in the bits of `x`.  A step is
exceptional exactly if some such form is a multiple of the order `n` of `H`.  For each form and each
multiple `m n` between its least and greatest value, the equation `f(x) = m n` is solved bit by bit,
in the order of the 2-adic valuations of the coefficients: what is left after some bits have been
chosen has to be divisible by the gcd of the remaining coefficients and within their reach.
Nearly all equations fail at the first test, which is the usual argument by valuation and size.
A form is kept as a few groups `c * ((x >>> s) &&& m)`, so that it costs a few operations on long
numbers, whatever the number of bits.  Wuille's program for the comb of libsecp256k1 (issue 1051, 2022)
solves forms with disjoint bit positions in the same way.

The definitions are written for evaluation in the kernel (structural recursion, values forced
before they are stored).  This file imports only `NistP.Scalar.Schedule`.
-/
namespace NistP.Sched

/-- `salt k a` is `a`.  The kernel remembers what it has evaluated in a table whose hash sees only the
low 64 bits of a numeral; sums of high powers of two would all collide there.  With the
continuation `k` as a part of the term they do not. -/
def salt {α β : Type} (_ : α) (b : β) : β := b

/-- Evaluate `n` to a numeral before going on. -/
@[inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.add (salt k n) 1 with
  | 0 => k n
  | m + 1 => k m

/-- `if b then t else e`. -/
@[inline] def test {α : Type} (b : Bool) (t e : Unit → α) : α :=
  match salt t b with
  | true => t ()
  | false => e ()

/-- Evaluate `i` to a numeral before going on. -/
@[inline] def forceInt {α : Type} (i : Int) (k : Int → α) : α :=
  match i with
  | .ofNat n => forceNat n fun n => k (.ofNat n)
  | .negSucc n => forceNat n fun n => k (.negSucc n)

/-- `c` times the bits of `x >>> s` that the mask `m` selects. -/
structure Group where
  c : Int
  s : Nat
  m : Nat
  deriving Repr, Inhabited

def Group.eval (g : Group) (x : Nat) : Int := g.c * ((x >>> g.s &&& g.m : Nat) : Int)

abbrev Groups := List Group

def Groups.eval (x : Nat) : Groups → Int
  | [] => 0
  | g :: l => g.eval x + Groups.eval x l

def val2Aux {α : Type} (k : Nat → α) : List Nat → Nat → Nat → α
  | [], _, t => k t
  | j :: l, m, t =>
    test (Nat.beq (m % (1 <<< j)) 0)
      (fun _ => forceNat (m >>> j) fun m => forceNat (t + j) fun t => val2Aux k l m t)
      (fun _ => val2Aux k l m t)

/-- The 2-adic valuation (all that is proved is that `2 ^ t` divides `m`). -/
def val2 {α : Type} (m : Nat) (k : Nat → α) : α :=
  test (Nat.beq (m % 2) 1) (fun _ => k 0) fun _ =>
  test (Nat.beq (m % 4) 2) (fun _ => k 1) fun _ =>
  val2Aux k [1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] m 0

/-- Move factors two of the coefficient into the mask, as far as the shift allows. -/
def Group.norm {α : Type} (g : Group) (k : Group → α) : α :=
  val2 g.c.natAbs fun t => forceNat (min g.s t) fun t =>
  forceInt (g.c / ((1 <<< t : Nat) : Int)) fun c => forceNat (g.s - t) fun s =>
  forceNat (g.m <<< t) fun m => k ⟨c, s, m⟩

/-- The first group with the same shift and a bit in common, and the others. -/
def Groups.overlap (s m : Nat) : Groups → Option (Group × Groups)
  | [] => none
  | h :: l =>
    bif Nat.beq h.s s && !Nat.beq (h.m &&& m) 0 then some (h, l)
    else (Groups.overlap s m l).map fun r => (r.1, h :: r.2)

/-- Unite with a group of the same shift and coefficient and without common bits, if there is one. -/
def Groups.unite (g : Group) : Groups → Groups
  | [] => [g]
  | h :: l =>
    bif Nat.beq h.s g.s && (h.c == g.c && Nat.beq (h.m &&& g.m) 0) then
      forceNat (h.m + g.m) fun m => ⟨g.c, g.s, m⟩ :: l
    else h :: Groups.unite g l

/-- Add a group. -/
def Groups.ins : Nat → Group → Groups → Groups
  | 0, g, l => g :: l
  | f + 1, g, l =>
    forceInt g.c fun c => forceNat g.m fun m =>
    bif c == 0 || Nat.beq m 0 then l else
    Group.norm ⟨c, g.s, m⟩ fun g =>
    match l.overlap g.s g.m with
    | none => l.unite g
    | some (h, l) =>
      forceNat (h.m &&& g.m) fun i =>
      Groups.ins f ⟨g.c + h.c, g.s, i⟩
        (Groups.ins f ⟨g.c, g.s, g.m - i⟩ (Groups.ins f ⟨h.c, g.s, h.m - i⟩ l))

/-- `a l + acc`. -/
def Groups.addMul (a : Int) : Groups → Groups → Groups
  | [], acc => acc
  | g :: l, acc => Groups.addMul a l (Groups.ins 16 ⟨a * g.c, g.s, g.m⟩ acc)

def Groups.force {α : Type} : Groups → (Groups → α) → α
  | [], k => k []
  | g :: l, k => Groups.force l fun l => k (g :: l)

/-- An affine form in the bits of `x`. -/
structure Form where
  const : Int
  groups : Groups
  deriving Repr, Inhabited

def Form.eval (f : Form) (x : Nat) : Int := f.const + f.groups.eval x

def Form.force {α : Type} (f : Form) (k : Form → α) : α :=
  match f with
  | ⟨c, l⟩ => forceInt c fun c => l.force fun l => k ⟨c, l⟩

def Form.zero : Form := ⟨0, []⟩

/-- `a f + g`. -/
def Form.addMul (a : Int) (f g : Form) : Form := ⟨a * f.const + g.const, f.groups.addMul a g.groups⟩

/-- The interval `lo ≤ x ≤ hi`; the bits from `fix` on are the same for all its `x`. -/
structure Range where
  lo : Nat
  hi : Nat
  fix : Nat
  deriving Repr, DecidableEq

def Range.ok (R : Range) : Bool := R.lo >>> R.fix == R.hi >>> R.fix

/-- `± c` by the sign that `s` selects. -/
def Sel.form (R : Range) (c : Int) : Sel → Form
  | .bit p => if p < R.fix then ⟨-c, [⟨2 * c, p, 1⟩]⟩ else ⟨if R.lo.testBit p then c else -c, []⟩
  | .nbit p => if p < R.fix then ⟨c, [⟨-2 * c, p, 1⟩]⟩ else ⟨if R.lo.testBit p then -c else c, []⟩
  | .one => ⟨c, []⟩
  | .zero => ⟨-c, []⟩

def teethForm (R : Range) : List Int → List Sel → Form
  | c :: cs, s :: ss => (s.form R c).addMul 1 (teethForm R cs ss)
  | _, _ => .zero

/-- Register `i`; `env` lists the `len` registers from the newest to the oldest, each with a flag
that says that it is known not to vanish. -/
def reg (env : List (Form × Bool)) (len i : Nat) : Form × Bool :=
  if i < len then env.getD (len - 1 - i) (.zero, false) else (.zero, false)

def Lin.form (env : List (Form × Bool)) (len : Nat) : Lin → Form
  | [] => .zero
  | (c, i) :: l => (reg env len i).1.addMul c (Lin.form env len l)

def Step.form (R : Range) (tables : List Table) (env : List (Form × Bool)) (len : Nat) :
    Step → Option Form
  | .look tab top low =>
    let T := tables.getD tab default
    if tab < tables.length ∧ low.length = T.low.length then
      some ((top.form R T.top).addMul 1 (teethForm R T.low low))
    else none
  | s => some (Lin.form env len s.out)

/-- A group in the search: `a` times the bits selected by `m` of `x >>> s`, or of its complement if
`flip` is set, so that nothing is negative.  `b` is the lowest bit of `m`, `w` its weight, `key` the
lowest bit of that (or `0` for a part that is a single bit from the start, such as an offset tooth:
once it is chosen the others may have an odd common factor); `tag` serves the hash. -/
structure Part where
  a : Nat
  flip : Bool
  s : Nat
  m : Nat
  b : Nat
  w : Nat
  key : Nat
  tag : Nat

def Part.make {α : Type} (a : Nat) (flip : Bool) (s m tag : Nat) (k : Part → α) : α :=
  forceNat (Nat.gcd m (Nat.pow 2 2048)) fun b => forceNat (Nat.mul a b) fun w =>
  forceNat (bif Nat.beq tag 0 && Nat.beq m b then 0 else Nat.gcd w (Nat.pow 2 2048)) fun key =>
    k ⟨a, flip, s, m, b, w, key, tag⟩

/-- The parts of a list of groups, the sum `tot` of their ranges, and the offset `neg`. -/
def Groups.parts {α : Type} : Groups → (List Part → Nat → Nat → α) → α
  | [], k => k [] 0 0
  | g :: l, k => Groups.parts l fun ps tot neg =>
    match g.c with
    | .ofNat a => Part.make a false g.s g.m 0 fun p =>
      forceNat (tot + a * g.m) fun tot => k (p :: ps) tot neg
    | .negSucc a => forceNat (a + 1) fun a => Part.make a true g.s g.m 0 fun p =>
      forceNat (tot + a * g.m) fun tot => forceNat (neg + a * g.m) fun neg => k (p :: ps) tot neg

/-- The gcd of the lowest weights. -/
def Part.gcd {α : Type} (k : Nat → α) : List Part → Nat → α
  | [], g => k g
  | p :: l, g => forceNat (Nat.gcd p.w g) fun g => Part.gcd k l g

/-- The part with the least key among `g` and `l`, and the others (with those of `acc`). -/
def Part.least {α : Type} (k : Part → List Part → α) : List Part → Part → List Part → α
  | [], g, acc => k g acc
  | h :: l, g, acc =>
    test (Nat.ble g.key h.key) (fun _ => Part.least k l g (h :: acc))
      (fun _ => Part.least k l h (g :: acc))

/-- A partial solution: the remaining parts have to sum to `rem`; the bits set in `must` are set
in `x`, and the bits set in `x` are set in `may`. -/
structure State where
  rem : Nat
  must : Nat
  may : Nat
  tag : Nat

/-- Join the state with one of the same remainder, if there is one. -/
def State.join {α : Type} (s : State) : List State → (List State → α) → α
  | [], k => k [s]
  | t :: l, k =>
    test (Nat.beq t.rem s.rem)
      (fun _ => forceNat (Nat.land s.must t.must) fun must => forceNat (Nat.lor s.may t.may) fun may =>
        k (⟨s.rem, must, may, s.tag⟩ :: l))
      (fun _ => State.join s l fun l => k (t :: l))

/-- Keep a state if it can still be completed within the range, the remaining parts summing to a
multiple of `g` of at most `tot`. -/
def State.push {α : Type} (lo hi g tot : Nat) (join : Bool) (rem must may tag : Nat)
    (l : List State) (k : List State → α) : α :=
  test (Nat.beq (Nat.mod rem g) 0) (fun _ =>
    test (Nat.ble rem tot) (fun _ =>
      forceNat must fun must => forceNat may fun may =>
      test (Nat.ble must hi) (fun _ =>
        test (Nat.ble lo may) (fun _ =>
          test (Nat.beq (Nat.land must may) must) (fun _ =>
            bif join then State.join ⟨rem, must, may, tag⟩ l k else k (⟨rem, must, may, tag⟩ :: l))
          fun _ => k l)
        fun _ => k l)
      fun _ => k l)
    fun _ => k l)
  fun _ => k l

/-- Both values of the bit `B` of `x`, which has the weight `w₀` if it is clear and `w₁` if it is set. -/
def State.branch {α : Type} (lo hi g tot : Nat) (join : Bool) (B w₀ w₁ tag : Nat)
    (k : List State → α) : List State → List State → α
  | [], acc => k acc
  | s :: l, acc =>
    let next := fun acc =>
      test (Nat.ble w₁ s.rem)
        (fun _ => forceNat (Nat.sub s.rem w₁) fun rem =>
          State.push lo hi g tot join rem (Nat.lor s.must B) s.may tag acc
            (State.branch lo hi g tot join B w₀ w₁ tag k l))
        (fun _ => State.branch lo hi g tot join B w₀ w₁ tag k l acc)
    test (Nat.ble w₀ s.rem)
      (fun _ => forceNat (Nat.sub s.rem w₀) fun rem =>
        State.push lo hi g tot join rem s.must (Nat.land s.may (Nat.xor s.may B)) tag acc next)
      (fun _ => next acc)

/-- Choose one bit after the other, that of the lowest weight first.  States are joined when there
are more than `cap` of them, and the search stops when there are too many all the same. -/
def search (lo hi cap : Nat) : Nat → List Part → Nat → List State → List State
  | 0, _, _, l => l
  | _ + 1, _, _, [] => []
  | _ + 1, [], _, l => l
  | f + 1, g :: gs, tot, s :: l =>
    Part.least (fun g gs =>
      test (Nat.beq (Nat.land g.m g.b) g.b && Nat.ble l.length 4200) (fun _ =>
        forceNat (Nat.sub g.m g.b) fun m => forceNat (Nat.sub tot g.w) fun tot =>
        forceNat (Nat.shiftLeft g.b g.s) fun B =>
        let go := fun gs => Part.gcd (fun d =>
          State.branch lo hi d tot (Nat.ble cap l.length) B (bif g.flip then g.w else 0)
            (bif g.flip then 0 else g.w) f (search lo hi cap f gs tot) (s :: l) []) gs 0
        test (Nat.beq m 0) (fun _ => go gs)
          fun _ => Part.make g.a g.flip g.s m f fun p => go (p :: gs))
      fun _ => s :: l) gs g []

/-- The states for the remainders `v`, `v + n`, .. (`cnt` of them). -/
def starts {α : Type} (lo hi n g tot must may : Nat) (k : List State → α) :
    Nat → Nat → List State → α
  | 0, _, acc => k acc
  | cnt + 1, v, acc =>
    State.push lo hi g tot false v must may cnt acc fun acc =>
    forceNat (Nat.add v n) fun v => starts lo hi n g tot must may k cnt v acc

/-- The `x` among `a, a + 1, ..` (`cnt` of them) for which `f(x)` is a multiple of `n`. -/
def zerosFrom (n : Nat) (f : Form) : Nat → Nat → List Nat
  | 0, _ => []
  | cnt + 1, a =>
    if f.eval a % n = 0 then a :: zerosFrom n f cnt (a + 1) else zerosFrom n f cnt (a + 1)

def finish (R : Range) (n : Nat) (f : Form) : List State → Option (List Nat)
  | [] => some []
  | s :: l =>
    let a := max s.must R.lo
    let cnt := min s.may R.hi + 1 - a
    if cnt ≤ 64 then (finish R n f l).map (zerosFrom n f cnt a ++ ·) else none

/-- A list that contains every `x` of the range with `n ∣ f(x)`, or `none` if the search gives up. -/
def Form.zeros (R : Range) (n : Nat) (f : Form) : Option (List Nat) :=
  f.force fun f =>
  f.groups.parts fun ps tot neg =>
  -- the least `d` with `n ∣ const - neg + d`, and the number of `d + j n ≤ tot`
  forceNat ((neg - f.const) % (n : Int)).toNat fun d =>
  forceNat ((tot + n - d) / n) fun cnt =>
  if cnt ≤ 4096 then
    forceNat R.lo fun lo => forceNat R.hi fun hi => forceNat (lo >>> R.fix <<< R.fix) fun must =>
    forceNat (must ||| (1 <<< R.fix - 1)) fun may =>
    Part.gcd (fun g => starts lo hi n g tot must may
      (fun l =>
        match finish R n f (search lo hi 0 100000 ps tot l) with
        | some e => some e
        | none => finish R n f (search lo hi 64 100000 ps tot l)) cnt d []) ps 0
  else none

/-- The combination is a single register that is known not to vanish. -/
def Lin.known (env : List (Form × Bool)) (len : Nat) : Lin → Bool
  | [(1, i)] => (reg env len i).2
  | _ => false

/-- The exceptional `x` for a list of combinations. -/
def forbidden (R : Range) (n : Nat) (env : List (Form × Bool)) (len : Nat) :
    List Lin → Option (List Nat)
  | [] => some []
  | l :: ls =>
    bif l.known env len then forbidden R n env len ls else
    match (Lin.form env len l).zeros R n with
    | none => none
    | some e => (forbidden R n env len ls).map (e ++ ·)

/-- Run the steps on forms, collecting the exceptional `x`. -/
def checkSteps {α : Type} (R : Range) (n : Nat) (tables : List Table)
    (k : List (Form × Bool) → Nat → List Nat → Option α) :
    List Step → List (Form × Bool) → Nat → List Nat → Option α
  | [], env, len, exc => k env len exc
  | s :: ss, env, len, exc =>
    match forbidden R n env len s.forbid, s.form R tables env len with
    | some e, some f =>
      f.force fun f => forceNat (len + 1) fun len' =>
      bif s.mayVanish then checkSteps R n tables k ss ((f, false) :: env) len' (e ++ exc) else
      match f.zeros R n with
      | some e' => checkSteps R n tables k ss ((f, true) :: env) len' (e' ++ (e ++ exc))
      | none => none
    | _, _ => none

/-- `x` itself as a form. -/
def Range.self (R : Range) : Form := ⟨(R.lo >>> R.fix <<< R.fix : Nat), [⟨1, 0, 1 <<< R.fix - 1⟩]⟩

/-- The multiple that is to be computed: `α x + β ± γ`, the sign being bit `p` of `x`. -/
structure Goal where
  α : Int
  β : Int
  γ : Int := 0
  p : Nat := 0
  deriving Repr, DecidableEq

def Goal.eval (g : Goal) (x : Nat) : Int := g.α * x + g.β + if x.testBit g.p then g.γ else -g.γ

def Goal.form (g : Goal) (R : Range) : Form :=
  R.self.addMul g.α (((Sel.bit g.p).form R g.γ).addMul 1 ⟨g.β, []⟩)

/-- The coefficient of bit `p`. -/
def Groups.coeff (p : Nat) : Groups → Int
  | [] => 0
  | g :: l =>
    bif Nat.ble g.s p && g.m.testBit (p - g.s) then
      g.c * ((1 <<< (p - g.s) : Nat) : Int) + Groups.coeff p l
    else Groups.coeff p l

/-- The coefficients of the bits below `p` are multiples of `n`. -/
def Groups.allDvd (n : Nat) (l : Groups) : Nat → Bool
  | 0 => true
  | p + 1 => l.coeff p % n == 0 && Groups.allDvd n l p

/-- The constant and all coefficients are multiples of `n`; no bit from `w` on occurs. -/
def Form.allDvd (n w : Nat) (f : Form) : Bool :=
  f.force fun f =>
  f.const % n == 0 && (f.groups.isEmpty ||
    ((f.groups.all fun g => Nat.blt (g.m <<< g.s) (1 <<< w)) && f.groups.allDvd n w))

/-- `some E`: for every `x` of the range the result is `goal x` times the base point, and no step is
exceptional unless `x` is in `E`. -/
def Schedule.check (S : Schedule) (n : Nat) (R : Range) (goal : Goal) : Option (List Nat) :=
  forceNat n fun n =>
  bif R.ok && Nat.blt 0 n then
    checkSteps R n S.tables (fun env len exc =>
      bif ((goal.form R).addMul (-1) (reg env len S.out).1).allDvd n R.fix then
        some exc.eraseDups
      else none) S.steps [] 0 []
  else none

/-- The checker succeeds and finds no exceptional `x` but those of `E`. -/
def Schedule.accepts (S : Schedule) (n : Nat) (R : Range) (goal : Goal) (E : List Nat) : Bool :=
  match S.check n R goal with
  | some e => e.all fun x => E.contains x
  | none => false

end NistP.Sched
