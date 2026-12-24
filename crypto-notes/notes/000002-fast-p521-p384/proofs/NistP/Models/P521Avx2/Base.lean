import NistP.Models.Link.ReplaySound
import NistP.Models.P521Avx2.Rules
/-!
# P-521 in lanes of AVX2: `[k]G`

A comb of four lanes.  The bits of `x = k + (2 ^ L - 1 - n) / 2` are the signs of `2 k - n = ∑ ±2 ^ i`.  In each lane the
points of the columns are added in three levels over a common denominator and the columns are joined; the lanes are
joined by Horner's rule.
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

/-- The layout of a comb: the table lookups of a lane by columns, the highest first, and the doublings between lanes.  The
tables hold multiples of `H = G / D`. -/
structure Comb where
  digits : Nat
  D : Int
  lane : Nat → List (List Look)
  doublings : Nat
  tables : List Table
  ranges : List Range

def tableOf (teeth : List Int) : Table := ⟨teeth.getLastD 0, teeth.dropLast⟩

def lookOf (teeth : List Int) (signs : List Sel) : Look :=
  ⟨tableOf teeth, [(1, 0)], signs.getLastD .zero, signs.dropLast⟩

def teeth (s : Nat) : List Nat := (List.range 6).map fun v => 12 * (6 * s + v)

def extra : List (List Nat) :=
  [[513, 516, 519, 522], [504, 505, 506, 514, 515], [507, 508, 509, 517, 518], [510, 511, 512, 520, 521]]

def powers (l : List Nat) : List Int := l.map (2 ^ ·)

def extraTeeth (l : Nat) : List Int :=
  if l = 0 then powers [511, 514, 517, 520] else powers [499, 500, 501, 509, 510]

def offset (L : Nat) : Nat := (2 ^ L - 1 - params521.n) / 2

/-- Three columns, seven sets of six teeth and one extra set: 248 entries. -/
def small : Comb where
  digits := 523
  D := 2
  lane l := [2, 1, 0].map fun c =>
    (List.range 7).map (fun s => lookOf (powers (teeth s)) ((teeth s).map fun e => .bit (e + 3 * l + c))) ++
      if c = 2 then [lookOf (extraTeeth l) ((extra.getD l []).map .bit)] else []
  doublings := 3
  tables := (List.range 7).map (fun s => tableOf (powers (teeth s))) ++ [tableOf (extraTeeth 1), tableOf (extraTeeth 0)]
  ranges := [⟨offset 523 + 1, 2 ^ 522 - 1, 520⟩, ⟨2 ^ 522, offset 523 + params521.n - 1, 520⟩]

def largeSets : List (List Nat) :=
  (List.range 6).map (fun s => List.range' (8 * s) 8) ++ [List.range' 48 9, List.range' 57 9]

def largeTeeth (t : List Nat) : List Int := t.map fun v => if v < 65 then 43 * 2 ^ (8 * v) else 2 ^ 520

/-- Two columns, six sets of eight teeth and two of nine: 1,280 entries.  The last digit `±2 ^ 520` is spread over the eight bit positions
`2 l + c`, with the signs of the bits of `0x95`, whose sum `∑ ±2 ^ i` is 43; so the last tooth is `2 ^ 520 / 43` times `G / 2`, and all
teeth are integer multiples of `H = G / 86`. -/
def large : Comb where
  digits := 521
  D := 86
  lane l := [1, 0].map fun c => largeSets.map fun t => lookOf (largeTeeth t) (t.map fun v =>
    if v < 65 then .bit (8 * v + 2 * l + c) else if (0x95 : Nat).testBit (2 * l + c) then .bit 520 else .nbit 520)
  doublings := 2
  tables := largeSets.map fun t => tableOf (largeTeeth t)
  ranges := [⟨offset 521 + 1, 2 ^ 520 - 1, 520⟩, ⟨2 ^ 520, offset 521 + params521.n - 1, 520⟩]

/-! ## The script -/

def pairs {α : Type} : List α → List (α × α) × List α
  | a :: b :: l => ((a, b) :: (pairs l).1, (pairs l).2)
  | l => ([], l)

def chunks {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | k + 1, l => l.take n :: chunks n k (l.drop n)

/-- Deals the sums and the lifted points back to the columns. -/
def deal {α β : Type} : List (List (β × β) × List β) → List α → List α → List (List α)
  | [], _, _ => []
  | (p, w) :: l, s, t => (s.take p.length ++ t.take w.length) :: deal l (s.drop p.length) (t.drop w.length)

def levelRule : Nat → Nat
  | 10 => No.level10
  | 8 => No.level8
  | 6 => No.level6
  | 4 => No.level4
  | 3 => No.level3
  | _ => No.level2

def level (c : List (List (List Expr)) × Expr) : ActM (List (List (List Expr)) × Expr) := do
  let p := c.1.map pairs
  let n := (p.map (·.1.length)).sum
  let w := p.flatMap (·.2)
  let o ← use (levelRule n) ((p.flatMap fun q => q.1.flatMap fun e => e.1 ++ e.2) ++ w.flatten ++ [c.2, half])
    (2 * (n + w.length) + 1)
  let pts := chunks 2 (n + w.length) o
  pure (deal p (pts.take n) (pts.drop n), o.getLastD default)

/-- `X, Y, Z` of a lane. -/
def tree (columns : List (List Look)) : ActM (List Expr) := do
  let (c, z) ← level (← level (← level (← columns.mapM (·.mapM (get 0)), .const 1)))
  match c.map (·.flatten) with
  | [a, b, c] => do
    let o ← use No.twiceLift (a ++ b ++ c ++ [z]) 5
    use No.twice (o.take 4 ++ o.drop 4) 3
  | l => use No.twice (l.flatten ++ [z]) 3

def join (d : Nat) (F : Expr) (s : List Expr) : List (List Expr) → ActM Unit
  | [] => pure ()
  | a :: l => do
    let r ← double F d s
    let _ ← use No.nz a
    let r ← use No.reframe (r ++ [F, a.getD 2 default]) 3
    join d (a.getD 2 default) (← add (a.getD 2 default) r (a.take 2)).2 l

def Comb.acts (c : Comb) : List Act := ActM.build 0 do
  match ← [3, 2, 1, 0].mapM fun l => tree (c.lane l) with
  | a :: l => join c.doublings (a.getD 2 default) (← start (a.take 2) (a.getD 2 default)) l
  | [] => pure ()

def Comb.job (c : Comb) (code : Code) : Job where
  nIn := 1
  init := { rep := 7, pt := [(1, 0)] } :: code.init
  last := c.acts
  rep := Id.jac

def Comb.check (c : Comb) (code : Code) : Bool :=
  (c.job code).passes (code.cfg c.tables) (code.script [] fun _ => []) code.steps code.res
    (offset c.digits + 1) (offset c.digits + params521.n - 1) c.ranges c.D (c.D * -offset c.digits) []

/-- P-521, avx2, fixed base, for any list of steps: if the checker accepts the steps, `D H = G`, the stages run their
programs and the rules given for the other stages are right (`Code.Sound`), all steps hold of the elements `v` and so do
the method's facts about the scalar, then for `1 ≤ k < n` the results are Jacobian coordinates of `k G` with `Z ≠ 0`. -/
theorem Comb.sound (c : Comb) (code : Code) (h : c.check code = true) {H : P521.Point} (hH : c.D • H = P521.G)
    {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n) {more : List (Entry P521)} {R : Rel}
    (hc : code.Sound H more (k + offset c.digits) R) {v : Nat → P521.F} (hv : ∀ f ∈ code.steps, f.Holds R v)
    (init : ∀ f ∈ code.init, f.Holds (interp (entries H ++ more)) (k + offset c.digits) [H] [v 0]) :
    uncurry 3 (Rep.jac (k • P521.G)) (code.res.map (·.eval v)) := by
  have hH0 : H ≠ 0 := by rintro rfl; exact P521.G_ne_zero (by rw [← hH]; exact zsmul_zero _)
  have hn : P521.n = params521.n := rfl
  have := Job.passes_sound (sc := code.script [] fun _ => []) h (code.laws H more _) (hc.cfg _) hv (P521.addOrderOf_eq hH0) hH0
    (fun f hf => (List.mem_cons.1 hf).elim (fun e => by subst e; show Lin.eval [H] [(1, 0)] = H; simp [Lin.eval])
      (init f)) (by omega) (by omega) List.not_mem_nil
  rwa [show c.D * ((k + offset c.digits : ℕ) : ℤ) + c.D * -(offset c.digits : ℤ) = k * c.D by push_cast; ring,
    mul_smul, hH, natCast_zsmul] at this

end NistP.Models.P521Avx2
