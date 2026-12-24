import NistP.Models.Link.ReplaySound
import NistP.Models.P521Avx2.Rules
import NistP.Scalar.RecodeThm
import NistP.Spec.Module
/-!
# P-521 in lanes of AVX2: `[k]P`

`K` is the one of `k` and `n - k` that is below `2 ^ 520`.  The bits of `x = K / 2 + 2 ^ 519` are the signs of the 520 digits
`±1` of `K ||| 1`.  Ten of them make a window `32 a + b`; the 52 points of the windows are sums of entries of two tables,
all over one denominator.  The ladder adds them ten doublings apart, and `P` is taken off again if `K` is even.
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

def lowTable : Table := ⟨16, [1, 2, 4, 8]⟩
def highTable : Table := ⟨512, [32, 64, 128, 256]⟩

/-- The five signs from place `p` on, in table `t` of a stage. -/
def pick (t p : Nat) : Pick := ⟨t, .bit (p + 4), (List.range' p 4).map .bit⟩

/-- Window 0 is the highest. -/
def low (w : Nat) : Pick := pick 0 (10 * (51 - w))
def high (w : Nat) : Pick := pick 1 (10 * (51 - w) + 5)

def getPick (mark : Int) (k : Pick) : ActM (List Expr) := use (No.fetch 5) [.const mark] 2 (k.top :: k.low)

def at' (l : List Expr) (i : Nat) : Expr := l.getD i default

/-- The denominator of the tables, from the results of the program that makes them. -/
def frame (t : List Expr) : Expr := .smul 2 (.mul (.mul (at' t 64) (at' t 65)) (at' t 66))

def mulFirst : List Act := ActM.build 3 do
  let t ← use No.tables [.var 1, .var 2] 67
  let _ ← use No.store67 (.const 100 :: t)

/-- Between the first table lookups (mark 1) and the second (mark 2): the slopes, and the tables over the new denominator. -/
def mulPrepare (k : Nat) : List Act := ActM.build k do
  let t ← use No.load67 [.const 100] 67
  let f := frame t
  let d ← (List.range 52).mapM fun w => do
    let a ← getPick 1 (high w)
    let b ← getPick 1 (low w)
    let _ ← use No.diff (a ++ [f] ++ b)
    pure (Expr.sub (at' a 0) (at' b 0), Expr.sub (at' a 1) (at' b 1))
  let o ← use No.slopes (d.map (·.1) ++ d.map (·.2) ++ [at' t 0, at' t 16]) 57
  let _ ← use No.store55 (.const 101 :: o.take 55)
  let m := at' o 52
  let _ ← use No.keepNz [m, .const 1]
  for i in List.range 16 do
    let _ ← use No.lift [at' t i, at' t (16 + i), f, m, .mul (at' t i) (at' o 53), .mul (at' t (16 + i)) (at' o 54), .mul f m]
    let _ ← use No.liftX [at' t (32 + i), at' t (48 + i), f, m, .mul (at' t (32 + i)) (at' o 53), .mul f m]

def mulPrepared : List Act := ActM.build 0 do let _ ← use No.load55 [.const 101] 55

def ladder (F : Expr) (s : List Expr) (r : List Expr) : List (List Expr) → ActM (List Expr)
  | [] => pure r
  | e :: l => do
    let o ← add F (← double F 10 s) e
    ladder F o.2 o.1 l

/-- The ladder over the points `e` of the windows, the subtraction of `P = (x, y)` and the sign. -/
def finish (F x y : Expr) (e : List (List Expr)) (flip even : Bool) : ActM Unit := do
  let mut r ← ladder F (← start (e.headD []) F) [] e.tail
  if even then
    let _ ← use No.neg [x, .neg y, F]
    r := (← add F r [x, .neg y]).1
  if flip then
    let _ ← use No.neg [at' r 0, .neg (at' r 1), .mul (at' r 2) F]

def mulLast (flip even : Bool) : List Act := ActM.build 0 do
  let t ← use No.load67 [.const 100] 67
  let o ← use No.load55 [.const 101] 55
  let f := frame t
  let m := at' o 52
  let F := Expr.mul f m
  let e ← (List.range 52).mapM fun w => do
    let a ← getPick 1 (high w)
    let b ← getPick 1 (low w)
    let a' ← getPick 2 (high w)
    let b' ← getPick 2 (low w)
    let _ ← use No.ratioX (a ++ [f, m, at' a' 0])
    let _ ← use No.ratio (b ++ [f, m] ++ b')
    use No.sum ([at' o w, at' b' 0, at' a' 0, at' b' 1] ++ b ++ [f] ++ a ++ [m]) 2
  finish F (.mul (at' t 0) (at' o 53)) (.mul (at' t 16) (at' o 54)) e flip even

def mulJob (code : Code) (last : List Act) : Job where
  nIn := 3
  init := { rep := Id.aff, pt := [(1, 0)], args := [.var 1, .var 2] } :: code.init
  first := mulFirst
  last := last
  rep := Id.jac

/-- The check for one of the four cases, `K = n - k` or not, `K` even or not, with the given acts after the steps. -/
def mulAccepts (code : Code) (last : List Act) (flip even : Bool) : Bool :=
  let lo := 2 ^ 519 + even.toNat
  (mulJob code last).passes (code.cfg [lowTable, highTable]) (code.script mulPrepared mulPrepare) code.steps code.res
    lo (2 ^ 520 - 1) [⟨lo, 2 ^ 520 - 1, 519⟩] (sgn flip * 2) (sgn flip * ((!even).toNat - 2 ^ 520)) []

def mulCheck (code : Code) (flip even : Bool) : Bool := mulAccepts code (mulLast flip even) flip even

/-- The number whose bits are the signs. -/
def signs (k : Nat) : Nat := (makeShort 520 P521.n k).1 / 2 + 2 ^ 519

/-- P-521, avx2, variable base, for any list of steps: if the checker accepts the steps in the case that `k` falls
into, the stages run their programs and the rules given for the other stages are right (`Code.Sound`), all steps hold
of the elements `v` and so do the method's facts about the inputs, and inputs 1, 2 are the point `P`, then for `1 ≤ k < n`
the results are Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem mulAccepts_sound (code : Code) {last : List Act} {k : Nat} (h0 : 1 ≤ k) (hk : k < P521.n)
    (h : mulAccepts code last (makeShort 520 P521.n k).2 ((makeShort 520 P521.n k).1 % 2 == 0) = true)
    {P : P521.Point} {more : List (Entry P521)} {R : Rel} (hc : code.Sound P more (signs k) R)
    {v : Nat → P521.F} (hv : ∀ f ∈ code.steps, f.Holds R v) (hP : IsAff P (v 1) (v 2))
    (init : ∀ f ∈ code.init, f.Holds (interp (entries P ++ more)) (signs k) [P] [v 0, v 1, v 2]) :
    uncurry 3 (Rep.jac (k • P)) (code.res.map (·.eval v)) := by
  obtain ⟨a, b, c⟩ := makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hk
  have hs : signs k = (makeShort 520 P521.n k).1 / 2 + 2 ^ 519 := rfl
  generalize makeShort 520 P521.n k = K at *
  have e : (2 : ℕ) ^ 520 = 2 * 2 ^ 519 := pow_succ' 2 519
  have := Job.passes_sound (sc := code.script mulPrepared mulPrepare) h (code.laws P more _) (hc.cfg _) hv (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero
    (fun f hf => (List.mem_cons.1 hf).elim (fun e => by
      subst e
      show Rep.aff (Lin.eval [P] [(1, 0)]) (v 1) (v 2)
      exact ⟨_, _, by simpa [Lin.eval] using hP, rfl, rfl⟩) (init f))
    (by rw [hs]; cases hb : K.1 % 2 == 0 <;> simp at hb ⊢; omega) (by omega) List.not_mem_nil
  have e2 : sgn K.2 * 2 * (signs k : ℤ) + sgn K.2 * (((!(K.1 % 2 == 0)).toNat : ℤ) - 2 ^ 520) = sgn K.2 * K.1 := by
    have : 2 * (signs k : ℤ) + (((!(K.1 % 2 == 0)).toNat : ℤ) - 2 ^ 520) = K.1 := by
      rw [hs, show (2 : ℤ) ^ 520 = 2 * ((2 ^ 519 : ℕ) : ℤ) by exact_mod_cast e]
      generalize (2 : ℕ) ^ 519 = t
      cases hb : K.1 % 2 == 0 <;> simp at hb ⊢ <;> omega
    rw [← this]; ring
  rwa [e2, (Curve.zsmul_eq_zsmul_iff hP.ne_zero _ k).2 (Int.modEq_iff_dvd.2 c).symm, natCast_zsmul] at this

end NistP.Models.P521Avx2
