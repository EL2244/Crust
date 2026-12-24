import NistP.Models.P521Avx2.VtStages
import NistP.Models.P521Avx2.MulModel
/-!
# P-521 on four AVX2 lanes, variable time: lists of steps that pass the checks

They only show that the checks can be met.  In them `-P` is always
added and selected by arithmetic, the slopes are made by flat programs, and `halfNet` starts from `l`, `h`, `τ`.  Stages 0 to 4 are
those of `mul2Code` and `halfCode`, 9 chooses, 10 multiplies, 11 makes the tables, 13 and 14 the slopes.
-/
namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Arith.Net Model

local infixr:75 " ⬝ " => fun (c : Int) (a : Lin) => c * a

def pk (m : Lin) (t : List Lin) (signed : Bool) : NetM Lin := do
  let alt := fun j => (if signed && j < 16 then -1 else 1 : Int) * t.getD (rawPlace 4 j) default
  if m.terms.isEmpty then pure (alt 0) else pure ((← app 109 (m :: (List.range 32).map alt) 1).getD 0 default)

def slopeStage (n : Nat) (h r : List Lin) : NetM (List Lin) := app (if n = 52 then 113 else 114) (h ++ r) (n + 3)

/-- Sums of pairs `(x, y)` as `(x, 2 y)`, and the new factor with its square and cube. -/
def rows (z : List ((Lin × Lin) × (Lin × Lin))) : NetM (List (Lin × Lin) × List Lin) := do
  let n := z.length
  let o ← slopeStage n (z.map fun e => e.2.1 - e.1.1) (z.map fun e => e.2.2 - e.1.2)
  let e ← z.zipIdx.mapM fun (e, w) => do
    let u := o.getD w default
    let x ← mul (e.2.1 + e.1.1) (o.getD (n + 1) default)
    let y ← mul (e.2.2 + e.1.2) (o.getD (n + 2) default)
    let x3 := (← sq u) - x
    pure (x3, (← mul (x - x3 - x3) u) - y)
  pure (e, o.drop n)

/-- The windows of `(x, y - 2 s y)` for the groups `g` of signs, plus the stored points for the numbers `e`. -/
def withFixed (x y s : Lin) (g e : List Lin) (stage : Nat) : NetM (List (Lin × Lin) × Lin × Lin × Lin) := do
  let n := e.length
  let t ← app 111 [x, y - 2 ⬝ (← mul s y)] 67
  let part := fun (i : Nat) => (t.drop (16 * i)).take 16
  let lo := fun (w : Nat) => g.getD (2 * w) default
  let hi := fun (w : Nat) => g.getD (2 * w + 1) default
  let d ← (List.range n).mapM fun w => do
    pure ((← pk (hi w) (part 2) false) - (← pk (lo w) (part 0) false),
      (← pk (hi w) ((part 3).map (- ·)) true) + (← pk (lo w) (part 1) true))
  let o ← slopeStage n (d.map (·.1)) (d.map (·.2))
  let xs ← (part 0 ++ part 2).mapM (mul · (o.getD (n + 1) default))
  let ys ← (part 1).mapM (mul · (o.getD (n + 2) default))
  let w ← (List.range n).mapM fun w => do
    let u := o.getD w default
    let xl ← pk (lo w) xs false
    let x := (← sq u) - (← pk (hi w) (xs.drop 16) false) - xl
    pure (x, (← mul (x - xl) u) + (← pk (lo w) (ys.map (- ·)) true))
  let f ← mul (← mul (t.getD 65 default) (2 ⬝ t.getD 64 default)) (← mul (t.getD 66 default) (o.getD n default))
  let f2 ← sq f
  let f3 ← mul f f2
  let q ← (chunks 4 (n / 4) e).mapM fun r => do
    let o ← app stage r 8
    (List.range 4).mapM fun l => do pure (← mul (o.getD l default) f2, ← mul (o.getD (4 + l) default) f3)
  let (r, m) ← rows (w.zip q.flatten)
  pure (r, ← mul f (m.getD 0 default), ← mul (xs.headD default) (m.getD 1 default),
    ← mul (ys.headD default) (m.getD 2 default))

def climb (F : Lin) (e : List (Lin × Lin)) : NetM Sum := do
  let p := e.headD default
  Model.ladder (← Model.start p.1 (Model.half p.2) F) ⟨F, F, F, F, F, F⟩ e.tail

def renumber (N : List FStep × List Lin) : List FStep × List Lin :=
  (N.1.map fun f => { f with id := if f.id = 0 then 10 else f.id - 100 }, N.2)

def mul2Net : List FStep × List Lin := renumber <| NetM.build 4 fun a => do
  let g ← app 100 [a.getD 1 default] 106
  let m ← app 101 [a.getD 0 default] 53
  let e := (← m.tail.zipIdx.mapM fun (u, j) => app (if j = 51 then 104 else 103) [u, m.headD default] 1).flatten
  let (w, F, x, y) ← withFixed (a.getD 2 default) (a.getD 3 default) (g.getD 0 default) (g.drop 2) e 102
  let r ← climb F w.reverse
  let r' ← Model.add (r.x, r.y, Model.half r.z) x ((-2) ⬝ y)
  let ch := fun (u v : Lin) => do pure (u + (← mul (g.getD 1 default) (v - u)))
  pure [← ch r'.x r.x, ← ch r'.y r.y, ← mul (← ch r'.z r.z) F]

def halfNet : List FStep × List Lin := renumber <| NetM.build 10 fun a => do
  let s ← app 104 [a.getD 5 default] 2
  let side := fun (r : Nat) => do
    let g ← app 100 [a.getD (3 + r) default] 55
    let e ← app 101 [a.getD r default, a.getD 2 default] 27
    withFixed (a.getD (6 + 2 * r) default) (a.getD (7 + 2 * r) default) (s.getD r default)
      (g.take 54 ++ [Lin.const 0, g.getD 54 default]) (e ++ e.take 1) (102 + r)
  let (e₀, f₀, _) ← side 0
  let (e₁, f₁, _) ← side 1
  let onto := fun (f : Lin) (e : List (Lin × Lin)) => do
    let s ← sq (2 ⬝ f)
    let c ← mul s f
    e.mapM fun p => do pure (← mul p.1 s, ← mul p.2 c)
  let (e, m) ← rows ((← onto f₁ e₀).zip (← onto f₀ e₁))
  let F ← mul (← mul (2 ⬝ f₀) f₁) (m.getD 0 default)
  let r ← climb F (e.take 27).reverse
  pure [r.x, r.y, ← mul r.z F]

def vtProgs : List (Nat × Slp) :=
  [(10, product), (11, Formulas.odd_multiples_two_tables_four_lanes.prog), (13, slopes 52), (14, slopes 28)]

/-- The hypothesis of `mul2_rel` on the steps can be met (by `native_decide`). -/
theorem mul2Net_ok : ∀ τ f e, mul2Check 99 (mul2Code 99 9 mul2Net.1 mul2Net.2 vtProgs τ f e) τ f e = true := by
  native_decide

/-- The same for `half_rel`. -/
theorem halfNet_ok : ∀ τ σ₀ σ₁,
    halfCheck 99 10 (halfPoints σ₀ σ₁) (halfCode 99 9 halfNet.1 halfNet.2 vtProgs τ σ₀ σ₁) τ = true := by
  native_decide

end NistP.Models.P521Avx2.Vt
