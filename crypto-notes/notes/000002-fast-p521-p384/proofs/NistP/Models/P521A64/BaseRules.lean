import NistP.Models.Link.ReplaySound
import NistP.Models.P521Adx.BaseRules
import NistP.Models.P521A64.BaseDefs
/-! # P-521 on the words of AArch64, `[k]G`: what each stage does to points

The comb and its formulas are those of `Models.P521Adx`.  Here `N` comes in two parts, and the table lookups turn the signs. -/
namespace NistP.Models.P521A64
open NistP.Link NistP.Arith.Net NistP.Models.P521Adx

def pickSigned (looks : List Look) (τ : Bool) : Link.Spec where
  nArg := 1
  nOut := 2 * looks.length
  nPt := 1
  abs := true
  looks := looks
  pre := [{ rep := 20, args := [.var 0] }, { rep := 21, pt := [(1, 0)] }]
  post := (List.range looks.length).map fun i =>
    { rep := Id.aff, pt := [(if τ then -1 else 1, 1 + i)], args := [.var (1 + 2 * i), .var (2 + 2 * i)] }

theorem pickSigned_sound {I : Interp P521.Point P521.F} {k : Nat} (digits : Nat) (looks : List Look) (hk : k < P521.n)
    (h3 : Has I (scalar k) := by rfl) (h4 : Has I isG := by rfl) (hj : Has I (E.aff P521) := by rfl) :
    (pickSigned looks (makeOdd P521.n k).2).Sound I (signBits digits (makeOdd P521.n k).1) (PickSigned digits looks) := by
  intro a g b P y ha hg hb hP hy hR pre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  have ek : s = k := by
    simpa [scalar, Expr.eval] using h3.elim (pre _ (List.mem_cons_self ..)) rfl rfl
  obtain rfl : B = P521.G := by
    simpa [isG, Sched.Lin.eval] using h4.elim (pre _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl rfl
  simp only [PickSigned, ek, List.getD_cons_zero, val_cast hk] at hR
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  have hi := List.mem_range.1 hi
  refine hj.intro (l' := [_, _]) ?_ ?_ (hR i _ (List.getElem?_eq_getElem hi))
  · have := eval_look P521.G (Look.val (signBits digits (makeOdd P521.n k).1) [P521.G]) (List.getElem?_eq_getElem hi)
    simp only [Sched.Lin.eval, one_smul, add_zero] at this
    simp only [pickSigned, Sched.Lin.eval, add_zero, this]
    split <;> simp
  · simp [Expr.eval, show 1 + 2 * i = 2 * i + 1 by omega, show 2 + 2 * i = 2 * i + 1 + 1 by omega]

/-- Minus the sum of variables `s + 1` and `s + 2`. -/
def minusN (s : Nat) : Expr := .neg (.add (.var (s + 2)) (.var (s + 1)))

/-- The state `X t N F L0 L1` from variable `s` on: the point is `(X / F^2, -(N + t) / (2 F^3))`, and `L0`, `L1` are `F` over
the differences of the x-coordinates `a, b` and `c, d`. -/
def combState (s a b c d : Nat) (pt : PLin) : List Pat :=
  [{ rep := Id.jacN, pt := pt, args := [.var s, minusN s, .var (s + 3)] },
    { rep := 0, args := [.var (s + 3), .mul (.sub (.var a) (.var b)) (.var (s + 4))] },
    { rep := 0, args := [.var (s + 3), .mul (.sub (.var c) (.var d)) (.var (s + 5))] }]

def firstSpec : Link.Spec := { startSpec with nOut := 6, post := combState 8 4 5 6 7 [(1, 0), (1, 1)] }

def columnSpec : Link.Spec where
  nArg := 18
  nOut := 6
  nPt := 5
  pre := [aff 0 6, aff 1 8, aff 2 10, aff 3 12, differ 14 15, differ 16 17] ++ combState 0 6 8 10 12 [(1, 4)]
  forbid := fiveSums
  post := combState 18 14 15 16 17 (total 1)

def lastSpec : Link.Spec where
  nArg := 14
  nOut := 3
  nPt := 5
  pre := [aff 0 6, aff 1 8, aff 2 10, aff 3 12] ++ combState 0 6 8 10 12 [(1, 4)]
  forbid := fiveSums
  post := [jac (total 1) 14 15 16]

/-- The point in the coordinates of the state from local value `s` on. -/
def toState (s : Nat) (pt : PLin) : List Act :=
  [turnTo pt, .use { rule := 22, pts := [some pt], vars := [none, none, none, none, at' s, some (minusN s), at' (s + 3)] }]

def products : List Act :=
  [.use { rule := 24, vars := [at' 4, some (.sub (.var 6) (.var 8))] },
    .use { rule := 24, vars := [at' 5, some (.sub (.var 10) (.var 12))] }]

/-- The sums of the two pairs of entries; the rest is found. -/
def twoPairs : List Act :=
  [.use { rule := 20 }, .use { rule := 23, vars := [at' 4, some (.sub (.var 6) (.var 8))] },
    .use { rule := 23, vars := [at' 5, some (.sub (.var 10) (.var 12))] }] ++ entries [6, 8, 10, 12] ++ [0, 1].map (fun i =>
    .use { rule := 15, pts := [some [(1, 2 * i)], some [(1, 2 * i + 1)]], vars := List.replicate 5 none ++ [at' (4 + i)] }) ++ [sums]

def firstActs : List Act := entries [0, 2] ++ sums :: toState 8 [(1, 0), (1, 1)]

def columnActs : List Act := twoPairs ++ toState 18 (total 1)

def lastActs : List Act :=
  let U : PLin := [(1, 0), (1, 1), (1, 4)]
  let V : PLin := [(1, 2), (1, 3), (1, 4)]
  twoPairs ++ [turnTo U, turnTo V, .use { rule := 21, pts := [some U, some V] },
    .use { rule := 19, vars := [none, none, none, none, at' 14, at' 15, at' 16] }]

/-- The shape of the comb, the numbers of the four stages and the programs of three of them. -/
structure Comb where
  digits : Nat
  sets : List (Nat × Nat × Nat)
  cols : Nat
  (pick first column last : Nat)
  (pFirst pColumn pLast : Slp)

def Comb.cfg (g : Comb) (τ : Bool) : Cfg :=
  { inner with
    rules := [.real g.pick (pickSigned (combLooks g.sets g.cols) τ), .real g.first firstSpec, .real g.column columnSpec,
      .real g.last lastSpec, Specs.aff_jac.rule, Specs.jac_diff.rule]
    tables := ⟨1, []⟩ :: g.sets.map fun e => Sched.combTable e.2.2 e.2.1 e.1 }

def Comb.progsOk (g : Comb) : Bool :=
  firstSpec.checkProg combInner g.pFirst firstActs && columnSpec.checkProg combInner g.pColumn columnActs products &&
    lastSpec.checkProg combInner g.pLast lastActs

def combScript : Script := fun _ f =>
  if f.args.length = 8 then [nextPairs 4 ++ [.use { rule := 1 }]]
  else if f.args.length = 18 then [nextPairs 14 ++ [.use { rule := 2 }]]
  else [[.use { rule := 0 }], [.use { rule := 3 }]]

def Comb.stepsOk (g : Comb) (fs : List FStep) (res : List Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd g.digits).lo params521.n 1
  let hi := (Sched.Recoding.odd g.digits).hi params521.n 1
  Nat.ble 1 g.digits && baseJob.passes (g.cfg τ) combScript fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ g.digits)) []

structure Comb.Runs (g : Comb) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  pick : ∀ a b, R g.pick a b → PickSigned g.digits (combLooks g.sets g.cols) a b
  first : ∀ a b, a.length = 8 → R g.first a b → g.pFirst.eval a = b
  column : ∀ a b, a.length = 18 → R g.column a b → g.pColumn.eval a = b
  last : ∀ a b, a.length = 14 → R g.last a b → g.pLast.eval a = b

/-- STATUS: P-521 on the words of AArch64: if the checks accept the programs and the list of steps and the stages run their programs
and table lookups (`Runs`), then steps that hold lead from a scalar `1 ≤ k < n` to Jacobian coordinates of `k G` with `Z ≠ 0`. -/
theorem Comb.sound {g : Comb} {fs : List FStep} {res : List Lin} (h1 : g.progsOk = true)
    (h2 : ∀ τ, g.stepsOk fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 1)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) :
    Rep.jac ((a.getD 0 0).val • P521.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.getD_cons_zero] at h0 hk ⊢
  generalize hkk : (v 0).val = k at *
  simp only [Comb.progsOk, Bool.and_eq_true] at h1
  obtain ⟨⟨c1, c2⟩, c3⟩ := h1
  have L₀ : Laws inner (meaning k) := laws _ rfl rfl rfl
  have L : Laws combInner (meaning k) := ⟨L₀.hm, L₀.eq, L₀.nz, L₀.pnz, L₀.fin, L₀.ord⟩
  have h2 := h2 (makeOdd P521.n k).2
  simp only [Comb.stepsOk, Bool.and_eq_true, Nat.ble_eq] at h2
  have range := Sched.Recoding.range (r := .odd g.digits) (n := params521.n) (k₀ := 1) (odd_ok h2.1) le_rfl h0 hk
  have := Job.passes_sound h2.2 (I := meaning k) (x := signBits g.digits (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq P521.G_ne_zero)
    P521.G_ne_zero ?_ range.1 range.2 (by simp)
  · rw [signed_value P521.G_ne_zero hk h2.1] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [Comb.cfg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(pickSigned_sound _ _ hk).imp fun a b _ _ => hR.pick a b,
      (Spec.checkProg_sound c1 L (combInner_sound k)).imp fun a b h _ => hR.first a b h,
      (Spec.checkProg_sound c2 L (combInner_sound k)).imp fun a b h _ => hR.column a b h,
      (Spec.checkProg_sound c3 L (combInner_sound k)).imp fun a b h _ => hR.last a b h,
      Specs.aff_jac.sound _ _ _, Specs.jac_diff.sound _ _ _⟩
  · simp only [baseJob, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, by change _ = P521.G; simp [Sched.Lin.eval]⟩
    change [v 0] = [((k : ℕ) : P521.F)]
    rw [← hkk, ZMod.natCast_zmod_val]

end NistP.Models.P521A64
