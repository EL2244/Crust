import NistP.Models.Link.ReplaySound
import NistP.Models.P521Adx.MulRules
import NistP.Models.Specs.AddCozLast5m2s
import NistP.Models.Specs.AffJac
import NistP.Models.Specs.AffJacN
import NistP.Models.Specs.JacDiff
import NistP.Models.Specs.JacNLift
import NistP.Models.Specs.NzLeft
/-! # P-521 on 64-bit words of x86-64, `[k]G`: what each stage does to points -/
namespace NistP.Models.P521Adx
open NistP.Link NistP.Arith.Net

def aff (i x : Nat) : Pat := { rep := Id.aff, pt := [(1, i)], args := [.var x, .var (x + 1)] }

def differ (x y : Nat) : Pat := { rep := 1, args := [.sub (.var x) (.var y)] }

/-- The state `X N F L0 L1` from variable `s` on: the point is `(X / F^2, -N / (2 F^3))`, and `L0`, `L1` are `F` over
the differences of the x-coordinates `a, b` and `c, d`. -/
def column (s a b c d : Nat) (pt : PLin) : List Pat :=
  [{ rep := Id.jacN, pt := pt, args := [.var s, .neg (.var (s + 1)), .var (s + 2)] },
    { rep := 0, args := [.var (s + 2), .mul (.sub (.var a) (.var b)) (.var (s + 3))] },
    { rep := 0, args := [.var (s + 2), .mul (.sub (.var c) (.var d)) (.var (s + 4))] }]

def startSpec : Link.Spec where
  nArg := 8
  nOut := 5
  nPt := 2
  pre := [aff 0 0, aff 1 2, differ 4 5, differ 6 7]
  forbid := [[(1, 0), (-1, 1)], [(1, 0), (1, 1)]]
  post := column 8 4 5 6 7 [(1, 0), (1, 1)]

/-- The five additions of `(R + (P0 + P1)) + (R + (P2 + P3))`; `R` is point 4. -/
def fiveSums : List PLin :=
  [[(1, 0), (-1, 1)], [(1, 0), (1, 1)], [(1, 2), (-1, 3)], [(1, 2), (1, 3)], [(1, 4), (-1, 0), (-1, 1)],
    [(1, 4), (1, 0), (1, 1)], [(1, 4), (-1, 2), (-1, 3)], [(1, 4), (1, 2), (1, 3)], [(1, 0), (1, 1), (-1, 2), (-1, 3)],
    [(2, 4), (1, 0), (1, 1), (1, 2), (1, 3)]]

def total (c : Int) : PLin := [(c, 0), (c, 1), (c, 2), (c, 3), (2 * c, 4)]

def colSpec : Link.Spec where
  nArg := 17
  nOut := 5
  nPt := 5
  pre := [aff 0 5, aff 1 7, aff 2 9, aff 3 11, differ 13 14, differ 15 16] ++ column 0 5 7 9 11 [(1, 4)]
  forbid := fiveSums
  post := column 17 13 14 15 16 (total 1)

def endSpec (τ : Bool) : Link.Spec where
  nArg := 14
  nOut := 3
  nPt := 5
  pre := [flag τ 13, aff 0 5, aff 1 7, aff 2 9, aff 3 11] ++ column 0 5 7 9 11 [(1, 4)]
  forbid := fiveSums
  post := [jac (total (if τ then -1 else 1)) 14 15 16]

def combInner : Cfg :=
  { inner with
    rules := inner.rules ++ [Specs.add_coz_last_5m2s.rule, Specs.jacN_lift.rule, Specs.nz_left.rule, product,
      Specs.aff_jacN.rule] }

def entries (l : List Nat) : List Act := l.map fun i => .use { rule := 25, vars := [at' i, at' (i + 1)] }

/-- The point in the coordinates of the state from local value `s` on. -/
def asState (s : Nat) (pt : PLin) : List Act :=
  [turnTo pt, .use { rule := 22, pts := [some pt], vars := [none, none, none, none, at' s, some (.neg (.var (s + 1))), at' (s + 2)] }]

def cofactors : List Act :=
  [.use { rule := 20 }, .use { rule := 23, vars := [at' 3, some (.sub (.var 5) (.var 7))] },
    .use { rule := 23, vars := [at' 4, some (.sub (.var 9) (.var 11))] }]

def factors : List Act :=
  [.use { rule := 24, vars := [at' 3, some (.sub (.var 5) (.var 7))] },
    .use { rule := 24, vars := [at' 4, some (.sub (.var 9) (.var 11))] }]

/-- The sums of the two pairs of entries; the rest is found. -/
def pairs : List Act :=
  cofactors ++ entries [5, 7, 9, 11] ++ [0, 1].map (fun i =>
    .use { rule := 15, pts := [some [(1, 2 * i)], some [(1, 2 * i + 1)]], vars := List.replicate 5 none ++ [at' (3 + i)] }) ++ [sums]

def startActs : List Act := entries [0, 2] ++ sums :: asState 8 [(1, 0), (1, 1)]

def colActs : List Act := pairs ++ asState 17 (total 1)

def endActs (τ : Bool) : List Act :=
  let U : PLin := [(1, 0), (1, 1), (1, 4)]
  let V : PLin := [(1, 2), (1, 3), (1, 4)]
  pairs ++ [turnTo U, turnTo V, .use { rule := 21, pts := [some U, some V] }] ++
    (if τ then [.use { rule := 7 }] else []) ++
    [.use { rule := 19, vars := [none, none, none, none, at' 14, at' 15, at' 16] }]

theorem combInner_sound (k y : Nat) (R) : ∀ r ∈ combInner.rules, r.Sound (meaning k) y R := by
  simp only [combInner, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨inner_sound k y R, Specs.add_coz_last_5m2s.sound _ _ y, Specs.jacN_lift.sound _ _ y,
    Specs.nz_left.sound _ _ y, product_sound, Specs.aff_jacN.sound _ _ y⟩

/-- The shape of the comb, the numbers of the four stages and the programs of three of them. -/
structure BaseStages where
  digits : Nat
  sets : List (Nat × Nat × Nat)
  cols : Nat
  (pick start col last : Nat)
  (pStart pCol pLast : Slp)

def BaseStages.cfg (g : BaseStages) (τ : Bool) : Cfg :=
  { inner with
    rules := [.real g.pick (pickComb (combLooks g.sets g.cols) τ), .real g.start startSpec, .real g.col colSpec,
      .real g.last (endSpec τ), Specs.aff_jac.rule, Specs.jac_diff.rule]
    tables := ⟨1, []⟩ :: g.sets.map fun e => Sched.combTable e.2.2 e.2.1 e.1 }

/-- Input: the scalar. -/
def baseJob : Job where
  nIn := 1
  init := [{ rep := 20, args := [.var 0] }, { rep := 21, pt := [(1, 0)] }]
  rep := Id.jac

def BaseStages.progsOk (g : BaseStages) : Bool :=
  startSpec.checkProg combInner g.pStart startActs && colSpec.checkProg combInner g.pCol colActs factors &&
    (endSpec false).checkProg combInner g.pLast (endActs false) && (endSpec true).checkProg combInner g.pLast (endActs true)

/-- The x-coordinates from local value `s` on belong to two pairs of points and differ. -/
def nextPairs (s : Nat) : List Act :=
  (List.range 4).map (fun i => .use { rule := 4, vars := [at' (s + i)] }) ++
    [s, s + 2].map fun i => .use { rule := 5, vars := [at' i, none, none, at' (i + 1)] }

def baseScript : Script := fun _ f =>
  if f.args.length = 8 then [nextPairs 4 ++ [.use { rule := 1 }]]
  else if f.args.length = 17 then [nextPairs 13 ++ [.use { rule := 2 }]]
  else [[.use { rule := 0 }], [.use { rule := 3 }]]

def BaseStages.stepsOk (g : BaseStages) (fs : List FStep) (res : List Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd g.digits).lo params521.n 1
  let hi := (Sched.Recoding.odd g.digits).hi params521.n 1
  Nat.ble 1 g.digits && baseJob.passes (g.cfg τ) baseScript fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ g.digits)) []

structure BaseStages.Runs (g : BaseStages) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  pick : ∀ a b, R g.pick a b → PickComb g.digits (combLooks g.sets g.cols) a b
  start : ∀ a b, a.length = 8 → R g.start a b → g.pStart.eval a = b
  col : ∀ a b, a.length = 17 → R g.col a b → g.pCol.eval a = b
  last : ∀ a b, a.length = 14 → R g.last a b → g.pLast.eval a = b

/-- STATUS: P-521 on 64-bit words of x86-64: if the checks accept the programs and the list of steps and the stages
run their programs and table lookups (`Runs`), then steps that hold
lead from a scalar `1 ≤ k < n` to Jacobian coordinates of `k G` with `Z ≠ 0`. -/
theorem BaseStages.sound {g : BaseStages} {fs : List FStep} {res : List Lin} (h1 : g.progsOk = true)
    (h2 : ∀ τ, g.stepsOk fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 1)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) :
    Rep.jac ((a.getD 0 0).val • P521.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.getD_cons_zero] at h0 hk ⊢
  generalize hkk : (v 0).val = k at *
  simp only [BaseStages.progsOk, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨c1, c2⟩, c4⟩, c5⟩ := h1
  have L₀ : Laws inner (meaning k) := laws _ rfl rfl rfl
  have L : Laws combInner (meaning k) := ⟨L₀.hm, L₀.eq, L₀.nz, L₀.pnz, L₀.fin, L₀.ord⟩
  have h2 := h2 (makeOdd P521.n k).2
  simp only [BaseStages.stepsOk, Bool.and_eq_true, Nat.ble_eq] at h2
  have range := Sched.Recoding.range (r := .odd g.digits) (n := params521.n) (k₀ := 1) (odd_ok h2.1) le_rfl h0 hk
  have := Job.passes_sound h2.2 (I := meaning k) (x := signBits g.digits (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq P521.G_ne_zero)
    P521.G_ne_zero ?_ range.1 range.2 (by simp)
  · rw [signed_value P521.G_ne_zero hk h2.1] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [BaseStages.cfg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(pickComb_sound _ _ hk).imp fun a b _ _ => hR.pick a b,
      (Spec.checkProg_sound c1 L (combInner_sound k)).imp fun a b h _ => hR.start a b h,
      (Spec.checkProg_sound c2 L (combInner_sound k)).imp fun a b h _ => hR.col a b h, ?_,
      Specs.aff_jac.sound _ _ _, Specs.jac_diff.sound _ _ _⟩
    cases (makeOdd P521.n k).2
    · exact (Spec.checkProg_sound c4 L (combInner_sound k)).imp fun a b h _ => hR.last a b h
    · exact (Spec.checkProg_sound c5 L (combInner_sound k)).imp fun a b h _ => hR.last a b h
  · simp only [baseJob, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, by change _ = P521.G; simp [Sched.Lin.eval]⟩
    change [v 0] = [((k : ℕ) : P521.F)]
    rw [← hkk, ZMod.natCast_zmod_val]

end NistP.Models.P521Adx
