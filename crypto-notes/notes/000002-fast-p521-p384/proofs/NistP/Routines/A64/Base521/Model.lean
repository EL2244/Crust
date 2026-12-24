import NistP.Models.P521A64.BaseRules
/-! # P-521, AArch64, `[k]G`: what each stage does to points

The state `H XV NU NV FH` holds two points over one denominator `D`, which is not kept: `(XV + H, NU)`, `(XV, NV)`, and `FH = H D`. -/
namespace NistP.Routines.A64.Base521
open NistP.Link NistP.Arith.Net NistP.Models.P521Adx
open NistP.Models.P521A64 (pickSigned pickSigned_sound PickSigned)

def pair (s d : Nat) (U V : PLin) : List Pat :=
  [{ rep := Id.jacN, pt := V, args := [.var (s + 1), .var (s + 3), .var d] }, { rep := Id.jacN, pt := U, args := [.add (.var s) (.var (s + 1)), .var (s + 2), .var d] }]
def times (z x y : Nat) : Pat := { rep := 0, args := [.var z, .mul (.var x) (.var y)] }

def firstSpec : Link.Spec := { nArg := 4, nOut := 5, nPt := 2, pre := [aff 0 0, aff 1 2], post := pair 4 8 [(1, 0)] [(1, 1)] }
def openedSpec : Link.Spec := { nArg := 2, nOut := 1, post := [times 2 0 1] }

/-- U and V are points 4 and 5. -/
def columnSpec : Link.Spec where
  nArg := 13
  nG := 1
  nOut := 5
  nH := 1
  nPt := 6
  pre := [aff 0 5, aff 1 7, aff 2 9, aff 3 11] ++ pair 0 13 [(1, 4)] [(1, 5)] ++ [times 4 0 13]
  forbid := [[(1, 4), (-1, 5)], [(1, 4), (1, 5)], [(1, 0), (-1, 1)], [(1, 0), (1, 1)], [(1, 2), (-1, 3)], [(1, 2), (1, 3)], [(1, 4), (1, 5), (-1, 0), (-1, 1)],
    [(1, 4), (1, 5), (1, 0), (1, 1)], [(1, 4), (1, 5), (-1, 2), (-1, 3)], [(1, 4), (1, 5), (1, 2), (1, 3)]]
  post := pair 14 19 [(1, 0), (1, 1), (1, 4), (1, 5)] [(1, 2), (1, 3), (1, 4), (1, 5)] ++ [times 18 14 19]

def lastSpec : Link.Spec where
  nArg := 5
  nG := 1
  nOut := 3
  nPt := 2
  pre := pair 0 5 [(1, 0)] [(1, 1)] ++ [times 4 0 5]
  forbid := [[(1, 0), (-1, 1)], [(1, 0), (1, 1)]]
  post := [jac [(1, 0), (1, 1)] 6 7 8]

def firstActs : List Act := entries [0, 2]
def columnActs : List Act := entries [5, 7, 9, 11] ++ [sums, .use { rule := 20 }, .spread] ++ [(0, 9), (2, 5)].map (fun e =>
    .use { rule := 15, pts := [some [(1, e.1)], some [(1, e.1 + 1)]], vars := List.replicate 5 none ++ [some (.mul (.smul 2 (.var 4)) (.sub (.var e.2) (.var (e.2 + 2))))] }) ++ [sums, turnTo [(1, 0), (1, 1), (1, 4), (1, 5)], turnTo [(1, 2), (1, 3), (1, 4), (1, 5)]]
def lastActs : List Act := [.use { rule := 21, pts := [some [(1, 0)], some [(1, 1)]] }, .use { rule := 19, vars := [none, none, none, none, at' 5, at' 6, at' 7] }]

/-- The shape of the comb, the numbers of the five stages and the programs of four of them. -/
structure Comb where
  digits : Nat
  sets : List (Nat × Nat × Nat)
  cols : Nat
  (pick first opened column last : Nat)
  (pFirst pOpened pColumn pLast : Slp)

def Comb.cfg (g : Comb) (τ : Bool) : Cfg :=
  { inner with
    rules := [.real g.pick (pickSigned (combLooks g.sets g.cols) τ), .real g.first firstSpec, .real g.column columnSpec,
      .real g.last lastSpec, .real g.opened openedSpec]
    tables := ⟨1, []⟩ :: g.sets.map fun e => Sched.combTable e.2.2 e.2.1 e.1 }

def Comb.progsOk (g : Comb) : Bool :=
  firstSpec.checkProg combInner g.pFirst firstActs && columnSpec.checkProg combInner g.pColumn columnActs &&
    lastSpec.checkProg combInner g.pLast lastActs && openedSpec.checkProg combInner g.pOpened []

def combScript : Script := fun _ f => [[.use { rule := match f.args.length with | 4 => 1 | 13 => 2 | 5 => 3 | 2 => 4 | _ => 0 }]]

def Comb.stepsOk (g : Comb) (fs : List FStep) (res : List Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd g.digits).lo params521.n 1
  let hi := (Sched.Recoding.odd g.digits).hi params521.n 1
  Nat.ble 1 g.digits && baseJob.accepts (g.cfg τ) combScript fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ g.digits)) []

structure Comb.Runs (g : Comb) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  pick : ∀ a b, R g.pick a b → PickSigned g.digits (combLooks g.sets g.cols) a b
  first : ∀ a b, a.length = 4 → R g.first a b → g.pFirst.eval a = b
  column : ∀ a b, a.length = 13 → R g.column a b → g.pColumn.eval a = b
  last : ∀ a b, a.length = 5 → R g.last a b → g.pLast.eval a = b
  opened : ∀ a b, a.length = 2 → R g.opened a b → g.pOpened.eval a = b

/-- If the checks accept the programs and the list of steps and the stages run their programs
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
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h1
  have L₀ : Laws inner (meaning k) := laws _ rfl rfl rfl
  have L : Laws combInner (meaning k) := ⟨L₀.hm, L₀.eq, L₀.nz, L₀.pnz, L₀.fin, L₀.ord⟩
  have h2 := h2 (makeOdd P521.n k).2
  simp only [Comb.stepsOk, Bool.and_eq_true, Nat.ble_eq] at h2
  have range := Sched.Recoding.range (r := .odd g.digits) (n := params521.n) (k₀ := 1) (odd_ok h2.1) le_rfl h0 hk
  have := Job.accepts_sound h2.2 (I := meaning k) (x := signBits g.digits (makeOdd P521.n k).1)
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
      (Spec.checkProg_sound c4 L (combInner_sound k)).imp fun a b h _ => hR.opened a b h⟩
  · simp only [baseJob, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, by change _ = P521.G; simp [Sched.Lin.eval]⟩
    change [v 0] = [((k : ℕ) : P521.F)]
    rw [← hkk, ZMod.natCast_zmod_val]

end NistP.Routines.A64.Base521
