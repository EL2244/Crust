import NistP.Models.Link.ReplaySound
import NistP.Models.P521Adx.MulRules
import NistP.Models.Specs.DblUvfFrame
import NistP.Models.Specs.MaddUvfFrame
import NistP.Models.Specs.JacNJacUVF
import NistP.Models.Specs.JacJacN
import NistP.Models.Specs.JacNLift
import NistP.Models.Specs.Table32FiveCentres217
/-! # P-521 on the words of AArch64, `[k]P`: what each stage does to points -/
namespace NistP.Models.P521A64
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Adx

/-- Every step negates, so the entries of the even windows below the top are negated, and all if `K = n - k`. -/
def turned (τ : Bool) (i : Nat) : Bool := τ ^^ decide (i < 86 ∧ i % 2 = 0)

/-- Arguments: the scalar and the 32 entries.  Results: the entries for the 87 windows, the lowest first, and for each
whether it is to be negated. -/
def Pick (a b : List P521.F) : Prop :=
  let K := makeOdd P521.n (a.getD 0 0).val
  let x := signBits 522 K.1
  ∀ i < 87,
    let s := x.testBit (6 * i + 5)
    let j := index x s (mulLook i).low
    b.getD (2 * i) 0 = a.getD (1 + 2 * j) 0 ∧ b.getD (1 + 2 * i) 0 = a.getD (2 + 2 * j) 0 ∧
      b.getD (174 + i) 0 = if !s ^^ turned K.2 i then 1 else 0

/-- The point `(x, y)` at the scale `c`, negated if `b` is 1. -/
def entry (x y b c : Nat) (pt : PLin) : Pat :=
  { rep := Id.jac, pt := pt, args := [.var x, .sub (.var y) (.smul 2 (.mul (.var y) (.var b))), .var c] }

def pickSpec (τ : Bool) : Link.Spec where
  nArg := 65
  nG := 1
  nOut := 261
  nPt := 1
  abs := true
  looks := (List.range 87).map mulLook
  pre := { rep := 20, args := [.var 0] } :: (List.range 32).map fun (j : Nat) =>
    { rep := Id.jac, pt := [(2 * j + 1, 0)], args := [.var (1 + 2 * j), .var (2 + 2 * j), .var 65] }
  post := (List.range 87).map fun i => entry (66 + 2 * i) (67 + 2 * i) (240 + i) 65 [(sgn (turned τ i), 1 + i)]

theorem pick_sound {I : Interp P521.Point P521.F} {k : Nat} (hk : k < P521.n) (h3 : Has I (scalar k) := by rfl)
    (hj : Has I (E.jac P521) := by rfl) :
    (pickSpec (makeOdd P521.n k).2).Sound I (signBits 522 (makeOdd P521.n k).1) Pick := by
  intro a g b P y ha hg hb hP hy hR pre _
  obtain rfl := hy rfl
  obtain ⟨F, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  change a.length = 65 at ha
  have ek : a.getD 0 0 = k := by
    have := h3.elim (pre _ (List.mem_cons_self ..)) rfl rfl
    simpa [scalar, Expr.eval, getD_left, ha] using this
  have tab : ∀ j : ℕ, j < 32 → Rep.jac ((2 * (j : ℤ) + 1) • B) (a.getD (1 + 2 * j) 0) (a.getD (2 + 2 * j) 0) F := fun j h => by
    refine hj.elim (pre _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 h)))) (by simp [Sched.Lin.eval])
      (l' := [_, _, _]) ?_
    simp only [List.map_cons, List.map_nil, Expr.eval]
    rw [getD_left (by omega), getD_left (by omega), getD_right (j := 0) (by omega)]; rfl
  simp only [Pick, ek, val_cast hk] at hR
  clear hy
  generalize signBits 522 (makeOdd P521.n k).1 = x at *
  generalize (makeOdd P521.n k).2 = τ at *
  refine ⟨[], rfl, fun f hf => ?_⟩
  have out : ∀ i j, i = 66 + j → (a ++ [F] ++ b ++ []).getD i ((0 : ℤ) : P521.F) = b.getD j 0 := fun i j e => by
    rw [List.append_nil, getD_right (by simp [ha]; omega)]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  have hi := List.mem_range.1 hi
  obtain ⟨e1, e2, e3⟩ := hR i hi
  have hlt : index x (x.testBit (6 * i + 5)) (mulLook i).low < 32 := by simpa [mulLook] using P521Adx.index_lt _ _ (mulLook i).low
  have l := look_jac (tab _ hlt)
  have el := eval_look B (Look.val x [B]) (l := (List.range 87).map mulLook) (i := i) (e := mulLook i) (by simp [hi])
  refine hj.intro (Q' := sgn (turned τ i) • (mulLook i).val x [B])
    (l' := [b.getD (2 * i) 0, b.getD (1 + 2 * i) 0 - ((2 : ℤ) : P521.F) * (b.getD (1 + 2 * i) 0 * b.getD (174 + i) 0), F]) ?_ ?_ ?_
  · rw [← el]; simp [entry, pickSpec, Sched.Lin.eval]
  · simp only [entry, List.map_cons, List.map_nil, Expr.eval, out (66 + 2 * i) (2 * i) (by omega),
      out (67 + 2 * i) (1 + 2 * i) (by omega), out (240 + i) (174 + i) (by omega)]
    rw [List.append_nil, getD_left (by simp [ha])]
    simp [List.getD_eq_getElem?_getD, ← ha]
  · rw [e1, e2, e3]
    change Rep.jac _ _ _ _
    generalize (mulLook i).val x [B] = Q at l
    generalize x.testBit (6 * i + 5) = s at l
    obtain ⟨_, _, h, hz, e, e'⟩ := l
    cases turned τ i <;> cases s <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul, Bool.not_true, Bool.not_false,
      Bool.xor_false, Bool.xor_true] at e' ⊢
    · exact ⟨_, _, h, hz, e, by rw [← e']; push_cast; ring⟩
    · exact ⟨_, _, h, hz, e, by rw [← e']; push_cast; ring⟩
    · exact ⟨_, _, h.neg, hz, e, by push_cast; linear_combination -e'⟩
    · exact ⟨_, _, h.neg, hz, e, by push_cast; linear_combination -e'⟩

/-- The state `U V X N F g Z` from variable `s` on, at the scale `c`; the x-coordinate's numerator is `κ X`. -/
def state (κ : Int) (s c : Nat) (pt : PLin) : List Pat :=
  let X : Expr := .smul κ (.var (s + 2))
  let Z : Expr := .mul (.var (s + 6)) (.var c)
  [{ rep := Id.jacUVF, pt := pt, args := [X, .var (s + 3), Z, .var s, .var (s + 1), .var (s + 4)] },
    { rep := Id.jacN, pt := pt, args := [X, .var (s + 3), Z] }, { rep := 0, args := [.var (s + 5), .sq (.var (s + 3))] }]

def tableSpec : Link.Spec where
  nArg := 3
  nOut := 65
  nPt := 1
  pre := [{ rep := Id.aff, pt := [(1, 0)], args := [.var 0, .var 1] }, { rep := 0, args := [.var 2, .const 1] }]
  forbid := [[(1, 0)]]
  post := (List.range 32).map fun (j : Nat) => jac [(2 * j + 1, 0)] (4 + 2 * j) (5 + 2 * j) 3

def startSpec (κ : Int) : Link.Spec where
  nArg := 4
  nOut := 7
  nPt := 1
  pre := [entry 0 1 2 3 [(1, 0)]]
  post := state κ 4 3 [(1, 0)]

def doubleSpec (κ : Int) : Link.Spec where
  nArg := 7
  nG := 1
  nOut := 7
  nPt := 1
  pre := state κ 0 7 [(1, 0)]
  post := state κ 8 7 [(-2, 0)]

def addSpec (κ : Int) : Link.Spec where
  nArg := 10
  nG := 1
  nOut := 7
  nPt := 2
  pre := entry 7 8 9 10 [(1, 1)] :: state κ 0 10 [(1, 0)]
  forbid := [[(2, 0), (-1, 1)], [(2, 0), (1, 1)]]
  post := state κ 11 10 [(2, 0), (-1, 1)]

/-- Arguments: `X N Z` and the scale. -/
def finishSpec (κ : Int) : Link.Spec where
  nArg := 4
  nOut := 3
  nPt := 1
  pre := [{ rep := Id.jacN, pt := [(1, 0)], args := [.smul κ (.var 0), .var 1, .mul (.var 2) (.var 3)] }]
  post := [jac [(1, 0)] 4 5 6]

/-- The rules of `Models.P521Adx`, and from number 21 on those of the state above. -/
def within : Cfg :=
  { inner with
    rules := inner.rules ++ [Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule, Specs.jacN_jacUVF.rule, Specs.jac_jacN.rule,
      Specs.jacN_lift.rule, product, Specs.table_32_five_centres_217.rule]
    fin := Id.jacUVF :: inner.fin }

def meaning (k : Nat) : Interp P521.Point P521.F :=
  interp [E.jac P521, E.jacSlope P521, E.aff P521, E.jacN P521, E.jacL P521, E.jacUVF P521, scalar k, isG]

theorem within_sound (k y : Nat) (R) : ∀ r ∈ within.rules, r.Sound (meaning k) y R := by
  simp only [within, inner, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Specs.slope_start_frame.sound _ _ y, Specs.slope_from_tangent_1m2s.sound _ _ y, Specs.dbl2_slope_frame.sound _ _ y,
    Specs.dbl2_slope_last_frame.sound _ _ y, Specs.madd_tangent_common.sound _ _ y, Specs.jacL_jacN.sound _ _ y,
    Specs.jacN_jac.sound _ _ y, Specs.jac_neg.sound _ _ y, Specs.jacN_ord.sound _ _ y, Specs.three_scaled.sound _ _ y,
    Specs.ladder_double_4m4s.sound _ _ y, Specs.jacN_diff.sound _ _ y, Specs.jacN_reframe.sound _ _ y, Specs.frame_add.sound _ _ y,
    Specs.frame_sub.sound _ _ y, Specs.frame_add_sym.sound _ _ y, Specs.frame_sub_sym.sound _ _ y, Specs.jacN_neg.sound _ _ y,
    Specs.jacL_scale.sound _ _ y, Specs.jac_lift.sound _ _ y, Specs.jacN_nz.sound _ _ y, Specs.dbl_uvf_frame.sound _ _ y,
    Specs.madd_uvf_frame.sound _ _ y, Specs.jacN_jacUVF.sound _ _ y, Specs.jac_jacN.sound _ _ y, Specs.jacN_lift.sound _ _ y, product_sound,
    Specs.table_32_five_centres_217.sound _ _ y⟩

def tableActs : List Act :=
  .use { rule := 27, vars := [at' 0, at' 1, some (.const (-3))] } :: (List.range 32).map fun (j : Nat) =>
    .use { rule := 6, pts := [some [(2 * j + 1, 0)]], vars := [at' (4 + 2 * j), at' (5 + 2 * j), at' 3] }

def startActs : List Act := [.use { rule := 24 }, .use { rule := 23, vars := [none, none, none, at' 4, at' 5, at' 8] }]

def doubling (κ : Int) : Act := .use { rule := 21, vars := [some (.smul κ (.var 2)), at' 3, at' 6, at' 0, at' 1, at' 4] }

/-- Twice the y-coordinate of the entry. -/
def twice : Expr := .smul 2 (.sub (.var 8) (.smul 2 (.mul (.var 8) (.var 9))))

def addActs (p : Slp) : List Act :=
  let k := 17 + p.nIn + p.lines.length
  [.use { rule := 24 }, doubling 1, .use { rule := 22, vars := [at' k, at' (k + 1), at' (k + 2), at' 7, some twice] }]

def finishActs : List Act := [.use { rule := 6 }, .use { rule := 19, vars := List.replicate 4 none ++ [at' 4, at' 5, at' 6] }]

/-- A stage: its number, its program and the acts by which the checker follows it. -/
structure Part where
  id : Nat
  prog : Slp
  acts : List Act

structure MulStages where
  κ : Int
  pick : Nat
  (table start double add finish : Part)

def MulStages.cfg (g : MulStages) (τ : Bool) : Cfg :=
  { within with
    rules := [.real g.table.id tableSpec, .real g.pick (pickSpec τ), .real g.start.id (startSpec g.κ), .real g.double.id (doubleSpec g.κ),
      .real g.add.id (addSpec g.κ), .real g.finish.id (finishSpec g.κ)]
    tables := [⟨1, []⟩, ⟨32, [1, 2, 4, 8, 16]⟩] }

def Part.ok (p : Part) (sp : Link.Spec) : Bool := sp.checkProg within p.prog p.acts

def MulStages.progsOk (g : MulStages) : Bool :=
  g.table.ok tableSpec && g.start.ok (startSpec g.κ) && g.double.ok (doubleSpec g.κ) && g.add.ok (addSpec g.κ) &&
    g.finish.ok (finishSpec g.κ)

def mulJob : Job where
  nIn := 3
  init := [{ rep := 20, args := [.var 0] }, { rep := Id.aff, pt := [(1, 0)], args := [.var 1, .var 2] }]
  rep := Id.jac

/-- Each step is tried with each rule; the result is `± K P` with `K = 2 x + 1 - 2 ^ 522`. -/
def MulStages.stepsOk (g : MulStages) (fs : List FStep) (res : List Arith.Net.Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd 522).lo params521.n 1
  let hi := (Sched.Recoding.odd 522).hi params521.n 1
  mulJob.passes (g.cfg τ) (fun _ _ => (List.range 6).map fun r => [.use { rule := r }]) fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ 522)) []

def Part.Runs (p : Part) (R : Nat → List P521.F → List P521.F → Prop) : Prop := ∀ a b, R p.id a b → b = p.prog.eval a

/-- The stages do what they are said to do. -/
structure MulStages.Runs (g : MulStages) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  pick : ∀ a b, R g.pick a b → Pick a b
  table : g.table.Runs R
  start : g.start.Runs R
  double : g.double.Runs R
  add : g.add.Runs R
  finish : g.finish.Runs R

theorem within_laws (k : Nat) : Laws within (meaning k) := laws _ rfl rfl rfl

theorem Part.sound {p : Part} {sp : Link.Spec} {R} (h : p.ok sp = true) (r : p.Runs R) (k x : Nat) : sp.Sound (meaning k) x (R p.id) :=
  (Spec.checkProg_sound h (within_laws k) (within_sound k)).imp fun a b _ _ e => (r a b e).symm

/-- STATUS: P-521 on the words of AArch64: if the checks accept the programs and the list of steps and the stages
run their programs and look-ups (`Runs`), then steps that hold
lead from a scalar `1 ≤ k < n` and a point `P` of the curve to Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem MulStages.sound {g : MulStages} {fs : List FStep} {res : List Arith.Net.Lin} (h1 : g.progsOk = true)
    (h2 : ∀ τ, g.stepsOk fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 3)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) {P : P521.Point}
    (hP : IsAff P (a.getD 1 0) (a.getD 2 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ] at h0 hk hP ⊢
  generalize hkk : (v 0).val = k at *
  simp only [MulStages.progsOk, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h1
  have L := within_laws k
  have range := Sched.Recoding.range (r := .odd 522) (n := params521.n) (k₀ := 1) (odd_ok (by omega)) le_rfl h0 hk
  have := Job.passes_sound (sc := fun _ _ => []) (h2 (makeOdd P521.n k).2) (I := meaning k) (x := signBits 522 (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq hP.ne_zero) hP.ne_zero
    ?_ range.1 range.2 (by simp)
  · rw [signed_value hP.ne_zero hk (by omega)] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [MulStages.cfg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨Part.sound c1 hR.table k _, (pick_sound hk).imp fun a b _ _ => hR.pick a b, Part.sound c2 hR.start k _,
      Part.sound c3 hR.double k _, Part.sound c4 hR.add k _, Part.sound c5 hR.finish k _⟩
  · simp only [mulJob, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, v 1, v 2, by simpa [Sched.Lin.eval] using hP, rfl, rfl⟩
    change [v 0] = [((k : ℕ) : P521.F)]
    rw [← hkk, ZMod.natCast_zmod_val]

end NistP.Models.P521A64
