import NistP.Routines.Adx521.Table
import NistP.Models.Specs.OpenAdd
import NistP.Models.Specs.OpenDouble
import NistP.Models.Specs.OpenStart
/-! # P-521 on words: what the stages of [k]P do to points -/
namespace NistP.Routines.Adx521
open NistP.Link NistP.Arith.Net NistP.Models.P521Adx

def finSpec (τ : Bool) : Link.Spec where
  nArg := 5
  nOut := 3
  nPt := 1
  pre := [flag τ 4, { rep := Id.jac, pt := [(1, 0)], args := [.var 0, .var 1, .mul (.var 2) (.var 3)] }]
  post := [jac [(if τ then -1 else 1, 0)] 5 6 7]

def finActs (τ : Bool) : List Act :=
  (if τ then [.use { rule := 2 }] else []) ++ [.use { rule := 13, vars := List.replicate 4 none ++ [at' 5, at' 6, at' 7] }]

/-- The formulas of the ladder, each a whole stage. -/
def ladder : Cfg := { inner with rules := [Specs.open_start.rule, Specs.open_double.rule, Specs.open_add.rule] }
def whole (r n : Nat) : List Act := [.use { rule := r, vars := (List.range n).map at', max := 0 }]

theorem ladder_sound (k y : Nat) (R) : ∀ r ∈ ladder.rules, r.Sound (meaning k) y R := by
  simp only [ladder, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Specs.open_start.sound _ _ y, Specs.open_double.sound _ _ y, Specs.open_add.sound _ _ y⟩

/-- The numbers of the six stages and the programs of five of them. -/
structure Stages where
  (table pick start double add fin : Nat)
  (pTable pStart pDouble pAdd pFin : Slp)

def Stages.cfg (g : Stages) (τ : Bool) : Cfg :=
  { inner with
    rules := [.real g.table tableSpec, .real g.pick (pickMul τ), .real g.start Specs.open_start.spec, .real g.double Specs.open_double.spec,
      .real g.add Specs.open_add.spec, .real g.fin (finSpec τ)]
    tables := [⟨1, []⟩, ⟨32, [1, 2, 4, 8, 16]⟩] }

def Stages.progsOk (g : Stages) : Bool :=
  tableSpec.checkProg inner g.pTable tableActs && Specs.open_start.spec.checkProg ladder g.pStart (whole 0 3) &&
    Specs.open_double.spec.checkProg ladder g.pDouble (whole 1 5) && Specs.open_add.spec.checkProg ladder g.pAdd (whole 2 7) &&
    (finSpec false).checkProg inner g.pFin (finActs false) && (finSpec true).checkProg inner g.pFin (finActs true)

def Stages.stepsOk (g : Stages) (fs : List FStep) (res : List Lin) (τ : Bool) : Bool :=
  let scale := ((fs.find? (·.id == g.table)).map (·.base)).getD 0
  let lo := (Sched.Recoding.odd 522).lo params521.n 1
  let hi := (Sched.Recoding.odd 522).hi params521.n 1
  mulJob.accepts (g.cfg τ) (fun _ f => if f.id = g.double then [[.use { rule := 3, glob := true, vars := List.replicate 5 none ++ [at' scale] }]] else (List.range 6).map fun r => [.use { rule := r }]) fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ 522)) []

structure Stages.Runs (g : Stages) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  table : ∀ a b, R g.table a b → g.pTable.eval a = b
  pick : ∀ a b, R g.pick a b → PickMul a b
  start : ∀ a b, R g.start a b → g.pStart.eval a = b
  double : ∀ a b, R g.double a b → g.pDouble.eval a = b
  add : ∀ a b, R g.add a b → g.pAdd.eval a = b
  fin : ∀ a b, R g.fin a b → g.pFin.eval a = b

/-- If the checks accept the programs and the list of steps, then steps that hold lead from a scalar `1 ≤ k < n` and a
point `P` of the curve to Jacobian coordinates of `k P` with `Z ≠ 0`. -/
theorem Stages.sound {g : Stages} {fs : List FStep} {res : List Lin} (h1 : g.progsOk = true)
    (h2 : ∀ τ, g.stepsOk fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 4)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) {P : P521.Point}
    (hP : Rep.jac P (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ] at h0 hk hP ⊢
  have nz : P ≠ 0 := let ⟨_, _, h, _⟩ := hP; h.ne_zero
  generalize hkk : (v 0).val = k at *
  simp only [Stages.progsOk, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h1
  have L : Laws inner (meaning k) := laws _ rfl rfl rfl
  have L' : Laws ladder (meaning k) := laws _ rfl rfl rfl
  have range := Sched.Recoding.range (r := .odd 522) (n := params521.n) (k₀ := 1) (odd_ok (by omega)) le_rfl h0 hk
  have := Job.accepts_sound (h2 (makeOdd P521.n k).2) (I := meaning k) (x := signBits 522 (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq nz) nz
    ?_ range.1 range.2 (by simp)
  · rw [signed_value nz hk (by omega)] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [Stages.cfg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨(Spec.checkProg_sound c1 L (inner_sound k)).imp fun a b _ _ => hR.table a b,
      (pickMul_sound hk).imp fun a b _ _ => hR.pick a b,
      (Spec.checkProg_sound c2 L' (ladder_sound k)).imp fun a b _ _ => hR.start a b,
      (Spec.checkProg_sound c3 L' (ladder_sound k)).imp fun a b _ _ => hR.double a b,
      (Spec.checkProg_sound c4 L' (ladder_sound k)).imp fun a b _ _ => hR.add a b, ?_⟩
    cases (makeOdd P521.n k).2
    · exact (Spec.checkProg_sound c5 L (inner_sound k)).imp fun a b _ _ => hR.fin a b
    · exact (Spec.checkProg_sound c6 L (inner_sound k)).imp fun a b _ _ => hR.fin a b
  · simp only [mulJob, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, (show Rep.jac ((1 : ℤ) • P + 0) (v 1) (v 2) (v 3) by simpa using hP)⟩
    change [v 0] = [((k : ℕ) : P521.F)]
    rw [← hkk, ZMod.natCast_zmod_val]

end NistP.Routines.Adx521
