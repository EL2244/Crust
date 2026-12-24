import NistP.Models.Link.ReplaySound
import NistP.Models.P521A64.MulOne
/-! # [k]P on P-521 for AArch64: what each stage does to points -/
namespace NistP.Routines.A64.Times521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models NistP.Models.P521Adx
open NistP.Models.P521A64 (tableOneActs withinAt_sound within_laws)

/-- Every step negates, the first too, so the entries of the even windows are negated, and all if `K = n - k`. -/
def turned (τ : Bool) (i : Nat) : Bool := τ ^^ decide (i % 2 = 0)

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

def pickSpec (τ : Bool) : Link.Spec where
  nArg := 65
  nG := 1
  nOut := 261
  nPt := 1
  abs := true
  looks := (List.range 87).map mulLook
  pre := { rep := 20, args := [.var 0] } :: (List.range 32).map fun (j : Nat) =>
    { rep := Id.jac, pt := [(2 * j + 1, 0)], args := [.var (1 + 2 * j), .var (2 + 2 * j), .var 65] }
  post := (List.range 87).map fun i => P521A64.entry (66 + 2 * i) (67 + 2 * i) (240 + i) 65 [(sgn (turned τ i), 1 + i)]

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
  · rw [← el]; simp [P521A64.entry, pickSpec, Sched.Lin.eval]
  · simp only [P521A64.entry, List.map_cons, List.map_nil, Expr.eval, out (66 + 2 * i) (2 * i) (by omega),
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

/-- Arguments: X, Y, Z.  Results: the scale F, the entries, F². -/
def tableSpec : Link.Spec := { tableOneSpec with nOut := 66, post := tableOneSpec.post ++ [{ rep := 0, args := [.var 68, .sq (.var 3)] }] }

/-- Arguments: the entry, its sign and the square of the scale. -/
def startSpec (κ : Int) : Link.Spec where
  nArg := 4
  nG := 1
  nOut := 7
  nPt := 1
  pre := [P521A64.entry 0 1 2 4 [(1, 0)], { rep := 0, args := [.var 3, .sq (.var 4)] }]
  post := P521A64.state κ 5 4 [(-1, 0)]

structure MulStages where
  κ : Int
  pick : Nat
  (table start double add finish : P521A64.Part)

def MulStages.cfg (g : MulStages) (τ : Bool) : Cfg :=
  { P521A64.within with
    rules := [.real g.table.id tableSpec, .real g.pick (pickSpec τ), .real g.start.id (startSpec g.κ), .real g.double.id (P521A64.doubleSpec g.κ),
      .real g.add.id (P521A64.addSpec g.κ), .real g.finish.id (P521A64.finishSpec g.κ)]
    tables := [⟨1, []⟩, ⟨32, [1, 2, 4, 8, 16]⟩] }

/-- The stages do what they are said to do. -/
structure MulStages.Runs (g : MulStages) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  pick : ∀ a b, R g.pick a b → Pick a b
  table : g.table.Runs R
  start : g.start.Runs R
  double : g.double.Runs R
  add : g.add.Runs R
  finish : g.finish.Runs R

def MulStages.progsOne (g : MulStages) : Bool :=
  tableSpec.checkProg withinAt g.table.prog g.table.acts && g.start.ok (startSpec g.κ) && g.double.ok (P521A64.doubleSpec g.κ) && g.add.ok (P521A64.addSpec g.κ) &&
    g.finish.ok (P521A64.finishSpec g.κ)

def MulStages.stepsOne (g : MulStages) (fs : List FStep) (res : List Arith.Net.Lin) (τ : Bool) : Bool :=
  let lo := (Sched.Recoding.odd 522).lo params521.n 1
  let hi := (Sched.Recoding.odd 522).hi params521.n 1
  mulJobAt.passes (g.cfg τ) (fun _ _ => (List.range 6).map fun r => [.use { rule := r }]) fs res lo hi [⟨lo, hi, 520⟩]
    (sgn τ * 2) (sgn τ * (1 - 2 ^ 522)) []

/-- STATUS: if the checks accept the programs and the list of steps, and the stages run their programs and look-ups, then steps that hold lead from a scalar
`1 ≤ k < n` and Jacobian coordinates of a point `P` to Jacobian coordinates of `k P`. -/
theorem MulStages.soundOne {g : MulStages} {fs : List FStep} {res : List Arith.Net.Lin} (h1 : g.progsOne = true)
    (h2 : ∀ τ, g.stepsOne fs res τ = true) {R} (hR : g.Runs R) {a b : List P521.F} (ha : a.length = 4)
    (h : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val) (hk : (a.getD 0 0).val < P521.n) {P : P521.Point}
    (hP : Rep.jac P (a.getD 1 0) (a.getD 2 0) (a.getD 3 0)) :
    Rep.jac ((a.getD 0 0).val • P) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := h
  rw [ha] at hv
  subst hv
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ] at h0 hk hP ⊢
  generalize hkk : (v 0).val = k at *
  simp only [MulStages.progsOne, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h1
  have L := within_laws k
  have nz : P ≠ 0 := let ⟨_, _, q, _⟩ := hP; q.ne_zero
  have range := Sched.Recoding.range (r := .odd 522) (n := params521.n) (k₀ := 1) (odd_ok (by omega)) le_rfl h0 hk
  have := Job.passes_sound (sc := fun _ _ => []) (h2 (makeOdd P521.n k).2) (I := P521A64.meaning k) (x := signBits 522 (makeOdd P521.n k).1)
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ ⟨?_, fun _ h => by cases h⟩ hs (P521.addOrderOf_eq nz) nz
    ?_ range.1 range.2 (by simp)
  · rw [signed_value nz hk (by omega)] at this
    generalize res.map _ = l at this
    match l, this with
    | [_, _, _], this => exact this
  · simp only [MulStages.cfg, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(Spec.checkProg_sound c1 (laws _ rfl rfl rfl) (withinAt_sound k)).imp fun a b _ _ e => (hR.table a b e).symm,
      (pick_sound hk).imp fun a b _ _ => hR.pick a b, P521A64.Part.sound c2 hR.start k _,
      P521A64.Part.sound c3 hR.double k _, P521A64.Part.sound c4 hR.add k _, P521A64.Part.sound c5 hR.finish k _⟩
  · simp only [mulJobAt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_⟩
    · change [v 0] = [((k : ℕ) : P521.F)]
      rw [← hkk, ZMod.natCast_zmod_val]
    · change Rep.jac _ (v 1) (v 2) (v 3)
      simpa [P521Adx.jac, Sched.Lin.eval] using hP

end NistP.Routines.A64.Times521
