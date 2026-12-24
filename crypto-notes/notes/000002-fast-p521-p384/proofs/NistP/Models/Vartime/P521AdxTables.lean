import NistP.Models.Vartime.P521Adx
import NistP.Models.Vartime.P521AdxProgs
import NistP.Models.P521Adx.MulRules
import NistP.Models.Specs.ThreeCommon9m6s
import NistP.Models.Link.Run
import NistP.Models.Common.Words

/-!
# P-521, ADX design, variable time: the table of 32, the constant tables, and the two sums with their tables
-/
namespace NistP.Models.Vartime.P521Adx
open NistP.Link NistP.Arith.Net NistP.Models.P521Adx NistP.Vartime

/-! ## The table of 32 -/

/-- The inverse of an element other than zero. -/
def inverseSpec : Link.Spec where
  nArg := 1
  nOut := 1
  pre := [{ rep := 1, args := [.var 0] }]
  post := [{ rep := 0, args := [.mul (.var 0) (.var 1), .const 1] }, { rep := 1, args := [.var 1] }]

theorem inverse_sound (k x : ℕ) : inverseSpec.Sound (meaning k) x fun a b => b = [(a.getD 0 0)⁻¹] := by
  rintro a g _ P y ha hg - - - rfl pre -
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl := List.length_eq_zero_iff.1 hg
  have h : u ≠ 0 := pre _ (List.mem_singleton_self _)
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨(mul_inv_cancel₀ h).trans Int.cast_one.symm, inv_ne_zero h⟩⟩

/-- The first program, the inversion of its last result, the second program. -/
def tableSteps : List FStep :=
  [⟨0, [.var 0, .var 1], 2, 46⟩, ⟨1, [.var 47], 48, 1⟩,
    ⟨2, (List.range 45).map (fun i => .var (2 + i)) ++ [.var 48], 49, 64⟩]

/-- The 64 coordinates, then the element that was inverted. -/
def tableRes : List Lin := (List.range 64).map (fun i => .var (49 + i)) ++ [.var 47]

def affineSpec : Link.Spec where
  nArg := 2
  nOut := 65
  nPt := 1
  pre := [{ rep := Id.aff, pt := [(1, 0)], args := [.var 0, .var 1] }]
  forbid := [[(1, 0)]]
  post := { rep := 1, args := [.var 66] } :: (List.range 32).map fun (j : Nat) =>
    { rep := Id.jac, pt := [(2 * j + 1, 0)], args := [.var (2 + 2 * j), .var (3 + 2 * j), .const 1] }

def tableCfg (p q : Slp) : Cfg :=
  { inner with rules := inner.rules.set 9 Specs.three_common_9m6s.rule ++ [.real 1 inverseSpec, product], progs := [(0, p), (2, q)] }

def tableScript : Script := fun _ f =>
  match f.id with
  | 0 => [.inline :: .use { rule := 9, vars := [at' 0, at' 1] } :: .use { rule := 5 } ::
      (List.replicate 4 [.use { rule := 10, vars := List.replicate 4 none ++ [some (.const 1)] }, .use { rule := 5 },
        .use { rule := 8 }]).flatten ++ sums :: .use { rule := 20 } ::
      ([24, 48].product [1, 3, 5, 7] ++ [12, 36, 60].product [1, 3] : List (Int × Int)).map fun (c, o) =>
        .try ([1, -1].product [1, -1] |>.map fun (s, t) => { rule := 11, pts := [some [(s * c, 0)], some [(t * o, 0)]] })]
  | 1 => [[.use { rule := 21 }]]
  | _ => [.inline :: sums :: .use { rule := 22, glob := true, vars := [at' 47, at' 48] } ::
      (List.range 32).flatMap fun (j : Nat) =>
        let pt : PLin := [(2 * j + 1, 0)]
        [turnTo pt, .use { rule := 6, pts := [some pt] },
          .use { rule := 19, vars := List.replicate 4 none ++ [at' (46 + 2 * j), at' (47 + 2 * j), some (.const 1)] }]]

def tableCheck (p q : Slp) : Bool := affineSpec.check (tableCfg p q) tableScript [] [] tableSteps tableRes

def tableFn (p q : Slp) : ℕ → List P521.F → List P521.F
  | 0, a => p.eval a
  | 1, a => [(a.getD 0 0)⁻¹]
  | _, a => q.eval a

/-- The coordinates of the 32 entries and the element that is inverted. -/
def thirtyTwo (p q : Slp) (x y : P521.F) : List P521.F := evalNet (tableFn p q) tableSteps tableRes [x, y]

/-- STATUS: If two programs pass the check, then with the inversion between them they make the affine coordinates of
`P, 3 P, .., 63 P`, and the element to invert is not zero. -/
theorem thirtyTwo_ok {p q : Slp} (h : tableCheck p q = true) (hp : p.outs.length = 46) (hq : q.outs.length = 64)
    {P : P521.Point} {x y : P521.F} (hP : IsAff P x y) : (thirtyTwo p q x y).getD 64 0 ≠ 0 ∧ ∀ i : ℕ, i < 32 →
      IsAff ((2 * (i : ℤ) + 1) • P) ((thirtyTwo p q x y).getD (2 * i) 0) ((thirtyTwo p q x y).getD (2 * i + 1) 0) := by
  have L : Laws inner (meaning 0) := laws _ rfl rfl rfl
  have s := Spec.check_sound (I := meaning 0) (x := 0) (R := fun id a b => tableFn p q id a = b) h
    ⟨L.hm, L.eq, L.nz, L.pnz, L.fin, L.ord⟩ fun z _ => ⟨fun r hr => (List.mem_append.1 hr).elim
      (fun h => (List.mem_or_eq_of_mem_set h).elim (inner_sound 0 z _ r) (· ▸ Specs.three_common_9m6s.sound _ _ z)) fun hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [Spec.Sound.mono (inverse_sound 0 z) fun _ _ e => Eq.symm e, product_sound], fun e he a b r => by
      simp only [tableCfg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact r⟩
  have len : (thirtyTwo p q x y).length = 65 := by simp [thirtyTwo, evalNet, tableRes]
  obtain ⟨g, hg, post⟩ := s [x, y] [] (thirtyTwo p q x y) [P] 0 rfl rfl len rfl (fun _ => rfl)
    (rel_evalNet (len := fun i => [46, 1].getD i 64) (fun id a => by
      match id with
      | 0 => simpa [tableFn, Slp.eval] using hp
      | 1 => rfl
      | _ + 2 => simpa [tableFn, Slp.eval] using hq) (show netOk _ tableSteps 2 = true by decide))
    (List.forall_iff_forall_mem.1 ⟨x, y, by simpa [Sched.Lin.eval] using hP, rfl, rfl⟩)
    (List.forall_iff_forall_mem.1 (by simpa [Sched.Lin.eval, affineSpec] using hP.ne_zero))
  obtain rfl := List.length_eq_zero_iff.1 hg
  generalize thirtyTwo p q x y = T at *
  have z : Expr.eval ([x, y] ++ [] ++ T ++ []) (.var 66) ≠ 0 := post _ (List.mem_cons_self ..)
  refine ⟨by simpa [Expr.eval] using z, fun i hi => ?_⟩
  obtain ⟨u, v, a, -, e1, e2⟩ : Rep.jac _ (Expr.eval _ _) (Expr.eval _ _) (Expr.eval _ _) :=
    post _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  simp only [Expr.eval, Int.cast_one, Int.cast_zero, one_pow, mul_one, List.append_nil, Nat.add_comm _ (2 * i),
    List.cons_append, List.nil_append, List.getD_cons_succ] at e1 e2
  rw [e1, e2]
  simpa [Sched.Lin.eval] using a

/-! ## The constant tables -/
open Isa NistP.Word NistP.Sched

asm_words constantWords "tables/P521Adx.S" "constant"

/-- Nine limbs of 58 bits in the order 0, 3, 1, 4, 2, 5, 6, 7, 8. -/
def limbs (r : List W) : Int :=
  (sumTo (fun j => (r.getD j 0).toNat * 2 ^ (58 * [0, 3, 1, 4, 2, 5, 6, 7, 8].getD j 0)) 9 : Nat)

def stored : List (List (Int × Int)) :=
  let l := (rows 18 192 constantWords).map fun r => (limbs (r.take 9), limbs (r.drop 9))
  [l.take 128, l.drop 128]

def oddTables : List Table := [combTable 0 1 7, combTable 260 1 6]

theorem stored_check : areCombs params521 ⟨1, 0, 1, 0⟩ (params521.gx, params521.gy) oddTables stored = true := by
  decide +kernel

def constant (t i : ℕ) : P521.F × P521.F :=
  (((stored.getD t []).getD i (0, 0)).1, ((stored.getD t []).getD i (0, 0)).2)

private theorem isAff_constant {t i : ℕ} (ht : t < 2) (hi : i < 2 ^ (oddTables.getD t default).low.length) :
    IsAff ((oddTables.getD t default).entry i • P521.G) (constant t i).1 (constant t i).2 := by
  obtain ⟨h₁, h₂⟩ := areCombs_sound (C := P521) P521.G_isAff stored_check t ht
  rw [← h₁] at hi
  simpa only [Scale.x, Scale.y, constant, Int.cast_one, Int.cast_zero, one_mul, add_zero] using
    h₂ i ((stored.getD t []).getD i (0, 0))
      (by rw [List.getD_eq_getElem?_getD (l := stored.getD t []), List.getElem?_eq_getElem hi]; rfl)

/-- STATUS: The stored table holds 128 odd multiples of `G`. -/
theorem constant_g {i : ℕ} (hi : i < 128) : IsAff ((2 * (i : ℤ) + 1) • P521.G) (constant 0 i).1 (constant 0 i).2 := by
  have e : ∀ i < 128, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 := by decide +kernel
  rw [← e i hi]; exact isAff_constant (by omega) hi

/-- STATUS: It holds 64 odd multiples of `2 ^ 260 G`. -/
theorem constant_h {i : ℕ} (hi : i < 64) :
    IsAff ((2 * (i : ℤ) + 1) • (2 : ℤ) ^ 260 • P521.G) (constant 1 i).1 (constant 1 i).2 := by
  have e : ∀ i < 64, (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 260 := by decide +kernel
  rw [← mul_smul, ← e i hi]; exact isAff_constant (by omega) hi

/-! ## The sums -/

/-- With one point. -/
def sumOne (p : P521.F × P521.F) (steps : List PosStep) : Jac P521.F :=
  let T := thirtyTwo centres entries p.1 p.2
  coreSum false (fun t i => if t < 2 then (T.getD (2 * i) 0, T.getD (2 * i + 1) 0) else constant (t - 2) i)
    (T.getD 64 0 ≠ 0) steps

/-- With two points, with or without sums of pairs. -/
def sumTwo (paired : Bool) (p q : P521.F × P521.F) (steps : List PosStep) : Jac P521.F :=
  let z := (link p.1 p.2 7).getD 4 0
  let z' := (link q.1 q.2 7).getD 4 0
  coreSum paired (fun t i => if t = 0 then eight p.1 p.2 ((z * z')⁻¹ * z') i
    else if t = 1 then eight q.1 q.2 ((z * z')⁻¹ * z) i else constant (t - 2) i) (z * z' ≠ 0) steps

variable {P₀ P₁ : P521.Point} {p q : P521.F × P521.F} {steps : List PosStep} {ks : List ℤ}

/-- STATUS: P-521, ADX design, variable time, two points: with the stored tables, the model gives
`Z = 0` or Jacobian coordinates of the sum, for every list of steps that passes the check.  The values are those of one
of three orders; the other orders scale them.  (One point: `P521AdxOne`.) -/
theorem sumTwo_correct {paired : Bool} (h : IsAff P₀ p.1 p.2) (h' : IsAff P₁ q.1 q.2)
    (hs : checkSteps [8, 8, 128, 64] ks steps) :
    let r := sumTwo paired p q steps
    SumResult 260 P₀ P₁ steps r.1 r.2.1 r.2.2 := by
  refine coreSum_correct (fun ok t i hi => ?_) hs
  have w := back_link (inv_mul_cancel₀ (of_decide_eq_true ok))
  match t, hi with
  | 0, hi => exact eight_ok h w.2 hi
  | 1, hi => exact eight_ok h' w.1 hi
  | 2, hi => exact constant_g hi
  | 3, hi => exact constant_h hi
  | _ + 4, hi => simp at hi

end NistP.Models.Vartime.P521Adx
