import NistP.Models.Vartime.P521Avx512fHalf
import NistP.Models.Vartime.Spaced
/-!
# P-521, AVX-512F design, public data: `Z ≠ 0` unless an addition is exceptional

The check of `P521Avx512fHalfDefs` assumes `Z ≠ 0` and works back.  The one here assumes that the combinations of points that the additions
need do not vanish, and works forward.
-/
set_option exponentiation.threshold 1000

namespace NistP.Models.Vartime.P521Avx512f
open NistP.Link NistP.Sched NistP.Arith.Net
open NistP.Models.P521Ifma512 (five odd16 E.number)
open NistP.Models.Vartime.P521Ifma512 (linE five_val)

/-! ## The relations -/

/-- What the digits of `y` add up to from place `i` on. -/
def part (y i : ℕ) : ℤ := 2 * (y / 32 ^ i : ℕ) + 1 - 32 ^ (53 - i)

theorem part_step (y : ℕ) {i : ℕ} (h : i < 53) : part y i = 32 * part y (i + 1) + digit y (5 * i) := by
  have : ((y / 32 ^ i : ℕ) : ℤ) = 32 * (y / 32 ^ (i + 1) : ℕ) + (y / 32 ^ i % 32 : ℕ) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  rw [part, part, digit, Nat.shiftRight_eq_div_pow, pow_mul, show 53 - i = 53 - (i + 1) + 1 by omega, pow_succ 32 (53 - (i + 1)), this]
  norm_num only; ring

theorem part_end {y : ℕ} (h : y < 2 ^ 265) : part y 53 = 0 := by rw [part, Nat.div_eq_of_lt (by norm_num at h ⊢; exact h)]; rfl

theorem digit_odd (y p : ℕ) : digit y p % 2 = 1 ∧ (digit y p).natAbs < 32 := by unfold digit; omega

theorem part_abs {y i : ℕ} (h : y < 2 ^ 265) (hi : i ≤ 53) : (part y i).natAbs < 32 ^ (53 - i) := by
  have a : y / 32 ^ i < 32 ^ (53 - i) := Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hi]; exact h.trans_eq (by norm_num))
  rw [part, show (32 : ℤ) ^ (53 - i) = ((32 ^ (53 - i) : ℕ) : ℤ) by push_cast; rfl]
  generalize y / 32 ^ i = q at a ⊢
  generalize 32 ^ (53 - i) = B at a ⊢
  omega

/-- Coefficients of the two points, of `G` and of `2 ^ 265 G`: two sums at each place, and `(R + T) + R` for `R` sixteen times the places above. -/
def rels4 (a b c d : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  (List.range 53).flatMap (fun i => diffSum (digit a (5 * i), 0, 0, 0) (0, digit b (5 * i), 0, 0) ++
    diffSum (digit a (5 * i), digit b (5 * i), 0, 0) (0, 0, digit c (5 * i), digit d (5 * i))) ++
  (List.range 52).flatMap fun i =>
    diffSum (16 * part a (i + 1), 16 * part b (i + 1), 16 * part c (i + 1), 16 * part d (i + 1))
      (digit a (5 * i), digit b (5 * i), digit c (5 * i), digit d (5 * i)) ++ [(part a i, part b i, part c i, part d i)]

/-- In each relation the coefficient of the first point is odd and short. -/
theorem rels4_odd {a : ℕ} (ha : a < 2 ^ 265) (b c d : ℕ) : ∀ r ∈ rels4 a b c d, r.1 % 2 = 1 ∧ r.1.natAbs < 2 ^ 265 := by
  simp only [rels4, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, diffSum, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.fst_sub, Prod.fst_add]
  have e : 32 ^ 53 = 2 ^ 265 ∧ 64 < 2 ^ 265 := by decide +kernel
  refine ⟨fun i _ => ?_, fun i hi => ?_⟩
  · have := digit_odd a (5 * i); omega
  · have := digit_odd a (5 * i)
    have := part_step a (i := i) (by omega)
    have := part_abs ha (i := i + 1) (by omega)
    have p : 32 * 32 ^ (53 - (i + 1)) ≤ 32 ^ 53 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- The point that four coefficients name. -/
noncomputable def named (A B : P521.Point) (r : ℤ × ℤ × ℤ × ℤ) : P521.Point :=
  r.1 • A + r.2.1 • B + (r.2.2.1 + 2 ^ 265 * r.2.2.2) • P521.G

/-- The relations for odd numbers `k₀, k₁` of the points and a number `t` of `G`, which is made odd by adding `n`. -/
def relsOf (k₀ k₁ t : ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  let x := ((if t % 2 = 1 then t else t + P521.n) / 2 + 2 ^ 529).toNat
  rels4 (k₀ / 2 + 2 ^ 264).toNat (k₁ / 2 + 2 ^ 264).toNat (x % 2 ^ 265) (x / 2 ^ 265)

theorem relsOf_eq {a b c d : ℕ} {k₀ k₁ t e : ℤ} (ha : signed a = k₀) (hb : signed b = k₁) (hc : c < 2 ^ 265) (he : e = 0 ∨ e = 1)
    (ht : signed c + 2 ^ 265 * signed d = t + e * P521.n) : relsOf k₀ k₁ t = rels4 a b c d := by
  have n : P521.n % 2 = 1 := by decide +kernel
  have x : ((if t % 2 = 1 then t else t + P521.n) / 2 + 2 ^ 529).toNat = c + 2 ^ 265 * d := by
    unfold signed at ht; rcases he with rfl | rfl <;> split <;> omega
  have ea : (k₀ / 2 + 2 ^ 264).toNat = a := by unfold signed at ha; omega
  have eb : (k₁ / 2 + 2 ^ 264).toNat = b := by unfold signed at hb; omega
  rw [relsOf, x, ea, eb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, Nat.zero_add]

/-- The relations `α P + β Q + γ G = 0` under which the sum of four multiples may come out with `Z = 0`; bit `t` of `s` is the sign of number `t`. -/
def halfRels (k : ℕ → ℕ) (s : ℕ) : List (ℤ × ℤ × ℤ) :=
  (relsOf (sgn (s.testBit 0) * k 0) (sgn (s.testBit 1) * k 1) (sgn (s.testBit 2) * k 2 + 2 ^ 260 * (sgn (s.testBit 3) * k 3))).map
    fun r => (r.1, r.2.1, r.2.2.1 + 2 ^ 265 * r.2.2.2)

/-- The numbers that the method accepts. -/
def HalfFits (k : ℕ → ℕ) (_ : ℕ) : Prop := k 0 % 2 = 1 ∧ k 1 % 2 = 1 ∧ ∀ t < 4, k t < 2 ^ 264

/-! ## The check -/

def lane (i : ℕ) : PLin := [(1, 3 + i), (1, 56 + i), (1, 109 + i)]

def halfForbid : List PLin :=
  (List.range 53).flatMap (fun i => pm [(1, 3 + i)] [(1, 56 + i)] ++ pm [(1, 3 + i), (1, 56 + i)] [(1, 109 + i)]) ++
  (List.range 52).flatMap fun i => pm (scale 16 (above 32 lane (52 - i) (i + 1))) (lane i) ++ [above 32 lane (53 - i) i]

def halfOn : Link.Spec := { halfSpec with forbid := halfSpec.forbid ++ halfForbid }

def twiceOn : Link.Spec := { Specs.window_twice_plus_frame.spec with pre := Specs.window_twice_plus_frame.spec.pre.reverse }

theorem twiceOn_sound {C : Curve} {I : Interp C.Point C.F} {x : Nat} (hj : Has I (E.jacN C) := by rfl) (hl : Has I (E.jacL C) := by rfl) :
    twiceOn.Sound I x fun a b => Formulas.window_twice_plus_frame.prog.eval a = b := fun a g b P y h1 h2 h3 h4 h5 h6 h7 =>
  Specs.window_twice_plus_frame.sound C I x hj hl a g b P y h1 h2 h3 h4 h5 h6 fun f hf => h7 f (List.mem_reverse.2 hf)

/-- Rule 39, after those of `halfRules`, is `2 R + T` for `R ≠ ±T` and `2 R + T ≠ 0`. -/
def cfgOn (s : Ids) (code : Code) : Cfg :=
  code.cfg params521 (halfRules s ++ [.virt Formulas.window_twice_plus_frame.prog twiceOn])
    [Id.jac, Id.jacN, Id.jacL, Id.aff, Id.plane, Id.planeEta] [odd16, tableG]

/-- The sums that the method makes twice, in two lanes: each use has three results. -/
def repeats (s : Ids) (code : Code) : List Act × List Act :=
  let c := { cfgOn s code with name := false }
  match sumsBy 0, halfOn.state c (halfScript s []) [] [] code.steps with
  | .auto a, some st =>
    let l := Auto.slopes { a with every := true } c.m st
    let t := fun (u : Use) => u.raw.getD 5 none
    ((l.take (l.length / 2)).map .try, (l.drop (l.length / 2)).flatMap fun us =>
      let ts := (us.map t).eraseDups
      if ts.length > 1 then ts.map fun x => .try (us.filter (t · == x)) else [])
  | _, _ => ([], [])

def lastOn (s : Ids) (code : Code) : List Act :=
  let ws := code.steps.filter (·.id = s.window)
  let arg := fun (f : FStep) (i : Nat) => linE (f.args.getD i default)
  let r := fun (i : Nat) => linE (code.res.getD i default)
  let (diffs, twice) := repeats s code
  let k := 3 * twice.length
  let double := Act.try ([(30, 0), (31, 0), (32, 0), (32, 2)].map fun d =>
    { rule := d.1, max := d.2, vars := [none, none, none, none, some (.var k)] })
  let half : Int := (params521.p + 1) / 2
  diffs ++ twice ++ [sumsBy 0, exact true (arg (ws.headD default) 1) (.smul half (arg (ws.headD default) 0)), .use { rule := 35 },
    .use { rule := 28 }] ++
  ws.zipIdx.flatMap (fun (f, w) => [exact true (arg f 4) (arg f 5),
    .use { rule := 36, glob := true, vars := [some (arg f 4), some (arg f 5)] }, double, double, double, double,
    .use { rule := 29 }, .use { rule := 39, max := 3, vars := [none, none, none] ++ at' [k + 1 + 22 * w, k + 2 + 22 * w, k] }]) ++
  [.use { rule := 29 }, exact true (r 0) (r 1), .use { rule := 7, glob := true, vars := [some (r 0), some (r 1), some (r 2)] }]

def halfCheckOn (s : Ids) (code : Code) : Bool :=
  P521Ifma512.arities code && code.steps.all (·.id != s.free) && code.progs.all (·.1 != s.free) && code.res.length == 3 &&
    !([s.pickA, s.pickB, s.look].contains s.free) &&
    halfOn.check (cfgOn s code) (halfScript s []) [] (lastOn s code) code.steps code.res

theorem halfForbid_ne {a b c d : Nat} (ha : a < 2 ^ 265) (hb : b < 2 ^ 265) (hc : c < 2 ^ 265) (hd : d < 2 ^ 265)
    {A B : P521.Point} (h : ∀ r ∈ rels4 a b c d, named A B r ≠ 0) : ∀ l ∈ halfForbid,
    Sched.Lin.eval ([A, B, P521.G] ++ halfSpec.looks.map (Look.val (joined a b c d) [A, B, P521.G])) l ≠ 0 := by
  have bits := fun i => joined_bits (a := a) (b := b) (c := c) d (by omega) (by omega) (by omega) (i := i)
  generalize joined a b c d = x at bits
  generalize hE : [A, B, P521.G] ++ halfSpec.looks.map (Look.val x [A, B, P521.G]) = E
  have g : ∀ i < 53, E.getD (3 + i) 0 = digit a (5 * i) • A ∧ E.getD (56 + i) 0 = digit b (5 * i) • B ∧
      E.getD (109 + i) 0 = (digit c (5 * i) + 2 ^ 265 * digit d (5 * i)) • P521.G := fun i hi => by
    have g0 : E.getD (3 + i) 0 = (lookAt 0 i).val x [A, B, P521.G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, Nat.add_comm 3, List.getElem?_append, hi]
    have g1 : E.getD (56 + i) 0 = (lookAt 1 i).val x [A, B, P521.G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, show 56 + i = 53 + i + 3 by omega, List.getElem?_append, hi]
    have g2 : E.getD (109 + i) 0 = (lookG 2 i).val x [A, B, P521.G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, show 109 + i = 53 + (53 + i) + 3 by omega, List.getElem?_append, hi]
    have d0 : digit x (300 * 0 + 5 * i) = digit a (5 * i) :=
      digit_congr fun j hj => by rw [Nat.mul_zero, Nat.zero_add]; exact (bits _ (by omega)).1
    have d1 : digit x (300 * 1 + 5 * i) = digit b (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.1
    have d2 : digit x (600 + 5 * i) = digit c (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.2.1
    have d3 : digit x (900 + 5 * i) = digit d (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.2.2
    rw [g0, g1, g2, lookG_val, lookAt, lookAt, five_val, five_val, ← digit, ← digit, d0, d1, d2, d3]
    exact ⟨rfl, rfl, rfl⟩
  have l : ∀ i < 53, Sched.Lin.eval E (lane i) = named A B (digit a (5 * i), digit b (5 * i), digit c (5 * i), digit d (5 * i)) :=
    fun i hi => by simp only [lane, Sched.Lin.eval, g i hi, named]; module
  have step : ∀ i < 53, named A B (part a i, part b i, part c i, part d i) =
      (32 : ℤ) • named A B (part a (i + 1), part b (i + 1), part c (i + 1), part d (i + 1)) + Sched.Lin.eval E (lane i) := fun i hi => by
    rw [l i hi, part_step a hi, part_step b hi, part_step c hi, part_step d hi]; simp only [named]; module
  have up := eval_above (E := E) (b := 32) (lane := lane) (S := fun i => named A B (part a i, part b i, part c i, part d i)) (m := 53)
    (fun i hi => step i (by omega)) (by rw [step _ (by omega), part_end ha, part_end hb, part_end hc, part_end hd]; simp [named])
  simp only [rels4, diffSum, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] at h
  simp only [halfForbid, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_singleton]
  refine ⟨fun i hi => ⟨pm_ne ⟨fun e => (h.1 i hi).1.1 ?_, fun e => (h.1 i hi).1.2 ?_⟩,
    pm_ne ⟨fun e => (h.1 i hi).2.1 ?_, fun e => (h.1 i hi).2.2 ?_⟩⟩,
    fun i hi => ⟨pm_ne ⟨fun e => (h.2 i hi).1.1 ?_, fun e => (h.2 i hi).1.2 ?_⟩, ?_⟩⟩
  iterate 4
    rw [← e]
    simp only [Sched.Lin.eval, g i hi, named, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    module
  iterate 2
    rw [← e, eval_scale, show 52 - i = 51 - i + 1 by omega, up _ _ (by omega), l i (by omega)]
    simp only [named, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    module
  rw [show 53 - i = 52 - i + 1 by omega, up _ _ (by omega)]
  exact (h.2 i hi).2

/-- STATUS: P-521, AVX-512F design, variable time: if the stages meet their relations and the steps pass `halfCheckOn`, then for numbers
`a, b, d < 2 ^ 265` and `c`, whose bits below 265 are signs, and finite points the result has `Z = 0` only if one of the relations `rels4` holds among the two points, `G` and `2 ^ 265 G`. -/
theorem half_exact {s : Ids} {code : Code} {R} (h : halfCheckOn s code = true) (he : code.extra = [])
    (hS : HalfStages s code R) {a b c d xa ya xb yb : P521.F} {o : List P521.F}
    (hab : Rel R code.steps code.res [a, b, c, d, xa, ya, xb, yb] o) (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265)
    (hd : d.val < 2 ^ 265) {A B : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb) (hz : o.getD 2 0 = 0) :
    ∃ r ∈ rels4 a.val b.val (c.val % 2 ^ 265) d.val, named A B r = 0 := by
  by_contra no
  simp only [halfCheckOn, P521Ifma512.arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h5⟩, h4⟩ := h
  obtain ⟨n1, n2, n3⟩ : s.pickA ≠ s.free ∧ s.pickB ≠ s.free ∧ s.look ≠ s.free := by simpa [eq_comm (a := s.free)] using h5
  let R' : Nat → List P521.F → List P521.F → Prop := fun id a b =>
    if id = s.free then a.headD 0 ≠ 0 else R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have down : ∀ {id a b}, id ≠ s.free → R' id a b → R id a b := fun n r => ((ite_eq_right n).mp r).1
  obtain ⟨v, hv, hs, ho⟩ := hab
  have hlen : o.length = 3 := by rw [ho, List.length_map, h3]
  have rel : Rel R' code.steps code.res [a, b, c, d, xa, ya, xb, yb] o := ⟨v, hv, fun f hf => (ite_eq_right (h1 f hf)).mpr
    ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩, ho⟩
  have snd := Spec.check_sound (x := joined a.val b.val (c.val % 2 ^ 265) d.val) (R := R') h4
    (laws (commonEntries P521 P521.G ++ halfEntries a.val b.val c.val d.val) rfl rfl rfl) fun y hy => by
    obtain rfl := hy rfl
    refine Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (((ite_eq_right (h2 e he)).mp r).2 e he rfl) (down (h2 e he) r),
      by simp [he]⟩ (List.forall_mem_append.2 ⟨halfRules_sound ha hb (fun a b l r => hS.pickA a b l (down n1 r))
      (fun a b l r => hS.pickB a b l (down n2 r)) (fun c d b r => hS.look c d b (down n3 r))
      fun a b r => (ite_eq_left rfl).mp r, List.forall_mem_singleton.2 ?_⟩) _ _
    exact twiceOn_sound
  have far := halfForbid_ne (c := c.val % 2 ^ 265) ha hb (Nat.mod_lt _ (by positivity)) hd (A := A) (B := B) fun r hr e => no ⟨r, hr, e⟩
  generalize hE : [A, B, P521.G] ++ halfSpec.looks.map
    (Look.val (joined a.val b.val (c.val % 2 ^ 265) d.val) [A, B, P521.G]) = E at far
  have eA : E.getD 0 0 = A := hE ▸ rfl
  have eB : E.getD 1 0 = B := hE ▸ rfl
  have eG : E.getD 2 0 = P521.G := hE ▸ rfl
  obtain ⟨g, hg, q⟩ := snd _ [] o [A, B, P521.G] _ rfl rfl hlen rfl (fun _ => rfl) rel
    (by
      rw [show halfOn.looks = halfSpec.looks from rfl, hE]
      exact List.forall_iff_forall_mem.1 ⟨(ZMod.natCast_zmod_val a).symm, (ZMod.natCast_zmod_val b).symm,
        (ZMod.natCast_zmod_val c).symm, (ZMod.natCast_zmod_val d).symm,
        ⟨xa, ya, by simpa only [eval_single, one_smul, eA] using hA, rfl, rfl⟩,
        ⟨xb, yb, by simpa only [eval_single, one_smul, eB] using hB, rfl, rfl⟩,
        ((eval_single ..).trans (one_smul ..)).trans eG⟩)
    (by
      rw [show halfOn.looks = halfSpec.looks from rfl, hE]
      exact List.forall_mem_append.2 ⟨List.forall_iff_forall_mem.1 ⟨by simpa only [eval_single, one_smul, eA] using hA.ne_zero,
        by simpa only [eval_single, one_smul, eB] using hB.ne_zero,
        show Sched.Lin.eval E [(1, 2)] ≠ 0 by simpa only [eval_single, one_smul, eG] using P521.G_ne_zero⟩, far⟩)
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨b0, b1, b2, rfl⟩ := List.length_eq_three.1 hlen
  obtain ⟨_, _, -, z, -⟩ : Rep.jac _ b0 b1 b2 := q _ (List.mem_singleton_self _)
  exact z hz

end NistP.Models.Vartime.P521Avx512f
