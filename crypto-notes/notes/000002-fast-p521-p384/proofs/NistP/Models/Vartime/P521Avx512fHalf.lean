import NistP.Models.Vartime.P521Avx512fHalfDefs
import NistP.Models.Vartime.P521Ifma512Half
/-!
# P-521, AVX-512F design: `[u]A + [w]B + [t]G` for public data

The statement begins after the recoding: its inputs are the numbers whose bits are the signs (`signed_odd` and `signed_long` relate
them to odd scalars).  The signs, which the method gives to the numbers, refused inputs and the mask `good` are outside it.  When `Z ≠ 0` is the subject of `P521Avx512fHalfExact`.
-/
set_option exponentiation.threshold 1000

namespace NistP.Models.Vartime.P521Avx512f
open NistP.Link NistP.Sched NistP.Arith.Net
open NistP.Models.P521Ifma512 (five odd16 E.number)
open NistP.Models.Vartime.P521Ifma512 (assume_sound five_val digits_sum)

/-- The four numbers whose bits are the signs, 300 bits apart. -/
def joined (a b c d : Nat) : Nat := a + 2 ^ 300 * (b + 2 ^ 300 * (c + 2 ^ 300 * d))

/-- `∑ ±2 ^ i`, `i < 265`, with the signs by the bits of `y`. -/
def signed (y : Nat) : ℤ := 2 * y - (2 ^ 265 - 1)

/-- An odd number `k` has the signs `⌊k / 2⌋ + 2 ^ 264`. -/
theorem signed_odd {k : ℤ} {y : Nat} (h : k % 2 = 1) (e : (y : ℤ) = k / 2 + 2 ^ 264) : signed y = k := by
  unfold signed; omega

/-- The same with 530 signs in two halves. -/
theorem signed_long {k : ℤ} {c d : Nat} (h : k % 2 = 1) (e : (c : ℤ) + 2 ^ 265 * d = k / 2 + 2 ^ 529) :
    signed c + 2 ^ 265 * signed d = k := by
  unfold signed; omega

def digit (y p : Nat) : ℤ := 2 * ((y >>> p % 32 : ℕ) : ℤ) - 31

theorem joined_bits {a b c : Nat} (d : Nat) (ha : a < 2 ^ 300) (hb : b < 2 ^ 300) (hc : c < 2 ^ 300) {i : Nat} (hi : i < 300) :
    (joined a b c d).testBit i = a.testBit i ∧ (joined a b c d).testBit (300 + i) = b.testBit i ∧
      (joined a b c d).testBit (600 + i) = c.testBit i ∧ (joined a b c d).testBit (900 + i) = d.testBit i := by
  have e : ∀ j, (joined a b c d).testBit j = if j < 300 then a.testBit j else if j - 300 < 300 then b.testBit (j - 300)
      else if j - 300 - 300 < 300 then c.testBit (j - 300 - 300) else d.testBit (j - 300 - 300 - 300) := fun j => by
    rw [joined, Nat.add_comm a, Nat.testBit_two_pow_mul_add _ ha, Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb,
      Nat.add_comm c, Nat.testBit_two_pow_mul_add _ hc]
  simp only [e]
  refine ⟨ite_eq_left hi, ?_, ?_, ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 600 + i - 300 - 300 = i by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 900 + i - 300 - 300 - 300 = i by omega]

theorem digit_congr {x y o p : Nat} (h : ∀ j < 5, x.testBit (o + (p + j)) = y.testBit (p + j)) : digit x (o + p) = digit y p := by
  unfold digit
  congr 3
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 5
  · rw [Nat.add_assoc, h j hj]
  · simp [hj]

theorem digit_bits (x p : Nat) : digit x p = 2 * (((x.testBit p).toNat + 2 * ((x.testBit (p + 1)).toNat + 2 * ((x.testBit (p + 2)).toNat +
    2 * ((x.testBit (p + 3)).toNat + 2 * (x.testBit (p + 4)).toNat))) : ℕ) : ℤ) - 31 := by
  unfold digit
  congr 3
  simp only [← Nat.testBit_shiftRight, show x.testBit p = (x >>> p).testBit 0 by simp]
  generalize x >>> p = y
  simp only [Nat.toNat_testBit]; omega

theorem lookG_val (x r i : Nat) {A : Type} [AddCommGroup A] (P : List A) :
    (lookG r i).val x P = (digit x (600 + 5 * i) + 2 ^ 265 * digit x (900 + 5 * i)) • P.getD r 0 := by
  have k : ∀ a b c d e a' b' c' d' e' : Bool, (if e' then 1 else -1) * tableG.entry (place e' [a, b, c, d, e, a', b', c', d']) =
      2 * ((a.toNat + 2 * (b.toNat + 2 * (c.toNat + 2 * (d.toNat + 2 * e.toNat))) : ℕ) : ℤ) - 31 + 2 ^ 265 *
      (2 * ((a'.toNat + 2 * (b'.toNat + 2 * (c'.toNat + 2 * (d'.toNat + 2 * e'.toNat))) : ℕ) : ℤ) - 31) := by decide +kernel
  rw [digit_bits, digit_bits, ← k, Look.val, ← place_eq, lookG, eval_single, one_smul,
    show 900 + 5 * i + 4 = 904 + 5 * i by omega]
  simp only [five, List.tail_cons, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sel.eval,
    Nat.add_zero]
  split <;> simp

theorem index_congr {x y : Nat} (s : Bool) : ∀ {l m : List Sel}, l.map (Sel.eval x) = m.map (Sel.eval y) →
    index x s l = index y s m := fun h => by rw [← place_eq, ← place_eq, h]

theorem places_lt : ∀ i ∈ places, i < 53 := by decide

theorem picks_congr {id o x y : Nat} (h : ∀ j < 300, x.testBit (o + j) = y.testBit j) (env : List P521.F) :
    (picks id o).result x env = (picks id 0).result y env := by
  have e : (picks id o).picks.flatMap ((picks id o).coords x env) = (picks id 0).picks.flatMap ((picks id 0).coords y env) := by
    simp only [picks, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi := places_lt i hi
    have b : ∀ j < 5, x.testBit (o + 5 * i + j) = y.testBit (0 + 5 * i + j) := fun j hj => by
      rw [Nat.add_assoc, h _ (by omega), Nat.zero_add]
    have t : ((five (o + 5 * i)).headD .one).eval x = ((five (0 + 5 * i)).headD .one).eval y := b 4 (by omega)
    have l : (five (o + 5 * i)).tail.map (Sel.eval x) = (five (0 + 5 * i)).tail.map (Sel.eval y) := by
      simp only [five, List.tail_cons, List.map_map]
      exact List.map_congr_left fun j hj => b j (by have := List.mem_range.1 hj; omega)
    simp only [Gather.coords, Gather.tab, t, index_congr _ l]
  simp only [Gather.result, e]
  rfl

/-- What the look-ups in the table of `G` give for the numbers `c, d`. -/
def Rows (c d : Nat) (b : List P521.F) : Prop :=
  ∃ h : List P521.F, h.length = 112 ∧ b = h.drop 6 ++ h.take 6 ∧ ∀ j i, places[j]? = some i →
    IsAff ((digit c (5 * i) + 2 ^ 265 * digit d (5 * i)) • P521.G) (h.getD (2 * j) 0) (h.getD (2 * j + 1) 0)

/-- The relations of the stages. -/
structure HalfStages (s : Ids) (code : Code) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  progs : ∀ e ∈ code.progs, ∀ a b, a.length = e.2.nIn → R e.1 a b → e.2.eval a = b
  pickA : ∀ a b, a.length = 33 → R s.pickA a b → b = (picks 60 0).result (a.headD 0).val a
  pickB : ∀ a b, a.length = 33 → R s.pickB a b → b = (picks 61 0).result (a.headD 0).val a
  look : ∀ c d b, R s.look [c, d] b → Rows c.val d.val b

theorem eval_rows {A : Type} [AddCommGroup A] (E : List A) : ∀ m : Nat,
    Sched.Lin.eval E ((List.range m).flatMap fun i => [((32 ^ i : ℤ), 3 + i), (32 ^ i, 56 + i), (32 ^ i, 109 + i)]) =
      ∑ i ∈ Finset.range m, (32 ^ i : ℤ) • (E.getD (3 + i) 0 + E.getD (56 + i) 0 + E.getD (109 + i) 0)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, eval_append, eval_rows E m, Finset.sum_range_succ]
    simp [Sched.Lin.eval, add_assoc]

theorem sum_digits {y : Nat} (h : y < 2 ^ 265) : ∑ i ∈ Finset.range 53, (32 : ℤ) ^ i * digit y (5 * i) = signed y := by
  have := digits_sum y 53
  rw [Nat.mod_eq_of_lt (by omega)] at this
  exact this.trans (by unfold signed; norm_num)

theorem half_value {a b c d : Nat} (ha : a < 2 ^ 265) (hb : b < 2 ^ 265) (hc : c < 2 ^ 265) (hd : d < 2 ^ 265)
    (A B G : P521.Point) :
    Sched.Lin.eval ([A, B, G] ++ halfSpec.looks.map (Look.val (joined a b c d) [A, B, G]))
      ((List.range 53).flatMap fun i => [(32 ^ i, 3 + i), (32 ^ i, 56 + i), (32 ^ i, 109 + i)]) =
      signed a • A + signed b • B + (signed c + 2 ^ 265 * signed d) • G := by
  have bits := fun i => joined_bits (a := a) (b := b) (c := c) d (by omega) (by omega) (by omega) (i := i)
  generalize joined a b c d = x at bits
  generalize hE : [A, B, G] ++ halfSpec.looks.map (Look.val x [A, B, G]) = E
  have r : ∀ i ∈ Finset.range 53, (32 ^ i : ℤ) • (E.getD (3 + i) 0 + E.getD (56 + i) 0 + E.getD (109 + i) 0) =
      (32 ^ i * digit a (5 * i)) • A + (32 ^ i * digit b (5 * i)) • B +
        (32 ^ i * digit c (5 * i) + 2 ^ 265 * (32 ^ i * digit d (5 * i))) • G := fun i hi => by
    have hi := Finset.mem_range.1 hi
    have g0 : E.getD (3 + i) 0 = (lookAt 0 i).val x [A, B, G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, Nat.add_comm 3, List.getElem?_append, hi]
    have g1 : E.getD (56 + i) 0 = (lookAt 1 i).val x [A, B, G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, show 56 + i = 53 + i + 3 by omega, List.getElem?_append, hi]
    have g2 : E.getD (109 + i) 0 = (lookG 2 i).val x [A, B, G] := by
      simp [← hE, halfSpec, List.getD_eq_getElem?_getD, show 109 + i = 53 + (53 + i) + 3 by omega, List.getElem?_append, hi]
    have d0 : digit x (300 * 0 + 5 * i) = digit a (5 * i) :=
      digit_congr fun j hj => by rw [Nat.mul_zero, Nat.zero_add]; exact (bits _ (by omega)).1
    have d1 : digit x (300 * 1 + 5 * i) = digit b (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.1
    have d2 : digit x (600 + 5 * i) = digit c (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.2.1
    have d3 : digit x (900 + 5 * i) = digit d (5 * i) := digit_congr fun j hj => (bits _ (by omega)).2.2.2
    rw [g0, g1, g2, lookG_val, lookAt, lookAt, five_val, five_val, ← digit, ← digit, d0, d1, d2, d3]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    module
  rw [eval_rows, Finset.sum_congr rfl r]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, sum_digits ha, sum_digits hb, sum_digits hc,
    sum_digits hd]

def halfEntries (a b c d : Nat) : List (Entry P521) :=
  [E.aff _, E.jacL _, E.plane _, E.planeEta _, E.jacX _, E.cond (E.jacL _), E.number _ 60 a, E.number _ 61 b,
    E.number _ 62 c, E.number _ 63 d]

theorem halfRules_sound {s : Ids} {R : Nat → List P521.F → List P521.F → Prop} {a b c d : P521.F}
    (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265)
    (pA : ∀ a b, a.length = 33 → R s.pickA a b → b = (picks 60 0).result (a.headD 0).val a)
    (pB : ∀ a b, a.length = 33 → R s.pickB a b → b = (picks 61 0).result (a.headD 0).val a)
    (pG : ∀ c d b, R s.look [c, d] b → Rows c.val d.val b) (hf : ∀ a b, R s.free a b → a.headD 0 ≠ 0) :
    ∀ r ∈ halfRules s, r.Sound (interp (commonEntries P521 P521.G ++ halfEntries a.val b.val c.val d.val))
      (joined a.val b.val (c.val % 2 ^ 265) d.val) R := by
  have bits := fun i => joined_bits (a := a.val) (b := b.val) (c := c.val % 2 ^ 265) d.val (by omega) (by omega) (by omega) (i := i)
  generalize joined a.val b.val (c.val % 2 ^ 265) d.val = x at bits
  refine List.forall_iff_forall_mem.1 ⟨Specs.plane_entry_with_scale.sound _ _ _, Specs.plane_dbl_with_scale.sound _ _ _,
    Specs.planeEta_plane.sound _ _ _, Specs.plane_four_multiples.sound _ _ _, Specs.jacN_nz.sound _ _ _,
    Specs.jacN_scale.sound _ _ _, Specs.slope_add.sound _ _ _, Specs.slope_add_sep.sound _ _ _,
    Specs.slope_add_sym.sound _ _ _, Specs.slope_sub.sound _ _ _, Specs.slope_sub_sep.sound _ _ _,
    Specs.slope_sub_sym.sound _ _ _, ?_, ?_, ?_, Spec.Sound.mono assume_sound hf, apart_sound,
    Specs.jacN_jacL.sound _ _ _, Specs.jacL_jacN.sound _ _ _, Specs.window_double_frame.sound _ _ _,
    Specs.window_double_even_frame.sound _ _ _, Specs.ladder_double_4m4s.sound _ _ _, twicePlus_sound, release_sound,
    P521Avx512f.values_sound, P521Avx512f.values_sound, liftTo_sound, equal_sound⟩
  · refine Gather.sound P521 _ _ (picks 60 0) (by decide +kernel) fun u f o Q hu hab hp => ?_
    have hl : u.length = 33 := hu
    obtain ⟨k, u, rfl, -⟩ := cons_of_len hu
    have e : k = (a.val : P521.F) := hp _ (List.mem_singleton_self _)
    rw [picks_congr (y := a.val) fun j hj => by rw [Nat.zero_add]; exact (bits j hj).1, Gather.result_append (G := picks _ 0) (by decide +kernel) (by decide +kernel) _ hl,
      pA _ _ hl hab, e, ZMod.natCast_zmod_val]; rfl
  · refine Gather.sound P521 _ _ (picks 61 300) (by decide +kernel) fun u f o Q hu hab hp => ?_
    have hl : u.length = 33 := hu
    obtain ⟨k, u, rfl, -⟩ := cons_of_len hu
    have e : k = (b.val : P521.F) := hp _ (List.mem_singleton_self _)
    rw [picks_congr (y := b.val) fun j hj => (bits j hj).2.1, Gather.result_append (G := picks _ 0) (by decide +kernel) (by decide +kernel) _ hl, pB _ _ hl hab, e,
      ZMod.natCast_zmod_val]; rfl
  · refine Stored.sound P521 _ _ _ P521.G fun u o Q hu hab hp => ?_
    obtain ⟨k, l, rfl⟩ := List.length_eq_two.1 hu
    obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 hp
    obtain rfl : k = c := (show k = (c.val : P521.F) from p0).trans (ZMod.natCast_zmod_val c)
    obtain rfl : l = d := (show l = (d.val : P521.F) from p1).trans (ZMod.natCast_zmod_val d)
    obtain ⟨h, hl, rfl, hh⟩ := pG _ _ _ hab
    refine ⟨h, hl, fun j w hw => ?_, ?_⟩
    · rw [storedG, List.getElem?_map, Option.map_eq_some_iff] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have := places_lt i (List.mem_of_getElem? hi)
      rw [lookG_val, digit_congr (y := k.val) fun j hj => (bits _ (by omega)).2.2.1.trans (by
          rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]),
        digit_congr (y := l.val) fun j hj => (bits _ (by omega)).2.2.2]
      exact hh j i hi
    · refine List.ext_getElem (by simp [storedG, laneOuts, hl]) fun i h1 h2 => ?_
      have hi : i < 112 := by simpa [hl] using h1
      simp only [storedG, laneOuts, List.getElem_map, List.getElem_zipIdx, List.getElem_range, linE, Expr.eval, List.getD_nil,
        List.getElem_append, List.length_drop, hl, List.getElem_drop, List.getElem_take]
      split
      · simp [List.getD_eq_getElem?_getD, show (i + 6) % 112 = 6 + i by omega, hl, show 6 + i < 112 by omega]
      · simp [List.getD_eq_getElem?_getD, show (i + 6) % 112 = i - 106 by omega, hl, show i - 106 < 112 by omega]

/-- STATUS: P-521, AVX-512F design, variable time: if the stages meet their relations and the steps pass `halfCheck`, then for numbers
`a, b, d < 2 ^ 265` and `c`, whose bits below 265 are signs, and finite points `A, B` the result has `Z = 0` or is the sum of the
multiples of `A, B, G` that the signs describe, in Jacobian coordinates. -/
theorem half_sound_mod {s : Ids} {code : Code} {R} (h : halfCheck s code = true) (he : code.extra = [])
    (hS : HalfStages s code R) {a b c d xa ya xb yb : P521.F} {o : List P521.F}
    (hab : Rel R code.steps code.res [a, b, c, d, xa, ya, xb, yb] o) (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265)
    (hd : d.val < 2 ^ 265) {A B : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb) (hz : o.getD 2 0 ≠ 0) :
    uncurry 3 (Rep.jac (signed a.val • A + signed b.val • B +
      (signed (c.val % 2 ^ 265) + 2 ^ 265 * signed d.val) • P521.G)) o := by
  simp only [halfCheck, P521Ifma512.arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h5⟩, h4⟩ := h
  obtain ⟨n1, n2, n3⟩ : s.pickA ≠ s.free ∧ s.pickB ≠ s.free ∧ s.look ≠ s.free := by simpa [eq_comm (a := s.free)] using h5
  let R' : Nat → List P521.F → List P521.F → Prop := fun id a b =>
    if id = s.free then a.headD 0 ≠ 0 else R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have down : ∀ {id a b}, id ≠ s.free → R' id a b → R id a b := fun n r => ((ite_eq_right n).mp r).1
  obtain ⟨v, hv, hs, ho⟩ := hab
  have hlen : o.length = 3 := by rw [ho, List.length_map, h3]
  have rel : Rel R' (halfSteps s code) code.res [a, b, c, d, xa, ya, xb, yb] o := by
    refine ⟨v, hv, List.forall_mem_append.2 ⟨fun f hf => (ite_eq_right (h1 f hf)).mpr
      ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩,
      List.forall_mem_singleton.2 ((ite_eq_left rfl).mpr ?_)⟩, ho⟩
    obtain ⟨r0, r1, r2, e⟩ := List.length_eq_three.1 h3
    rw [ho, e] at hz
    rw [e]; exact hz
  have snd := Spec.check_sound (x := joined a.val b.val (c.val % 2 ^ 265) d.val) (R := R') h4
    (laws (commonEntries P521 P521.G ++ halfEntries a.val b.val c.val d.val) rfl rfl rfl) fun y hy => by
    obtain rfl := hy rfl
    exact Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (((ite_eq_right (h2 e he)).mp r).2 e he rfl) (down (h2 e he) r),
      by simp [he]⟩ (halfRules_sound ha hb (fun a b l r => hS.pickA a b l (down n1 r))
      (fun a b l r => hS.pickB a b l (down n2 r)) (fun c d b r => hS.look c d b (down n3 r))
      fun a b r => (ite_eq_left rfl).mp r) _ _
  have val := half_value (c := c.val % 2 ^ 265) ha hb (Nat.mod_lt _ (by positivity)) hd A B P521.G
  generalize hE : [A, B, P521.G] ++ halfSpec.looks.map
    (Look.val (joined a.val b.val (c.val % 2 ^ 265) d.val) [A, B, P521.G]) = E at val
  have eA : E.getD 0 0 = A := hE ▸ rfl
  have eB : E.getD 1 0 = B := hE ▸ rfl
  have eG : E.getD 2 0 = P521.G := hE ▸ rfl
  obtain ⟨g, hg, q⟩ := snd _ [] o [A, B, P521.G] _ rfl rfl hlen rfl (fun _ => rfl) rel
    (by
      rw [hE]
      exact List.forall_iff_forall_mem.1 ⟨(ZMod.natCast_zmod_val a).symm, (ZMod.natCast_zmod_val b).symm,
        (ZMod.natCast_zmod_val c).symm, (ZMod.natCast_zmod_val d).symm,
        ⟨xa, ya, by simpa only [eval_single, one_smul, eA] using hA, rfl, rfl⟩,
        ⟨xb, yb, by simpa only [eval_single, one_smul, eB] using hB, rfl, rfl⟩,
        ((eval_single ..).trans (one_smul ..)).trans eG⟩)
    (by
      rw [hE]
      exact List.forall_iff_forall_mem.1 ⟨by simpa only [eval_single, one_smul, eA] using hA.ne_zero,
        by simpa only [eval_single, one_smul, eB] using hB.ne_zero,
        show Sched.Lin.eval E [(1, 2)] ≠ 0 by simpa only [eval_single, one_smul, eG] using P521.G_ne_zero⟩)
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨b0, b1, b2, rfl⟩ := List.length_eq_three.1 hlen
  rw [hE] at q
  rw [← val]
  exact q _ (List.mem_singleton_self _)

/-- The same for `c < 2 ^ 265`. -/
theorem half_sound {s : Ids} {code : Code} {R} (h : halfCheck s code = true) (he : code.extra = [])
    (hS : HalfStages s code R) {a b c d xa ya xb yb : P521.F} {o : List P521.F}
    (hab : Rel R code.steps code.res [a, b, c, d, xa, ya, xb, yb] o) (ha : a.val < 2 ^ 265) (hb : b.val < 2 ^ 265)
    (hc : c.val < 2 ^ 265) (hd : d.val < 2 ^ 265) {A B : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb)
    (hz : o.getD 2 0 ≠ 0) :
    uncurry 3 (Rep.jac (signed a.val • A + signed b.val • B + (signed c.val + 2 ^ 265 * signed d.val) • P521.G)) o := by
  have := half_sound_mod h he hS hab ha hb hd hA hB hz
  rwa [Nat.mod_eq_of_lt hc] at this

end NistP.Models.Vartime.P521Avx512f
