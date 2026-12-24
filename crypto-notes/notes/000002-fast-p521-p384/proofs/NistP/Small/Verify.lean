import NistP.Small.End
/-! # The programs of verification, and the cases that curve.c tells apart -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree)
set_option exponentiation.threshold 600
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

theorem fine_status : f (S) "status" [all (S)] = [0] := by rw [all_real, status_real, if_neg (by decide)]

/-- The halves of e/σ and r/σ. -/
def Halves (C : Curve) (e r σ k₁ k₂ : ℕ) : Prop := k₁ < C.n ∧ k₂ < C.n ∧ k₂ ≠ 0 ∧ 2 * (k₁ : C.S) = e * (σ : C.S)⁻¹ ∧ 2 * (k₂ : C.S) = r * (σ : C.S)⁻¹

variable (k : K.Of C R)
include k

/-- STATUS: for r and σ in range, SCALARS gives r and the halves of e/σ and r/σ. -/
theorem scalars_real {a b : Bytes} {e : ℕ} (e0 : ι 0 = values a) (e1 : ι 1 = values b) (e2 : ι 12 = [e]) (la : a.length = C.bytes) (lb : b.length = C.bytes)
    (he : e < 2 * C.n) (a0 : 0 < beNat a) (a1 : beNat a < C.n) (b0 : 0 < beNat b) (b1 : beNat b < C.n) :
    ∃ k₁ k₂, Halves C e (beNat a) (beNat b) k₁ k₂ ∧ (scalars (S) K).Holds (D) [[0], [beNat a], [k₂], [k₁], [0], [1]] := by
  have hR := k.ne
  have o : ones ≠ 0 := by decide
  have s0 := (Curve.natCast_S_ne_zero_iff b1).2 b0
  have r0 := (Curve.natCast_S_ne_zero_iff a1).2 a0
  simp only [scalars, load_real e0 (la.trans k.size.symm), load_real e1 (lb.trans k.size.symm), num_real, all_real, check_real, wmul_real, k.n, a0, a1, b0, b1, and_self, if_true,
    reduce_real, inp_real, e2, invn_real, status_real, if_neg o, get_real]
  set w := (R / 2 / (beNat b : C.S)).val with hw
  have w2 : 2 * (w : C.S) * beNat b = R := by rw [hw, ZMod.natCast_zmod_val]; field_simp [two_S]
  have q (x a : C.S) (e : x * R = a * w) : 2 * x = a * (beNat b : C.S)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ s0]; apply mul_right_cancel₀ hR; linear_combination 2 * (beNat b : C.S) * e + a * w2
  have q2 := q _ _ ((mont hR w (beNat a)).trans (mul_comm ..))
  have q1 := q _ e ((mont hR (e % C.n : ℕ) w).trans (by rw [ZMod.natCast_mod]))
  refine ⟨_, _, ⟨ZMod.val_lt _, ZMod.val_lt _, fun z => ?_, q1, q2⟩, ?_, ?_⟩
  · rw [z, Nat.cast_zero, mul_zero] at q2; exact mul_ne_zero r0 (inv_ne_zero s0) q2.symm
  · simp only [List.forall_mem_append]
    exact ⟨by simp [pre_mul, pre_reduce, pre_inverse, pre_status, a1, b1, he, hw, ZMod.val_lt, Nat.mod_lt _ C.n_prime.pos], opening_real⟩
  · haveI := Fact.mk C.p_prime.one_lt
    simp [ops_real, ops, ringOps, ZMod.val_one]

omit k in
/-- The digits that pick reads, for the number u. -/
def digitsOf (C : Curve) (s : Shape) (u : ℕ) : List ℕ := (List.range (s.count * s.columns)).map fun j => s.mark (u + s.ahead C.n) (j / s.columns) (j % s.columns)
omit k in
/-- The inputs from 1000 on are the points l, all x and then all 2y. -/
def Picked (ι : ℕ → List ℕ) (l : List (C.F × C.F)) : Prop := ∀ j (h : j < l.length), ι (1000 + j) = [l[j].1.val] ∧ ι (1000 + (l.length + j)) = [l[j].2.val]
omit k in
/-- What pick gives for the digits of u, and with two sides of u' behind them. -/
def rowsFor (C : Curve) (s : Shape) (sides : ℕ) (t t' : List (List (C.F × C.F))) (u u' : ℕ) : List (C.F × C.F) := (ops C).rows s sides t t' (u + s.ahead C.n) (u' + s.ahead C.n)
omit k in
/-- X and F² of the point A, unless F is zero. -/
def Decides (A : C.Point) (X ZZ : C.F) : Prop := ZZ ≠ 0 → ∃ x y, IsAff A x y ∧ X = x * ZZ

omit k in
/-- A sum of two combs from the top column has no start: the first number is not lowered for it, and its digit is left out. -/
def Consts.lift (K : Consts) : ℕ := if K.top then 2 ^ (K.shape 0).columns else 0
omit k in
def Consts.last (K : Consts) : List ℕ := if K.top then [] else [0]
omit k in
/-- X and F² are those of the sum of Check/Rows.  SmallBase/Math/Rows says when F is zero. -/
def Summed (C : Curve) (K : Consts) (t t' : List (List (C.F × C.F))) (k₁ k₂ : ℕ) (X ZZ : C.F) : Prop :=
  let s := K.shape 0
  let ps := rowsFor C s 2 t t' (k₁ + K.lift) (k₂ + 2 ^ s.columns)
  let v := if K.top then (ops C).topSum s.columns ps else (ops C).rowsSum s.columns (startOf s t) ps
  X = v.1.1 ∧ ZZ = v.2.1
omit k in
def quarter (C : Curve) (a : ℕ) : ℕ := ((a : C.S) / 4).val
omit k in
def Merged (C : Curve) (K : Consts) (Q : C.Point) (t : List (List (C.F × C.F))) (k₁ k₂ : ℕ) (X ZZ : C.F) : Prop :=
  let s := K.shape 0
  ∃ F t', F ≠ 0 ∧ Begun F (K.shape 2) Q t' ∧
    let ps := rowsFor C s 1 t t (k₁ + 2 ^ s.columns) (k₁ + 2 ^ s.columns)
    let v := if K.windows = 0 then (ops C).bothSum s.columns ps (startOf (K.shape 2) t') (F ^ 2, F ^ 3) (rowsFor C (K.shape 2) 1 t' t' k₂ k₂)
      else (ops C).bothWindows s.columns ps (F ^ 2, F ^ 3) (windows C (K.windows - 1) t' (quarter C k₂ + offsetOf C (K.windows - 1)))
    X = v.1.1 ∧ ZZ = v.2.1

theorem offset_real {u : ℕ} (hu : u < C.n) : (u + K.offset 0) % 2 ^ 576 = u + (K.shape 0).ahead C.n := by
  obtain ⟨-, b, c⟩ := k.fits 0 (by decide)
  rw [Nat.mod_eq_of_lt (by omega), b]
theorem bare_real {u : ℕ} (hu : u < C.n) : (u + K.bare) % 2 ^ 576 = u + 2 ^ (K.shape 0).columns + (K.shape 0).ahead C.n := by
  obtain ⟨-, -, -, b, c⟩ := k.both
  rw [Nat.mod_eq_of_lt (by omega), b, (k.fits 0 (by decide)).2.1]; omega
theorem digits_real {h u o v : ℕ} (e : ι h = [u]) (hu : (u + o) % 2 ^ 576 = v + (K.shape 0).ahead C.n) : digits (S) K h o = (digitsOf C (K.shape 0) v).map ([·]) := by
  have f := (k.fits 0 (by decide)).1.1
  simp only [digits, digitsOf, List.map_map, inp_real, e, num_real, add_real, hu, digit_real f.toRoom (Nat.mod_lt _ f.columns), Function.comp_def]

omit k in
theorem given_real {sides t t' u u'} (h : Picked ι (rowsFor C (K.shape 0) sides t t' u u')) : given (S) K sides = rowsFor C (K.shape 0) sides t t' u u' := by
  have l : (rowsFor C (K.shape 0) sides t t' u u').length = sides * (K.shape 0).count * (K.shape 0).columns := by simp [rowsFor, Ops.rows]
  refine List.ext_getElem (by simp [given, l]) fun j _ hj => ?_
  simp only [given, List.getElem_map, List.getElem_range, inp_real, ← l, h j hj, cast_real, ZMod.natCast_zmod_val]

omit rt in
omit k in
theorem Decides.of {A : C.Point} {E : C.F} {r} (h : E ≠ 0 → Over E A r) : Decides A r.1 (E ^ 2) := fun z => by
  obtain ⟨x, y, i, rfl⟩ := h fun c => z (by simp [c])
  exact ⟨x, y, i, rfl⟩

/-- STATUS: PREPARED gives the digits of both half scalars. -/
theorem prepared_real {k₁ k₂ : ℕ} (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) :
    (prepared (S) K).Holds (D) ([0] :: (digitsOf C (K.shape 0) (k₁ + K.lift) ++ digitsOf C (K.shape 0) (k₂ + 2 ^ (K.shape 0).columns) ++ K.last).map ([·])) :=
  ⟨fine_real, by cases e : K.top <;> simp [e, Consts.lift, Consts.last, fine_status, digits_real k e1 (offset_real k h₁), digits_real k e1 (bare_real k h₁), digits_real k e2 (bare_real k h₂), nought_real]⟩

/-- STATUS: on the points that pick gives, PREPARED_SUM gives X and F² of [2 k₁] P + [2 k₂] Q, unless F is zero. -/
theorem preparedSum_real {P Q : C.Point} {t t'} (ht : Begun 1 (K.shape 0) P t) (ht' : Scaled 1 (K.shape 0) Q t') {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n)
    (h : Picked ι (rowsFor C (K.shape 0) 2 t t' (k₁ + K.lift) (k₂ + 2 ^ (K.shape 0).columns))) (hs : K.top = false → Paired ι 30 (startOf (K.shape 0) t)) :
    ∃ X ZZ : C.F, (preparedSum (S) K).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) X ZZ ∧ Summed C K t t' k₁ k₂ X ZZ := by
  obtain ⟨f, a⟩ := (k.fits 0 (by decide)).1
  cases c : K.top
  swap
  · obtain ⟨E, r, e, o⟩ := rows_publicTop f a ht.1 ht' h₁ h₂
    refine ⟨_, _, ⟨fine_real, ?_⟩, .of o, by simp only [Summed, rowsFor, Consts.lift, c, if_true, e, and_self]⟩
    simp only [fine_status, given_real h, Consts.lift, c, if_true, ops_real, rowsFor, e, get_real]
  obtain ⟨E, r, e, o⟩ := rows_public f a ht ht' h₁ h₂
  refine ⟨_, _, ⟨fine_real, ?_⟩, .of o, by simp only [Summed, rowsFor, Consts.lift, c, Bool.false_eq_true, if_false, add_zero, e, and_self]⟩
  simp only [fine_status, given_real h, Consts.lift, c, Bool.false_eq_true, if_false, add_zero, pair_real (hs c), ops_real, rowsFor, e, get_real]

/-- STATUS: for k₂ ≠ 0, ONCE_KEY gives [2 k₂] Q at a scale that is not zero. -/
theorem onceKey_real {Q : C.Point} (hQ : Q ≠ 0) (hc : HasComb K 2 ι Q) {k₂ : ℕ} (e : ι 11 = [k₂]) (h₂ : k₂ < C.n) (h0 : k₂ ≠ 0) :
    ∃ (E : C.F) (r : C.F × C.F), E ≠ 0 ∧ Over E ((2 * k₂ : C.S) • Q) r ∧
      (onceKey (S) K).Holds (D) [[0], [r.1.val], [r.2.val], [(E ^ 2).val], [(E ^ 3).val]] := by
  obtain ⟨n, E, r, E0, es, o⟩ := sum_real k (i := 2) (by simp) hQ hc h₂ h0
  refine ⟨E, r, E0, o, ?_⟩
  simp only [onceKey, inp_real, e, es, fine_status, get_real]
  exact ⟨List.forall_mem_append.2 ⟨fine_real, n⟩, rfl⟩

/-- STATUS: ONCE_G gives the digits of u. -/
theorem onceDigits_real {u : ℕ} (e : ι 12 = [u]) (h₁ : u < C.n) : (onceDigits (S) K).Holds (D) ([0] :: (digitsOf C (K.shape 0) u ++ [0]).map ([·])) :=
  ⟨fine_real, by simp [fine_status, digits_real k e (offset_real k h₁), nought_real]⟩

/-- STATUS: ONCE_G_SUM adds [2 k₁] G to the point A that ONCE_KEY left, or tells whether they are equal or opposite. -/
theorem onceG_real {t} (ht : Begun 1 (K.shape 0) C.G t) {k₁ : ℕ} (e : Picked ι (rowsFor C (K.shape 0) 1 t t k₁ k₁)) (hs : Paired ι 30 (startOf (K.shape 0) t)) (h₁ : k₁ < C.n) (h0 : k₁ ≠ 0)
    {A : C.Point} {E : C.F} {r : C.F × C.F} (E0 : E ≠ 0) (o : Over E A r) (i0 : Paired ι 20 r) (i2 : Paired ι 22 (E ^ 2, E ^ 3)) :
    let B := (2 * k₁ : C.S) • C.G
    ∃ u X ZZ : C.F, (onceG (S) K).Holds (D) [[0], [u.val], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides (A + B) X ZZ ∧ (ZZ = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0)) := by
  intro B
  obtain ⟨f, a⟩ := (k.fits 0 (by decide)).1
  obtain ⟨G, g, G0, es, ob⟩ := rows_secret f a C.G_ne_zero one_ne_zero ht h₁ h0
  rw [one_mul] at ob
  simp only [onceG, given_real e, pair_real hs, pair_real i0, pair_real i2, ops_real, rowsFor, es, get_real]
  have ok : Expect.f (S) "check" [all (S), [((ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)).1.val], (S).num K.p] = all (S) := congrArg ([·]) (if_pos
    ⟨Nat.pos_of_ne_zero fun z => mul_ne_zero (pow_ne_zero 2 E0) (pow_ne_zero 2 G0) ((ZMod.val_eq_zero _).1 z), (ZMod.val_lt _).trans_eq k.p.symm⟩)
  rw [ok, fine_status]
  refine ⟨_, _, _, ⟨fine_real, rfl⟩, ?_⟩
  have pa : Over (E * G) A ((ops C).raise r (G ^ 2, G ^ 3)) := o.raise
  have pb : Over (E * G) B ((ops C).raise g (E ^ 2, E ^ 3)) := mul_comm G E ▸ ob.raise
  generalize (ops C).raise r _ = a at pa
  generalize (ops C).raise g _ = b at pb
  obtain ⟨ez, l, H⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := [(a, b)]) (by simp) [(ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)]
  obtain ⟨f1, f2⟩ := H _ _ _ (mul_ne_zero E0 G0) (holds_one.2 pa) (holds_one.2 pb)
  generalize (ringOps C.F).adds _ _ _ = T at ez l f1 f2
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 l
  have zz : (head (S) T.2.1).1 = (E * G * T.2.2) ^ 2 := by rw [ez]; simp only [head, List.map_cons, List.headD_cons, Ops.raise, ops, ringOps]; ring
  rw [zz, ev]
  refine ⟨.of fun z => by simpa [ev, head] using (f2 (right_ne_zero_of_mul z)).2 0 (by simp [ev]), fun z => ?_⟩
  have : ¬ Fine A B := fun c => f1.2 (fun _ _ => c) (by simpa [E0, G0] using z)
  obtain ⟨x, y, ia, rfl⟩ := pa
  obtain ⟨x', y', ib, rfl⟩ := pb
  rw [Fine, not_and_or, not_not, not_not, sub_eq_zero] at this
  have df : (ops C).sub (2 * y' * (E * G) ^ 3) (2 * y * (E * G) ^ 3) = 0 ↔ y' = y := by
    simp [ops, ringOps, sub_eq_zero, E0, G0, two_ne]
  simp only [Ne, df]
  refine ⟨fun c => this.elim id fun z => ?_, fun c => this.resolve_left fun z => c ((z ▸ ia).unique ib).2.symm⟩
  have := ((eq_neg_of_add_eq_zero_left z ▸ ia).unique ib.neg).1
  exact ia.point_eq (this ▸ c ▸ ib)

theorem halve_real (a : ℕ) : halve (S) K [a] = [((a : C.S) / 2).val] := by
  rw [halve, num_real, wmul_real, ← k.half.2, mul_div_mul_right _ _ fun z => k.ne (by rw [← k.half.2, z, mul_zero])]

/-- STATUS: ONCE_BOTH gives the digits of k₁, for a sum without the start, and by windows a quarter of k₂. -/
theorem bothDigits_real {k₁ k₂ : ℕ} (e : ι 12 = [k₁]) (h₁ : k₁ < C.n) (e' : K.windows ≠ 0 → ι 11 = [k₂]) (h₂ : k₂ < C.n) :
    (bothDigits (S) K).Holds (D) ([0] :: (digitsOf C (K.shape 0) (k₁ + 2 ^ (K.shape 0).columns) ++ [0] ++ if K.windows = 0 then [] else [quarter C k₂]).map ([·])) := by
  have sm := k.small
  by_cases w : K.windows = 0
  · exact ⟨by simpa [w] using fine_real, by simp [w, fine_status, digits_real k e (bare_real k h₁), nought_real]⟩
  simp only [bothDigits, if_neg w, inp_real, e' w, num_real, add_real, add_zero, Nat.mod_eq_of_lt (show k₂ < 2 ^ 576 by omega), halve_real k, ZMod.natCast_zmod_val, div_div, show (2 * 2 : C.S) = 4 by norm_num]
  refine ⟨List.forall_mem_append.2 ⟨fine_real, ?_⟩, ?_⟩ <;> simp [fine_status, digits_real k e (bare_real k h₁), nought_real, quarter, pre_mul, k.n, k.half.1, h₂, ZMod.val_lt]

/-- STATUS: ONCE_BOTH_SUM gives X and F² of [2 k₁] P + [2 k₂] Q, unless F is zero. -/
theorem bothSum_real {P Q : C.Point} {t} (ht : Scaled 1 (K.shape 0) P t) (hc : HasComb K 2 ι Q) {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) (e : if K.windows = 0 then ι 11 = [k₂] else ι 13 = [quarter C k₂])
    (h : Picked ι (rowsFor C (K.shape 0) 1 t t (k₁ + 2 ^ (K.shape 0).columns) (k₁ + 2 ^ (K.shape 0).columns))) :
    ∃ X ZZ : C.F, (bothSum (S) K).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) X ZZ ∧ Merged C K Q t k₁ k₂ X ZZ := by
  obtain ⟨F, t', hF, ht', sc⟩ := hc
  rw [if_pos rfl] at sc
  obtain ⟨f, a⟩ := (k.fits 0 (by decide)).1
  split at e <;> rename_i w; swap
  · obtain ⟨s6, rm, wd, c8, -⟩ := k.wide w
    have lq : quarter C k₂ < C.n := ZMod.val_lt _
    have hQ : Q ≠ 0 := by obtain ⟨_, _, i, -⟩ := ht'.start; exact fun z => i.ne_zero (by rw [z, nsmul_zero])
    obtain ⟨E, r, es, o⟩ := windows_both f a k.both.1 c8 rm wd hQ hF ht (s6 ▸ ht'.1) h₁ lq
    obtain ⟨p1, p2⟩ := windows_real k w ht'.1 sc.1 lq
    rw [quarter, ZMod.natCast_zmod_val, mul_div_cancel₀ _ (by rw [show (4 : C.S) = 2 * 2 by norm_num]; exact mul_ne_zero two_S two_S)] at o
    refine ⟨_, _, ?_, .of o, F, t', hF, ht', by simp only [rowsFor, if_neg w, es, and_self]⟩
    simp only [bothSum, looked, starts, true_or, if_true, if_neg w, List.append_nil, inp_real, e, fine_status, given_real h, pair_real sc.2.1, p1, ops_real, rowsFor, es, get_real]
    exact ⟨List.forall_mem_append.2 ⟨fine_real, p2⟩, rfl⟩
  obtain ⟨f', a'⟩ := (k.fits 2 (by decide)).1
  obtain ⟨E, r, es, o⟩ := rows_both f a f' a' k.both.1 k.both.2.1 (k.both.2.2.1 w) hF ht ht' h₁ h₂
  obtain ⟨p1, p2⟩ := picks_real (R := R) (fun _ => w) f' ht'.1 sc.1 le_rfl (k₂ + (K.shape 2).ahead C.n)
  refine ⟨_, _, ?_, .of o, F, t', hF, ht', by simp only [rowsFor, if_pos w, es, and_self]⟩
  simp only [bothSum, looked, starts, true_or, if_true, if_pos w, List.append_nil, inp_real, e, signs_real k (show 2 < 4 by decide) (fun _ => w) k.joins.2 (show k₂ < 2 * C.n by omega), fine_status, given_real h,
    pair_real sc.2.1, pair_real sc.2.2, p1, ops_real, rowsFor, es, get_real]
  exact ⟨List.forall_mem_append.2 ⟨fine_real, p2⟩, rfl⟩

omit k in
/-- STATUS: COMPARE gives X − r·F² and F². -/
theorem compare_real {r : ℕ} {X ZZ : C.F} (e : ι 10 = [r]) (h : r < C.p) (i0 : ι 20 = [X.val]) (i2 : ι 22 = [ZZ.val]) :
    (compare (S)).Holds (D) [[0], [(X - r * ZZ).val], [ZZ.val]] := by
  simp only [Expect.compare, inp_real, e, i0, i2, cast_real, set_real, ZMod.natCast_zmod_val, fine_status, get_real]
  exact ⟨List.forall_mem_cons.2 ⟨h, fine_real⟩, rfl⟩

omit k

/-- The verdict of the function compare. -/
def Matches (C : Curve) (r : ℕ) (X ZZ : C.F) : Prop := X - r * ZZ = 0 ∨ r + C.n < C.p ∧ X - (r + C.n : ℕ) * ZZ = 0

section
variable {Q : C.Point} {e r σ k₁ k₂ : ℕ} (hr0 : 0 < r) (hr : r < C.n) (hσ0 : 0 < σ) (hσ : σ < C.n) (h : Halves C e r σ k₁ k₂)
include hr0 hr hσ0 hσ h

omit rt in
/-- STATUS: if F² is not zero, the signature is valid exactly if compare finds a match. -/
theorem matches_iff {X ZZ : C.F} (i : Decides ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) X ZZ) (hz : ZZ ≠ 0) : C.EcdsaValid Q e r σ ↔ Matches C r X ZZ := by
  obtain ⟨x, y, i, ex⟩ := i hz
  rw [h.2.2.2.1, h.2.2.2.2] at i
  have cand {t : ℕ} (ht : t < C.p) : X - t * ZZ = 0 ↔ x.val = t := by
    rw [ex, sub_eq_zero, mul_left_inj' hz]
    exact ⟨fun h => by rw [h, ZMod.val_cast_of_lt ht], fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
  rw [Curve.EcdsaValid, Curve.xModN_iff_of_isAff i hr, Curve.mod_n_eq_iff (ZMod.val_lt x) hr, Matches, cand (hr.trans C.n_lt_p),
    and_iff_right ((Curve.natCast_S_ne_zero_iff hr).2 hr0), and_iff_right ((Curve.natCast_S_ne_zero_iff hσ).2 hσ0)]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => (cand h.1).1 h.2⟩
  have hl : r + C.n < C.p := h ▸ ZMod.val_lt x
  exact ⟨hl, (cand hl).2 h⟩

omit rt in
/-- STATUS: the four cases where verify takes the multiples apart: no multiple of G; a sum; opposite points; equal points, where the half scalar is doubled. -/
theorem once_decides :
    let A := (2 * k₂ : C.S) • Q
    let B := (2 * k₁ : C.S) • C.G
    (k₁ = 0 → ∀ E v, E ≠ 0 → Over E A v → (C.EcdsaValid Q e r σ ↔ Matches C r v.1 (E ^ 2))) ∧
    (∀ X ZZ, Decides (A + B) X ZZ → ZZ ≠ 0 → (C.EcdsaValid Q e r σ ↔ Matches C r X ZZ)) ∧
    (A + B = 0 → ¬ C.EcdsaValid Q e r σ) ∧
    (A = B → (k₂ + k₂) % C.n ≠ 0 ∧ ∀ E v, E ≠ 0 → Over E ((2 * ((k₂ + k₂) % C.n : ℕ) : C.S) • Q) v → (C.EcdsaValid Q e r σ ↔ Matches C r v.1 (E ^ 2))) := by
  intro A B
  have s : A + B = (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q := add_comm ..
  refine ⟨fun z E v E0 o => matches_iff hr0 hr hσ0 hσ h (.of fun _ => by simpa [z] using o) (pow_ne_zero _ E0),
    fun X ZZ i => matches_iff hr0 hr hσ0 hσ h (s ▸ i), fun z v => ?_, fun z => ⟨fun c => ?_, fun E v E0 o => ?_⟩⟩
  · have := v.2.2.ne_zero
    rw [← h.2.2.2.1, ← h.2.2.2.2] at this
    exact this (s ▸ z)
  · have : (2 : C.S) * k₂ = 0 := by rw [two_mul, ← Nat.cast_add, ← ZMod.natCast_mod, c, Nat.cast_zero]
    exact mul_ne_zero two_S ((Curve.natCast_S_ne_zero_iff h.2.1).2 (Nat.pos_of_ne_zero h.2.2.1)) this
  · refine matches_iff hr0 hr hσ0 hσ h (.of fun _ => ?_) (pow_ne_zero _ E0)
    rw [← s, ← z]
    convert o using 1
    rw [ZMod.natCast_mod, Nat.cast_add, mul_add, add_smul]
end

end NistP.Small
