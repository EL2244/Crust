import RoomLocal.Tables.Proof.Masses
import RoomLocal.Tables.Proof.Envelopes
import RoomLocal.Tables.Proof.Interpolate
/-! # The smoothed deviation between the edges, from second differences -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open AllLive.Witness (smoothM_mem)
variable {b : Base} {R : ℕ}

/-- The bound on one part of a cell, with `a` parts after it and `c` before it. -/
def partVal (n up dn h1 h2 l1 l2 a c : ℕ) : ℕ :=
  max (max ((a + 1) * h1 + c * h2) (a * h1 + (c + 1) * h2) / n + up - S) (S + dn - min ((a + 1) * l1 + c * l2) (a * l1 + (c + 1) * l2) / n)
theorem div_eq' (x y : ℕ) : Nat.div x y = x / y := rfl
theorem parts_succ (n up dn h1 h2 l1 l2 : ℕ) (rest : List ℕ) (t hi lo : ℕ) : parts n up dn h1 h2 l1 l2 rest (t + 1) hi lo =
    force (Nat.sub (Nat.add hi h2) h1) fun hi' => force (Nat.sub (Nat.add lo l2) l1) fun lo' =>
      force (maxN (Nat.sub (Nat.add (Nat.div (maxN hi hi') n) up) S) (Nat.sub (Nat.add S dn) (Nat.div (minN lo lo') n))) fun u =>
        u :: parts n up dn h1 h2 l1 l2 rest t hi' lo' := rfl
theorem parts_eq (n up dn h1 h2 l1 l2 : ℕ) (rest : List ℕ) (t c : ℕ) : parts n up dn h1 h2 l1 l2 rest t (t * h1 + c * h2) (t * l1 + c * l2) =
    (List.range t).map (fun i => partVal n up dn h1 h2 l1 l2 (t - 1 - i) (c + i)) ++ rest := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have e (x y : ℕ) : (t + 1) * x + c * y + y - x = t * x + (c + 1) * y := by
      rw [show (t + 1) * x + c * y + y = t * x + (c + 1) * y + x by ring, Nat.add_sub_cancel]
    simp only [parts_succ, force_eq, Nat.add_eq, Nat.sub_eq, div_eq', e, ih, maxN_eq, minN_eq]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, partVal, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
    refine congrArg (fun x => _ :: (x ++ rest)) (List.map_congr_left fun i _ => ?_)
    rw [Function.comp, show t - i.succ = t - 1 - i by omega, show c + i.succ = c + 1 + i by omega]
theorem cellsOf_cons (n : ℕ) (w : Edge) (l : List Edge) (x y z : Edge) : cellsOf n (w :: l) x y z = (List.range n).map (fun i => partVal n
    (max (2 * y.hi + w.err - (x.lo + z.lo)) (2 * z.hi + w.err - (y.lo + w.lo)) / 8 + 2)
    (max (x.hi + z.hi + w.err - 2 * y.lo) (y.hi + w.hi + w.err - 2 * z.lo) / 8 + 1) y.hi z.hi y.lo z.lo (n - 1 - i) i) ++ cellsOf n l y z w := by
  have e : cellsOf n (w :: l) x y z = force (Nat.add (Nat.div (maxN (Nat.sub (Nat.add (Nat.mul 2 y.hi) w.err) (Nat.add x.lo z.lo))
      (Nat.sub (Nat.add (Nat.mul 2 z.hi) w.err) (Nat.add y.lo w.lo))) 8) 2) fun up =>
    force (Nat.add (Nat.div (maxN (Nat.sub (Nat.add (Nat.add x.hi z.hi) w.err) (Nat.mul 2 y.lo))
      (Nat.sub (Nat.add (Nat.add y.hi w.hi) w.err) (Nat.mul 2 z.lo))) 8) 1) fun dn =>
    force (Nat.mul y.hi n) fun hi => force (Nat.mul y.lo n) fun lo => parts n up dn y.hi z.hi y.lo z.lo (cellsOf n l y z w) n hi lo := rfl
  simp only [e, force_eq, maxN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, div_eq']
  have := parts_eq n (max (2 * y.hi + w.err - (x.lo + z.lo)) (2 * z.hi + w.err - (y.lo + w.lo)) / 8 + 2)
    (max (x.hi + z.hi + w.err - 2 * y.lo) (y.hi + w.hi + w.err - 2 * z.lo) / 8 + 1) y.hi z.hi y.lo z.lo (cellsOf n l y z w) n 0
  simp only [zero_mul, add_zero, zero_add, mul_comm n] at this
  exact this
section
variable {f f1 f2 f3 f4 : ℝ → ℝ} {h : ℝ}
/-- The edge encloses the value at `a`, and its third number bounds the term of the fourth derivative up to `a`. -/
def Edge.At (e : Edge) (f f4 : ℝ → ℝ) (h a : ℝ) : Prop := e.lo ≤ f a ∧ f a ≤ e.hi ∧ ∀ u ≤ a, |f4 u| * (h ^ 4 * (5 / 24)) ≤ e.err
theorem lt_div_add (x : ℕ) {n : ℕ} (hn : 0 < n) : (x : ℝ) / n ≤ (x / n : ℕ) + 1 := by
  have := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_div_mul_add (a := x) hn)
  rw [div_le_iff₀ (by exact_mod_cast hn)]; push_cast at this; linarith
theorem lt_div_add' (x : ℕ) {n : ℕ} (hn : 0 < n) : (x : ℝ) / n ≤ (x / n + 1 : ℕ) := by rw [Nat.cast_add, Nat.cast_one]; exact lt_div_add x hn
theorem le_sub_cast (x y : ℕ) : (x : ℝ) - y ≤ (x - y : ℕ) := by
  rw [sub_le_iff_le_add, ← Nat.cast_add]; exact Nat.cast_le.2 le_tsub_add
theorem cell_bound (F : Four f f1 f2 f3 f4) (h0 : 0 < h) {x y z w : Edge} {a τ : ℝ} (hx : x.At f f4 h (a - h)) (hy : y.At f f4 h a)
    (hz : z.At f f4 h (a + h)) (hw : w.At f f4 h (a + 2 * h)) {n k c : ℕ} (hn : k + 1 + c = n) (t0 : (c : ℝ) ≤ τ * n) (t1 : τ * n ≤ c + 1) :
    |f (a + τ * h) - S| ≤ partVal n (max (2 * y.hi + w.err - (x.lo + z.lo)) (2 * z.hi + w.err - (y.lo + w.lo)) / 8 + 2)
      (max (x.hi + z.hi + w.err - 2 * y.lo) (y.hi + w.hi + w.err - 2 * z.lo) / 8 + 1) y.hi z.hi y.lo z.lo k c := by
  have n0 : 0 < n := by omega
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have ne : (n : ℝ) = k + 1 + c := by exact_mod_cast hn.symm
  have k0 : (0 : ℝ) ≤ k := by positivity
  have c0 : (0 : ℝ) ≤ c := by positivity
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_left (c0.trans t0) n0'
  have τ1 : τ ≤ 1 := le_of_mul_le_mul_right (by linarith) n0'
  obtain ⟨x1, x2, -⟩ := hx; obtain ⟨y1, y2, -⟩ := hy; obtain ⟨z1, z2, -⟩ := hz; obtain ⟨w1, w2, w3⟩ := hw
  have c0' : 0 ≤ h ^ 4 * (5 / 24) := by positivity
  generalize hU : max (2 * y.hi + w.err - (x.lo + z.lo)) (2 * z.hi + w.err - (y.lo + w.lo)) = U
  generalize hV : max (x.hi + z.hi + w.err - 2 * y.lo) (y.hi + w.hi + w.err - 2 * z.lo) = V
  have U1 := (le_sub_cast _ _).trans (Nat.cast_le.2 (hU ▸ le_max_left .. : _ ≤ U))
  have U2 := (le_sub_cast _ _).trans (Nat.cast_le.2 (hU ▸ le_max_right .. : _ ≤ U))
  have V1 := (le_sub_cast _ _).trans (Nat.cast_le.2 (hV ▸ le_max_left .. : _ ≤ V))
  have V2 := (le_sub_cast _ _).trans (Nat.cast_le.2 (hV ▸ le_max_right .. : _ ≤ V))
  push_cast at U1 U2 V1 V2
  have up := F.between (a := a) (E := w.err) (U := U) h0 (by positivity) (by positivity)
    (fun u hu => (mul_le_mul_of_nonneg_right (le_abs_self _) c0').trans (w3 u hu.2)) (by linarith) (by linarith) τ0 τ1
  have dn := F.neg.between (a := a) (E := w.err) (U := V) h0 (by positivity) (by positivity)
    (fun u hu => (mul_le_mul_of_nonneg_right (neg_le_abs _) c0').trans (w3 u hu.2)) (by linarith) (by linarith) τ0 τ1
  have U8 := lt_div_add U (n := 8) (by norm_num)
  have V8 := lt_div_add V (n := 8) (by norm_num)
  have mix (p q : ℕ) : ((min ((k + 1) * p + c * q) (k * p + (c + 1) * q) : ℕ) : ℝ) ≤ ((1 - τ) * p + τ * q) * n ∧
      ((1 - τ) * p + τ * q) * n ≤ (max ((k + 1) * p + c * q) (k * p + (c + 1) * q) : ℕ) := by
    have e : ((1 - τ) * p + τ * q) * n = (c + 1 - τ * n) * ((k + 1) * p + c * q) + (τ * n - c) * (k * p + (c + 1) * q) := by
      rw [show ((1 - τ) * p + τ * q) * n = n * p - τ * n * p + τ * n * q by ring]
      generalize τ * n = σ
      rw [ne]; ring
    have s0 : 0 ≤ c + 1 - τ * n := by linarith
    have s1 : 0 ≤ τ * n - c := by linarith
    rw [e]; push_cast
    generalize ((k : ℝ) + 1) * p + c * q = A
    generalize (k : ℝ) * p + (c + 1) * q = B
    generalize τ * n = σ at s0 s1
    exact ⟨(by ring : min A B = (c + 1 - σ) * min A B + (σ - c) * min A B).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_left A B) s0) (mul_le_mul_of_nonneg_left (min_le_right A B) s1)),
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) s0) (mul_le_mul_of_nonneg_left (le_max_right A B) s1)).trans_eq (by ring)⟩
  have hi := ((le_div_iff₀ n0').2 (mix y.hi z.hi).2).trans (lt_div_add _ n0)
  have lo := Nat.cast_div_le.trans ((div_le_iff₀ n0').2 (mix y.lo z.lo).1)
  have τ2 : 0 ≤ 1 - τ := sub_nonneg.2 τ1
  have a1 := mul_le_mul_of_nonneg_left y2 τ2; have a2 := mul_le_mul_of_nonneg_left z2 τ0
  have a3 := mul_le_mul_of_nonneg_left y1 τ2; have a4 := mul_le_mul_of_nonneg_left z1 τ0
  rw [partVal, Nat.cast_max, abs_le]
  generalize max ((k + 1) * y.hi + c * z.hi) (k * y.hi + (c + 1) * z.hi) / n = A at hi
  generalize min ((k + 1) * y.lo + c * z.lo) (k * y.lo + (c + 1) * z.lo) / n = B at lo
  have b1 := le_sub_cast (A + (U / 8 + 2)) S
  have b2 := le_sub_cast (S + (V / 8 + 1)) B
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at b1 b2 U8 V8
  constructor
  · rw [_root_.neg_le]; exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)
theorem cellsOf_bound (F : Four f f1 f2 f3 f4) (h0 : 0 < h) {n : ℕ} (l : List Edge) {x y z : Edge} {a : ℝ} (hx : x.At f f4 h (a - h))
    (hy : y.At f f4 h a) (hz : z.At f f4 h (a + h)) (hl : ∀ (i : ℕ) (e : Edge), l[i]? = some e → e.At f f4 h (a + (i + 2) * h)) {j : ℕ}
    (hj : j < (cellsOf n l x y z).length) {τ : ℝ} (t0 : (j : ℝ) ≤ τ * n) (t1 : τ * n ≤ j + 1) :
    |f (a + τ * h) - S| ≤ (cellsOf n l x y z).getD j 0 := by
  induction l generalizing x y z a j τ with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons w l ih =>
    have hw : w.At f f4 h (a + 2 * h) := by simpa using hl 0 w rfl
    rw [cellsOf_cons] at hj ⊢
    rcases lt_or_ge j n with c | c
    · rw [List.getD_append _ _ _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
      exact cell_bound F h0 hx hy hz hw (by omega) t0 t1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left,
        show a + τ * h = a + h + (τ - 1) * h by ring]
      push_cast at t0 t1
      refine ih (by rwa [add_sub_cancel_right]) hz (by rwa [show a + h + h = a + 2 * h by ring]) (fun i e he => ?_) (by simpa using hj)
        (by linarith) (by linarith)
      have := hl (i + 1) e he
      push_cast at this
      rwa [show a + h + (i + 2) * h = a + (i + 1 + 2) * h by ring]
end
theorem ratios_get {miss dlo dhi e0 : ℕ} (l gs hs : List ℕ) {i : ℕ} {e : Edge} (h : (ratios miss dlo dhi e0 l gs hs)[i]? = some e) :
    i < l.length ∧ e = ⟨gs.getD i 0 * l.getD i 0 * S1 / dlo, hs.getD i 0 * (l.getD i 0 + miss) * S1 / dhi + 1, hs.getD i 0 * e0 / 2 ^ 64 + 1⟩ := by
  induction l generalizing gs hs i with
  | nil => simp [ratios] at h
  | cons c l ih =>
    cases gs with
    | nil => simp [ratios] at h
    | cons g gs =>
      cases hs with
      | nil => simp [ratios] at h
      | cons k hs =>
        have e' : ratios miss dlo dhi e0 (c :: l) (g :: gs) (k :: hs) =
            ⟨g * c * S1 / dlo, k * (c + miss) * S1 / dhi + 1, k * e0 / 2 ^ 64 + 1⟩ :: ratios miss dlo dhi e0 l gs hs := by
          show force _ (fun lo => force _ fun hi => force _ fun e => (⟨lo, hi, e⟩ : Edge) :: ratios miss dlo dhi e0 l gs hs) = _
          simp only [force_eq, ← Nat.shiftRight_eq_div_pow]; rfl
        rw [e'] at h
        cases i with
        | zero => exact ⟨by simp, (Option.some.inj h).symm⟩
        | succ i => obtain ⟨a, c⟩ := ih gs hs h; exact ⟨by simpa using a, c⟩

theorem smoothParts_spec (h : Fit b R) {g r n j : ℕ} (r0 : 0 < r) (hr : r < g) (hg : g ≤ 32) (hn : 0 < n) {s u : ℝ} (s0 : 0 < s) (hs : s ^ 2 = 1 - r / g)
    (hj : j < (smoothParts b g r n).length) (hu : u ∈ Set.Icc (((j + n : ℕ) : ℝ) / (b.m * n) - 10) (((j + n + 1 : ℕ) : ℝ) / (b.m * n) - 10)) :
    |smoothF b.row s (b.row.B ^ 2 * r / (2 * g)) u| ≤ (smoothParts b g r n).getD j 0 / S := by
  have m1 : 10 ≤ b.m ∧ b.m ≤ 20 := by rcases h.m with e | e <;> omega
  have m0 : (0 : ℝ) < b.m := by exact_mod_cast (by omega : 0 < b.m)
  have g0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have gr : (0 : ℝ) < (g - r : ℕ) := by exact_mod_cast (by omega : 0 < g - r)
  have s2 : s ^ 2 = (g - r : ℕ) / g := by rw [hs, Nat.cast_sub hr.le]; field_simp
  have s1 : s ≤ 1 := by
    have : (0 : ℝ) ≤ r / g := by positivity
    nlinarith
  have mm : 100 ≤ b.m ^ 2 ∧ b.m ^ 2 ≤ 400 := ⟨by nlinarith [m1.1], by nlinarith [m1.2]⟩
  have K : sqrtLo (49 * b.m ^ 2 * (g - r) / g) + 1 ≤ 1000 := by
    have a := sqrtLo_le (49 * b.m ^ 2 * (g - r) / g)
    have c : 49 * b.m ^ 2 * (g - r) / g ≤ 19600 := Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le g r, mm.2])
    generalize sqrtLo _ = x at a
    have := a.trans c
    have : x ≤ 140 := Nat.pow_le_pow_iff_left (n := 2) (by norm_num) |>.1 (this.trans (by norm_num))
    omega
  obtain ⟨C, Z, τ, e, -, τ0, M⟩ := smoothed_spec h.toShape (a := g) (d := 2 * b.m ^ 2 * (g - r)) s0
    (by rw [div_pow, mul_pow, s2]; push_cast; field_simp) (by omega) (by nlinarith [show 1 ≤ g - r by omega, mm.1])
    (by nlinarith [Nat.sub_le g r, mm.2]) K
  simp only [smoothParts, force_eq, e] at hj ⊢
  set c := b.row.B ^ 2 * r / (2 * g)
  obtain ⟨f1, f2, f3, F⟩ := four_ratio (r := b.row) s0 c
  have F := F.const_mul S
  have p0 := h.p_pos
  have pl := h.plo_pos
  have S0 : (0 : ℝ) < S := by rw [S_cast]; positivity
  have S10 : (0 : ℝ) < S1 := by rw [S1_cast]; positivity
  have τ0' : (0 : ℝ) < τ := by exact_mod_cast τ0
  have ph : (0 : ℝ) < b.phi := (mul_pos S10 p0).trans_le h.phi
  have pinv : 1 / b.row.p ≤ S1 / b.plo := by rw [div_le_div_iff₀ p0 pl]; linarith [h.plo]
  have pinv' : S1 / b.phi ≤ 1 / b.row.p := by rw [div_le_div_iff₀ ph p0]; linarith [h.phi]
  generalize he : S * S1 * 5 * (2 ^ 63 * (g - r) ^ 2 + 70000 * b.var * g ^ 2) /
    (b.plo * 10 ^ 5 * 2 ^ 63 * (g - r) ^ 2 * b.m ^ 4 * 24) + 1 = e0 at hj ⊢
  have e0le : S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24)) ≤ e0 := by
    have := lt_div_add (S * S1 * 5 * (2 ^ 63 * (g - r) ^ 2 + 70000 * b.var * g ^ 2))
      (n := b.plo * 10 ^ 5 * 2 ^ 63 * (g - r) ^ 2 * b.m ^ 4 * 24) (by
        have : 0 < b.plo := by exact_mod_cast pl
        have : 0 < g - r := by omega
        have : 0 < b.m := by omega
        positivity)
    rw [← he, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ this
    have v : variation b.row ≤ b.var / 2 ^ 63 := (le_div_iff₀ (by positivity)).2 h.var
    calc _ ≤ S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * (b.var / 2 ^ 63) / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24)) := by gcongr
      _ = _ := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        field_simp; ring
  have At (i : ℕ) (x : Edge) (hx : (ratios (2 ^ 63 * (τ - Z)) (2 ^ 63 * τ * b.phi) (2 ^ 63 * τ * b.plo) e0 (digits (20 * b.m + 1) C)
      (growLo b g r b.m) (growHi b g r b.m))[i]? = some x) :
      x.At (fun u => S * (tilt b.row c u * smoothM b.row s u)) (fun u => S * ratio4 b.row s c u) (1 / b.m) (i / b.m - 10) := by
    obtain ⟨hi, rfl⟩ := ratios_get _ _ _ hx
    rw [digits_length] at hi
    obtain ⟨g1, g2⟩ := grow_mem (b := b) (g := g) (r := r) (Φ := b.m) h.bnd.2 hr.le (by omega) (by omega) (Nat.lt_succ_iff.1 hi)
    obtain ⟨M1, M2⟩ := M i (Nat.lt_succ_iff.1 hi)
    rw [digits_getD _ hi]
    have M0 := (smoothM_mem (r := b.row) s (i / b.m - 10)).1
    generalize (growLo b g r b.m).getD i 0 = lo at g1
    generalize (growHi b g r b.m).getD i 0 = hi' at g2
    generalize digit C i = d at M1 M2
    have E0 := exp_pos (b.row.B * (i / b.m - 10) + c)
    have pl' : 0 < b.plo := by exact_mod_cast pl
    refine ⟨Nat.cast_div_le.trans ?_, le_trans ?_ (lt_div_add' _ (by positivity)), fun u hu => le_trans ?_ (lt_div_add' _ (by positivity))⟩
    · calc _ = (lo : ℝ) * (d / (2 ^ 63 * τ)) * (S1 / b.phi) := by
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
        _ ≤ S * exp (b.row.B * (i / b.m - 10) + c) * smoothM b.row s (i / b.m - 10) * (1 / b.row.p) := by gcongr
        _ = _ := by simp only [tilt]; ring
    · calc _ = S * exp (b.row.B * (i / b.m - 10) + c) * smoothM b.row s (i / b.m - 10) * (1 / b.row.p) := by simp only [tilt]; ring
        _ ≤ (hi' : ℝ) * ((d + 2 ^ 63 * (τ - Z : ℕ)) / (2 ^ 63 * τ)) * (S1 / b.plo) := by gcongr
        _ = _ := by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    · have q := ratio4_le (r := b.row) (c := c) (u := u) s0 s1 p0 h.B_mem.2
      have V0 : 0 ≤ variation b.row := sum_nonneg fun _ _ => abs_nonneg _
      have t : tilt b.row c u ≤ hi' / S * (S1 / b.plo) := by
        rw [tilt, div_eq_mul_one_div]
        refine mul_le_mul ((le_div_iff₀' S0).2 (le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) S0.le) g2)) pinv (by positivity) (by positivity)
        linarith [mul_le_mul_of_nonneg_left hu h.B_mem.1.le]
      rw [abs_mul, abs_of_pos S0]
      calc _ ≤ S * (hi' / S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4)) * ((1 / b.m) ^ 4 * (5 / 24)) := by
            gcongr; exact q.trans (by gcongr)
        _ = hi' * (S * (S1 / b.plo) * (1 / 10 ^ 5 + 0.7 * variation b.row / s ^ 4) * ((1 / b.m) ^ 4 * (5 / 24))) / S := by field_simp
        _ ≤ hi' * e0 / S := by gcongr
        _ = _ := by rw [S_cast]; push_cast; norm_num
  generalize ratios _ _ _ _ _ _ _ = L at hj At ⊢
  match L, hj, At with
  | [], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | [_], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | [_, _], hj, _ => exact absurd hj (Nat.not_lt_zero _)
  | x :: y :: z :: l, hj, At =>
    have key := cellsOf_bound F (h := 1 / b.m) (by positivity) l (a := 1 / b.m - 10) (x := x) (y := y) (z := z)
      (by convert At 0 x rfl using 1; push_cast; ring) (by convert At 1 y rfl using 1; push_cast; ring)
      (by convert At 2 z rfl using 1; push_cast; ring) (fun i e he => by convert At (i + 3) e he using 1; push_cast; ring) hj
      (τ := (u + 10) * b.m - 1) (by
        have := (div_le_iff₀ (by positivity)).1 (sub_le_iff_le_add.1 hu.1); push_cast at this; linarith)
      (by have := (le_div_iff₀ (by positivity)).1 (le_sub_iff_add_le.1 hu.2); push_cast at this; linarith)
    rw [show 1 / (b.m : ℝ) - 10 + ((u + 10) * b.m - 1) * (1 / b.m) = u by field_simp; ring] at key
    rw [le_div_iff₀' S0, ← abs_of_pos S0, ← abs_mul, mul_comm]
    refine le_trans (le_of_eq ?_) key
    simp only [smoothF, tilt]; congr 1; ring
end RoomLocal.Tables.Proof
