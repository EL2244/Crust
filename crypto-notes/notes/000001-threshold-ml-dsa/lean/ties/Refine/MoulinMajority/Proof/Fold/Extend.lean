import Refine.MoulinMajority.Proof.Engine.Spread
import Refine.MoulinMajority.Proof.Fold.Sums
import Refine.MoulinMajority.Proof.Fold.Weights
open Moulin
/-! # From the even powers of the root to the odd ones, on rows of 72 words -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng

/-- A word of size at most k P with the residue v. -/
def Near (k : ℕ) (x : U64) (v : Fp) : Prop := x.val ≤ k * Moulin.P ∧ (x.val : Fp) = v
theorem Near.mono {k m : ℕ} {x : U64} {v : Fp} (h : Near k x v) (e : k ≤ m) : Near m x v := ⟨h.1.trans (Nat.mul_le_mul_right _ e), h.2⟩
/-- A factor with its quotient. -/
def FactorIs (w : Array U64 2#usize) (ρ : Fp) : Prop := ∃ a b, w.val = [a, b] ∧ IsP a ρ ∧ b.val = a.val * 2 ^ 64 / Moulin.P
theorem wide64 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (x.hBounds.trans (by decide))
theorem factor_spec {a : U64} {ρ : Fp} (h : IsP a ρ) : fold.factor a ⦃ w => FactorIs w ρ ⦄ := by
  have lt : a.val < 16476570255361 := h.1
  unfold fold.factor field.Fp.value
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, es⟩
  step as ⟨p, ep⟩
  have ep' : (UScalar.cast .U128 p).val = 16476570255361 := (wide64 p).trans ep
  step as ⟨q, eq⟩
  refine ⟨a, _, rfl, h, ?_⟩
  rw [wide64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)] at es
  rw [UScalar.cast_val_eq, eq, ep', es]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
theorem shoup {x a b P T : ℕ} (hx : x < T) (hP : 0 < P) (hb : b = a * T / P) :
    x * b / T * P ≤ x * a ∧ x * a < x * b / T * P + 2 * P := by
  have hT : 0 < T := by omega
  have b1 : b * P ≤ a * T := hb ▸ Nat.div_mul_le_self ..
  have b2 : a * T < b * P + P := by rw [hb, mul_comm (_ / _)]; have := Nat.div_add_mod (a * T) P; have := Nat.mod_lt (a * T) hP; omega
  have e1 : x * b / T * T ≤ x * b := Nat.div_mul_le_self ..
  have e2 : x * b < x * b / T * T + T := by rw [mul_comm (_ / _)]; have := Nat.div_add_mod (x * b) T; have := Nat.mod_lt (x * b) hT; omega
  generalize x * b / T = e at *
  refine ⟨Nat.le_of_mul_le_mul_right (c := T) ?_ hT, Nat.lt_of_mul_lt_mul_right (a := T) ?_⟩
  · nlinarith [Nat.mul_le_mul_right P e1, Nat.mul_le_mul_left x b1]
  · nlinarith [Nat.mul_le_mul_left x b2.le, Nat.mul_lt_mul_of_pos_right e2 hP, Nat.mul_lt_mul_of_pos_right hx hP]
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem wrap_gap {A B : ℕ} (h1 : B ≤ A) (h2 : A < B + 2 ^ 64) : (A % 2 ^ 64 + (2 ^ 64 - B % 2 ^ 64)) % 2 ^ 64 + B = A := by omega
theorem times_spec (x : U64) {w : Array U64 2#usize} {ρ : Fp} (h : FactorIs w ρ) : fold.times x w ⦃ r => Near 2 r ((x.val : Fp) * ρ) ⦄ := by
  obtain ⟨a, b, ew, ha, hb⟩ := h
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hb' : b.val < 2 ^ 64 := b.hBounds
  have hP : Moulin.P = 16476570255361 := rfl
  obtain ⟨s1, s2⟩ := shoup hx (show 0 < Moulin.P by decide) hb
  unfold fold.times
  simp only [Std.lift, bind_tc_ok]
  step as ⟨b', e1⟩
  obtain rfl : b' = b := by simpa [ew] using e1
  have : (UScalar.cast .U128 x).val * (UScalar.cast .U128 b').val ≤ U128.max := by
    rw [wide64, wide64]; exact Nat.le_of_lt_succ ((Nat.mul_lt_mul'' hx hb').trans_eq (by simp [U128.max, U128.numBits]))
  step as ⟨m, em⟩
  step as ⟨q, eq⟩
  step as ⟨a', e2⟩
  obtain rfl : a' = a := by simpa [ew] using e2
  step as ⟨p, ep⟩
  have eq' : (UScalar.cast .U64 q).val = x.val * b'.val / 2 ^ 64 := by
    rw [UScalar.cast_val_eq, eq, em, wide64, wide64, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).2 (Nat.mul_lt_mul'' hx hb'))
  have : (core.num.U64.wrapping_sub (core.num.U64.wrapping_mul x a') (core.num.U64.wrapping_mul (UScalar.cast .U64 q) p)).val +
      x.val * b'.val / 2 ^ 64 * Moulin.P = x.val * a'.val := by
    rw [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_mul_val_eq, core.num.U64.wrapping_mul_val_eq, eq', ep]
    simp only [UScalar.size_UScalarTyU64, size64]
    exact wrap_gap s1 (s2.trans (Nat.add_lt_add_left (by decide) _))
  refine ⟨Nat.le_of_add_le_add_right (this.trans_le (s2.le.trans_eq (Nat.add_comm ..))), ?_⟩
  have c := congrArg (Nat.cast : ℕ → Fp) this
  rw [Nat.cast_add, Nat.cast_mul _ Moulin.P, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_mul] at c
  rw [c, ← ha.2]; rfl

theorem butterfly_rows {low high : Slice U64} {w : Array U64 2#usize} {ρ : Fp} (hw : FactorIs w ρ) {k : ℕ} (hk : k ≤ 64) {f g : ℕ → Fp}
    (l1 : low.val.length = 72) (l2 : high.val.length = 72) (hf : ∀ c < 72, Near k low.val[c]! (f c))
    (hg : ∀ c < 72, (high.val[c]!.val : Fp) = g c) {n : Usize} (en : n.val = 72) :
    fold.butterfly_loop ⟨0#usize, n⟩ w low high ⦃ r => r.1.val.length = 72 ∧ r.2.val.length = 72 ∧
      ∀ c < 72, Near (k + 2) r.1.val[c]! (f c + g c * ρ) ∧ Near (k + 2) r.2.val[c]! (f c - g c * ρ) ⦄ := by
  have hP : Moulin.P = 16476570255361 := rfl
  unfold fold.butterfly_loop
  refine span_loop _ (fun i (r : Slice U64 × Slice U64) => r.1.val.length = 72 ∧ r.2.val.length = 72 ∧ ∀ c < 72, if c < i then
    Near (k + 2) r.1.val[c]! (f c + g c * ρ) ∧ Near (k + 2) r.2.val[c]! (f c - g c * ρ) else r.1.val[c]! = low.val[c]! ∧ r.2.val[c]! = high.val[c]!)
    _ _ _ _ (by simp) ⟨l1, l2, fun c _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ - hi e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have now := a3 i.val (by omega)
    rw [if_neg (Nat.lt_irrefl _)] at now
    simp only [fold.butterfly_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have hx : Near k x (f i.val) := by rw [ex, ← getElem!_pos a.val, now.1]; exact hf _ (by omega)
    have hy : (y.val : Fp) = g i.val := by rw [ey, ← getElem!_pos b.val, now.2]; exact hg _ (by omega)
    step with times_spec y hw as ⟨t, ht⟩
    obtain ⟨t1, t2⟩ := ht
    simp only [Std.lift, bind_tc_ok]
    step as ⟨a', ea⟩
    step as ⟨p, ep⟩
    step as ⟨p2, ep2⟩
    step as ⟨b', eb⟩
    have x1 := hx.1
    have kP : k * Moulin.P ≤ 64 * Moulin.P := Nat.mul_le_mul_right _ hk
    have s1 : (core.num.U64.wrapping_add x t).val = x.val + t.val := by
      rw [core.num.U64.wrapping_add_val_eq]; simp only [UScalar.size_UScalarTyU64, size64]; omega
    have s2 : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add x p2) t).val + t.val = x.val + 2 * Moulin.P := by
      rw [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq]; simp only [UScalar.size_UScalarTyU64, size64]; omega
    refine ⟨_, rfl, by simp [ea, a1], by simp [eb, a2], fun c hc => ?_⟩
    dsimp only
    rw [ea, eb, Slice.set_val_eq, Slice.set_val_eq, set_get _ _ _ _ (by omega), set_get _ _ _ _ (by omega)]
    by_cases same : c = i.val
    · subst same
      rw [if_pos (by omega), if_pos rfl, if_pos rfl]
      refine ⟨⟨by rw [s1, Nat.add_mul]; omega, by rw [s1, Nat.cast_add, hx.2, t2, hy]⟩, by rw [Nat.add_mul]; omega, ?_⟩
      have c := congrArg (Nat.cast : ℕ → Fp) s2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hx.2, t2, hy] at c
      exact eq_sub_of_add_eq c
    · rw [if_neg same, if_neg same]; have := a3 c hc; split_ifs at this ⊢ <;> first | exact this | omega
  · rintro it it' ⟨a, b⟩ e ⟨a1, a2, a3⟩
    simp only [fold.butterfly_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, a2, fun c hc => by simpa [en, hc] using a3 c hc⟩
theorem butterfly_spec (rows : Slice U64) (a b : Usize) {w : Array U64 2#usize} {ρ : Fp} (hw : FactorIs w ρ) {k : ℕ} (hk : k ≤ 64)
    {f g : ℕ → Fp} (ab : a.val < b.val) (hb : 72 * (b.val + 1) ≤ rows.val.length)
    (hf : ∀ c < 72, Near k rows.val[72 * a.val + c]! (f c)) (hg : ∀ c < 72, (rows.val[72 * b.val + c]!.val : Fp) = g c) :
    fold.butterfly rows a b w ⦃ r => r.val.length = rows.val.length ∧ (∀ c < 72, Near (k + 2) r.val[72 * a.val + c]! (f c + g c * ρ) ∧
      Near (k + 2) r.val[72 * b.val + c]! (f c - g c * ρ)) ∧ ∀ p, p / 72 ≠ a.val → p / 72 ≠ b.val → r.val[p]! = rows.val[p]! ⦄ := by
  have := rows.property
  unfold fold.butterfly
  simp only [row_eq, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨low, high, back, l1, l2, el, eh, eb⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i6, e6⟩
  replace l1 : low.val.length = i1.val := l1
  replace l2 : high.val.length = rows.val.length - i1.val := l2
  step as ⟨low1, back1, a1, a2, a3⟩
  have : (72#usize).val ≤ high.length := show 72 ≤ high.val.length by omega
  step as ⟨high1, back2, b1, b2, b3⟩
  replace a2 : low1.val.length = 72 := a2.trans (by omega)
  replace b2 : high1.val.length = 72 := b2
  refine spec_bind (butterfly_rows (f := f) (g := g) hw hk a2 b2 (fun c hc => ?_) (fun c hc => ?_) rfl) ?_
  · rw [a1, List.getElem!_slice _ _ _ _ (by omega), el, List.getElem!_take_of_lt _ _ _ (by omega), e3]; exact hf c hc
  · rw [b1, List.getElem!_slice _ _ _ _ (by omega), eh, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
      ← List.getElem!_eq_getElem?_getD, e1]; exact hg c hc
  rintro ⟨x, y⟩ ⟨c1, c2, c3⟩
  dsimp only at c1 c2 c3
  have m1 : (back1 x).val.length = i1.val := by rw [a3]; simp [l1]
  have m2 : (back2 y).val.length = rows.val.length - i1.val := by rw [b3]; simp [l2]
  have whole := (eb (back1 x) (back2 y) m1 m2).1
  have at_ (p : ℕ) : (back (back1 x, back2 y)).val[p]! = if p / 72 = a.val then x.val[p - 72 * a.val]! else
      if p / 72 = b.val then y.val[p - 72 * b.val]! else rows.val[p]! := by
    rw [whole]
    by_cases lt : p < i1.val
    · rw [List.getElem!_append_left _ _ _ (by omega), a3, Slice.setSlice!_val, if_neg (show ¬ p / 72 = b.val by omega)]
      split
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), e3]
      · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), el, List.getElem!_take_of_lt _ _ _ lt]
    · rw [List.getElem!_append_right _ _ _ (by omega), m1, b3, if_neg (by omega)]
      split
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), e1, Nat.sub_zero]
      · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), eh, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          ← List.getElem!_eq_getElem?_getD]
        congr 1; omega
  refine (spec_ok _).2 ⟨by rw [whole, List.length_append]; omega, fun c hc => ?_, fun p h1 h2 => by rw [at_, if_neg h1, if_neg h2]⟩
  rw [at_, at_, if_pos (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact c3 c hc

/-- The count rows from first on hold the values a, each of size at most k P. -/
def RowsAt (l : List U64) (first count k : ℕ) (a : ℕ → ℕ → Fp) : Prop := ∀ j < count, ∀ c < 72, Near k l[72 * (first + j) + c]! (a j c)
/-- Only the rows from lo up to hi differ. -/
def Same (l l' : List U64) (lo hi : ℕ) : Prop := l'.length = l.length ∧ ∀ p, p / 72 < lo ∨ hi ≤ p / 72 → l'[p]! = l[p]!
theorem RowsAt.keep {l l' first count k a lo hi} (h : RowsAt l first count k a) (s : Same l l' lo hi) (e : first + count ≤ lo ∨ hi ≤ first) :
    RowsAt l' first count k a := fun j hj c hc => by rw [s.2 _ (by omega)]; exact h j hj c hc
theorem Same.trans {l l' l'' lo hi lo' hi' a b} (s : Same l l' lo hi) (s' : Same l' l'' lo' hi') (h : a ≤ lo ∧ a ≤ lo' ∧ hi ≤ b ∧ hi' ≤ b) :
    Same l l'' a b := ⟨s'.1.trans s.1, fun p hp => (s'.2 p (by omega)).trans (s.2 p (by omega))⟩
/-- After n turns of a layer on two halves of h rows each. -/
def Layered (l l' : List U64) (first h k n : ℕ) (a b : ℕ → ℕ → Fp) (ρ : ℕ → Fp) : Prop := Same l l' first (first + 2 * h) ∧
  ∀ j < h, ∀ c < 72, if j < n then Near (k + 2) l'[72 * (first + j) + c]! (a j c + b j c * ρ j) ∧
    Near (k + 2) l'[72 * (first + h + j) + c]! (a j c - b j c * ρ j)
  else Near k l'[72 * (first + j) + c]! (a j c) ∧ Near k l'[72 * (first + h + j) + c]! (b j c)
theorem layer_turn {l : List U64} {first h k n : ℕ} {a b : ℕ → ℕ → Fp} {ρ : ℕ → Fp} (rows : Slice U64) (x y : Usize) {w : Array U64 2#usize}
    (hw : FactorIs w (ρ n)) (hk : k ≤ 64) (hn : n < h) (ex : x.val = first + n) (ey : y.val = first + h + n)
    (room : 72 * (first + 2 * h) ≤ l.length) (s : Layered l rows.val first h k n a b ρ) :
    fold.butterfly rows x y w ⦃ r => Layered l r.val first h k (n + 1) a b ρ ⦄ := by
  have off (p : ℕ) (hp : p / 72 < first ∨ first + 2 * h ≤ p / 72) : p / 72 ≠ x.val ∧ p / 72 ≠ y.val := by omega
  have apart {j c : ℕ} (hj : j < h) (hc : c < 72) (e : j ≠ n) : ((72 * (first + j) + c) / 72 ≠ x.val ∧ (72 * (first + j) + c) / 72 ≠ y.val) ∧
      (72 * (first + h + j) + c) / 72 ≠ x.val ∧ (72 * (first + h + j) + c) / 72 ≠ y.val := by omega
  have xy : x.val < y.val := by omega
  have yl : 72 * (y.val + 1) ≤ l.length := by omega
  have now (c) (hc : c < 72) := (if_neg (Nat.lt_irrefl n)).mp (s.2 n hn c hc)
  refine spec_mono (butterfly_spec rows x y hw hk (f := a n) (g := b n) xy (by rw [s.1.1]; exact yl)
    (fun c hc => ex ▸ (now c hc).1) fun c hc => ey ▸ (now c hc).2.2) fun r ⟨r1, r2, r3⟩ => ?_
  refine ⟨⟨r1.trans s.1.1, fun p hp => (r3 p (off p hp).1 (off p hp).2).trans (s.1.2 p hp)⟩, fun j hj c hc => ?_⟩
  by_cases same : j = n
  · subst same; rw [if_pos (by omega), ← ey, ← ex]; exact r2 c hc
  · rw [r3 _ (apart hj hc same).1.1 (apart hj hc same).1.2, r3 _ (apart hj hc same).2.1 (apart hj hc same).2.2]
    have e : j < n + 1 ↔ j < n := by omega
    simp only [e]
    exact s.2 j hj c hc
theorem Layered.start {l : List U64} {first h k : ℕ} {a b ρ} (ha : RowsAt l first h k a) (hb : RowsAt l (first + h) h k b) :
    Layered l l first h k 0 a b ρ := ⟨⟨rfl, fun _ _ => rfl⟩, fun j hj c hc => by rw [if_neg (by omega)]; exact ⟨ha j hj c hc, hb j hj c hc⟩⟩
theorem Layered.stop {l l' : List U64} {first h k : ℕ} {a b ρ} (s : Layered l l' first h k h a b ρ) :
    RowsAt l' first h (k + 2) (fun j c => a j c + b j c * ρ j) ∧ RowsAt l' (first + h) h (k + 2) fun j c => a j c - b j c * ρ j :=
  ⟨fun j hj c hc => ((if_pos hj).mp (s.2 j hj c hc)).1, fun j hj c hc => ((if_pos hj).mp (s.2 j hj c hc)).2⟩

/-- The 2 K powers of the root, and then the first K of them over K. -/
def TableIs (t : List (Array U64 2#usize)) (K : ℕ) : Prop :=
  Tab FactorIs t (3 * K) fun i => if i < 2 * K then root K ^ i else root K ^ (i - 2 * K) * (K : Fp)⁻¹
theorem table_spec (k1 : Usize) (h0 : 0 < k1.val) (h : k1.val ≤ 2 ^ 16) : fold.table k1 ⦃ t => TableIs t.val k1.val ⦄ := by
  unfold fold.table fold.table_loop
  step with roots_spec k1 h0 h as ⟨roots, hr⟩
  step with hcast_spec as ⟨i, ei⟩
  step as ⟨f, hf⟩
  step with fp_inv hf as ⟨once, ho⟩
  step as ⟨n, en⟩
  step as ⟨n', en'⟩
  refine span_loop _ (fun j (t : alloc.vec.Vec (Array U64 2#usize)) => Tab FactorIs t.val j fun i =>
    if i < 2 * k1.val then root k1.val ^ i else root k1.val ^ (i - 2 * k1.val) * (k1.val : Fp)⁻¹) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · intro j it it' t _ hj e ht
    have := ht.len
    simp only [fold.table_loop.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    split
    · step with vec_get roots j hr as ⟨x, hx⟩
      step with factor_spec hx as ⟨w, hw⟩
      step as ⟨t', et⟩
      exact ⟨_, rfl, et ▸ ht.push (by rw [if_pos (by scalar_tac)]; exact hw)⟩
    · step as ⟨m1, em1⟩
      step as ⟨m2, em2⟩
      step with vec_get roots m2 hr as ⟨x, hx⟩
      step with fp_mul hx ho as ⟨y, hy⟩
      step with factor_spec hy as ⟨w, hw⟩
      step as ⟨t', et⟩
      exact ⟨_, rfl, et ▸ ht.push (by rw [if_neg (by scalar_tac), ← em1, ← em2]; simpa [ei] using hw)⟩
  · intro it it' t e ht
    simp only [fold.table_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [en'] at ht; exact ht⟩
/-- A call on block number t of the layer with m blocks of 2^d rows. -/
theorem extend_node {table : Slice (Array U64 2#usize)} {K : ℕ} (hK : K ≤ 2 ^ 16) (ht : TableIs table.val K) (hw : root K ^ K = -1) (d : ℕ) :
    ∀ (k m t : ℕ) (rows : Slice U64) (first count turned : Usize) (a : ℕ → ℕ → Fp), k + 2 * d ≤ 64 → m * 2 ^ d = K → t < m →
    count.val = 2 ^ d → turned.val = t * 2 ^ d → 72 * (first.val + 2 ^ d) ≤ rows.val.length → RowsAt rows.val first.val (2 ^ d) k a →
    fold.extend rows first count turned table ⦃ r => Same rows.val r.val first.val (first.val + 2 ^ d) ∧
      RowsAt r.val first.val (2 ^ d) (2 * d + 2) fun p c => spread (root K) K m t d (fun q => a q c) p ⦄ := by
  have big : 2 ^ 16 ≤ Usize.max := by scalar_tac
  have lt := ht.len
  have lt' : table.len.val = 3 * K := by simpa using lt
  have one : root K ^ (2 * K) = 1 := by rw [mul_comm, pow_mul, hw]; simp
  induction d with
  | zero =>
    intro k m t rows first count turned a hk hm tm ec et room hr
    simp only [pow_zero, mul_one] at hm ec et room hr ⊢
    have := rows.property
    rw [fold.extend]
    step as ⟨k1, e1⟩
    have e1 : k1.val = K := by omega
    step as ⟨half, _⟩
    rw [if_pos (UScalar.eq_of_val_eq ec)]
    simp only [row_eq, bind_tc_ok]
    step as ⟨lo, elo⟩
    step as ⟨f1, ef⟩
    step as ⟨hi, ehi⟩
    unfold fold.extend_loop0
    refine span_loop _ (fun n (r : Slice U64) => r.val.length = rows.val.length ∧ ∀ p, if lo.val ≤ p ∧ p < n then
      Near 2 r.val[p]! (a 0 (p - lo.val) * (root K ^ t * (K : Fp)⁻¹)) else r.val[p]! = rows.val[p]!) _ _ _ _ (by omega)
      ⟨rfl, fun p => by rw [if_neg (by omega)]⟩ ?_ ?_
    · rintro c it it' r c0 c1 e ⟨a1, a2⟩
      simp only [fold.extend_loop0.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step with tab_slice table i2 ht as ⟨w, hw'⟩
      rw [if_neg (by omega), show i2.val - 2 * K = t by omega] at hw'
      step with times_spec x hw' as ⟨y, hy⟩
      step as ⟨r', er⟩
      have old := hr 0 one_pos (c.val - lo.val) (by omega)
      rw [show 72 * (first.val + 0) + (c.val - lo.val) = c.val by omega, ← (if_neg (by omega)).mp (a2 c.val), getElem!_pos _ _ (by omega), ← ex] at old
      refine ⟨_, rfl, by simp [er, a1], fun p => ?_⟩
      rw [er, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
      by_cases same : p = c.val
      · subst same; rw [if_pos (by omega), if_pos rfl, ← old.2]; exact hy
      · rw [if_neg same]; have := a2 p; split_ifs at this ⊢ <;> first | exact this | omega
    · rintro it it' r e ⟨a1, a2⟩
      simp only [fold.extend_loop0.body, e, bind_tc_ok]
      refine ⟨_, rfl, ⟨a1, fun p hp => (if_neg (by omega)).mp (a2 p)⟩, fun j hj c hc => ?_⟩
      obtain rfl : j = 0 := by omega
      have := (if_pos (by omega)).mp (a2 (72 * (first.val + 0) + c))
      rwa [show 72 * (first.val + 0) + c - lo.val = c by omega, ← spread_zero (m := m) (fun q => a q c) 0] at this
  | succ d ih =>
    intro k m t rows first count turned a hk hm tm ec et room hr
    have := rows.property
    have p2 := Nat.two_pow_pos d
    have s2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    have hm2 : 2 * m * 2 ^ d = K := by rw [← hm, s2]; ring
    have tK : turned.val < K := by rw [et, ← hm]; exact Nat.mul_lt_mul_of_pos_right tm (by omega)
    have dK : 2 * 2 ^ d ≤ K := by rw [← hm, s2]; exact Nat.le_mul_of_pos_left _ (by omega)
    have t2 : turned.val / 2 = t * 2 ^ d := by rw [et, s2, mul_left_comm]; omega
    have K2 : K / 2 = m * 2 ^ d := by rw [← hm2, mul_assoc]; omega
    rw [s2] at room ec
    rw [fold.extend]
    step as ⟨k1, e1⟩
    have e1 : k1.val = K := by omega
    step as ⟨half, eh⟩
    have eh : half.val = 2 ^ d := by omega
    rw [if_neg fun q => by have := congrArg UScalar.val q; simp at this; omega]
    refine spec_bind (Pₘ := fun r => Layered rows.val r.val first.val (2 ^ d) k (2 ^ d) a (fun j => a (2 ^ d + j))
      fun _ => (root K)⁻¹ ^ (t * 2 ^ (d + 1))) ?_ fun r1 h1 => ?_
    · unfold fold.extend_loop1
      refine span_loop _ (fun n (r : Slice U64) => Layered rows.val r.val first.val (2 ^ d) k n a (fun j => a (2 ^ d + j))
        fun _ => (root K)⁻¹ ^ (t * 2 ^ (d + 1))) _ _ _ _ (by simp) (Layered.start (fun j hj => hr j (by omega)) fun j hj c hc => ?_) ?_ ?_
      · rw [Nat.add_assoc]; exact hr _ (by omega) c hc
      · intro j it it' r _ hj e h
        simp only [fold.extend_loop1.body, e, bind_tc_ok]
        step as ⟨x, ex⟩
        step as ⟨y0, ey0⟩
        step as ⟨y, ey⟩
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        have := Nat.mod_lt i4.val (show 0 < i5.val by omega)
        step with tab_slice table i6 ht as ⟨w, hw'⟩
        rw [if_pos (by omega), e6, e5, e4, e3, e1, root_down one tK, et] at hw'
        exact spec_bind (layer_turn (n := j.val) (k := k) (ρ := fun _ => (root K)⁻¹ ^ (t * 2 ^ (d + 1))) r x y hw' (by omega) (by omega) ex
          (by omega) room h) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
      · intro it it' r e h
        simp only [fold.extend_loop1.body, e, bind_tc_ok]
        exact ⟨_, rfl, eh ▸ h⟩
    obtain ⟨a1, b1⟩ := h1.stop
    have l1 := h1.1.1
    step as ⟨n1, en1⟩
    refine spec_bind (ih (k + 2) (2 * m) t r1 first half n1 _ (by omega) hm2 (by omega) eh (en1.trans t2) (by omega) a1)
      fun r2 ⟨same2, a2⟩ => ?_
    have l2 := same2.1
    step as ⟨f2, ef2⟩
    step as ⟨n2, en2⟩
    step as ⟨n3, en3⟩
    step as ⟨n4, en4⟩
    rw [eh] at ef2
    refine spec_bind (ih (k + 2) (2 * m) (t + m) r2 f2 half n4 _ (by omega) hm2 (by omega) eh
      (by rw [en4, en2, en3, e1, t2, K2, add_mul]) (by omega) (ef2 ▸ b1.keep same2 (.inr le_rfl))) fun r3 ⟨same3, b2⟩ => ?_
    have l3 := same3.1
    rw [ef2] at b2 same3
    unfold fold.extend_loop2
    refine span_loop _ (fun n (r : Slice U64) => Layered r3.val r.val first.val (2 ^ d) (2 * d + 2) n _ _ fun j => root K ^ (j * (2 * m)))
      _ _ _ _ (Nat.zero_le _) (Layered.start (a2.keep same3 (.inl le_rfl)) b2) ?_ ?_
    · intro j it it' r _ hj e h
      have q : K / 2 ^ d = 2 * m := by rw [← hm2, Nat.mul_div_cancel _ p2]
      have jm : j.val * (2 * m) < K := by rw [← hm2, mul_comm]; exact Nat.mul_lt_mul_of_pos_left (eh ▸ hj) (by omega)
      simp only [fold.extend_loop2.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨y0, ey0⟩
      step as ⟨y, ey⟩
      step as ⟨i3, e3⟩
      rw [e1, eh, q] at e3
      step with Usize.mul_spec (x := j) (y := i3) (by rw [e3]; exact jm.le.trans (hK.trans big)) as ⟨i4, e4⟩
      rw [e3] at e4
      step with tab_slice table i4 ht as ⟨w, hw'⟩
      rw [if_pos (by omega), e4] at hw'
      exact spec_bind (layer_turn (n := j.val) (k := 2 * d + 2) (ρ := fun j => root K ^ (j * (2 * m))) r x y hw' (by omega) (by omega) ex
        (by omega) (by omega) h) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    · intro it it' r e h
      simp only [fold.extend_loop2.body, e, bind_tc_ok]
      rw [eh] at h
      obtain ⟨a3, b3⟩ := h.stop
      refine ⟨_, rfl, ((h1.1.trans same2 ⟨le_rfl, le_rfl, le_rfl, by omega⟩).trans same3 ⟨le_rfl, by omega, le_rfl, by omega⟩).trans h.1
        ⟨le_rfl, le_rfl, by omega, by omega⟩, fun j hj c hc => ?_⟩
      beta_reduce
      by_cases lo : j < 2 ^ d
      · rw [spread_succ hw hm]; exact a3 j lo c hc
      · obtain ⟨j, rfl⟩ : ∃ i, j = 2 ^ d + i := ⟨j - 2 ^ d, by omega⟩
        rw [spread_high hw hm, ← Nat.add_assoc]; exact b3 j (by omega) c hc
/-- The whole call takes each column from its values at the even powers to those at the odd powers. -/
theorem extend_spec {P : MoulinMajority.Plan} {table : Slice (Array U64 2#usize)} (ht : TableIs table.val P.k1) (rows : Slice U64) (k1 : Usize)
    (hk : k1.val = P.k1) (hl : rows.val.length = 72 * P.k1) {a : ℕ → ℕ → Fp} (hr : RowsAt rows.val 0 P.k1 1 a) :
    fold.extend rows 0#usize k1 0#usize table ⦃ r => r.val.length = 72 * P.k1 ∧ RowsAt r.val 0 P.k1 34 fun p c =>
      ∑ l ∈ range P.k1, weightAt (range P.k1) P.second.at l (root P.k1 ^ (2 * p + 1)) * a l c ⦄ := by
  have hx (i : ℕ) (hi : i < P.k1) : P.second.at i = root P.k1 ^ (2 * i) := if_pos hi
  generalize P.second.at = x at *
  obtain ⟨h, hh, e⟩ := P.k1_pow
  rw [e] at ht hk hl hr hx ⊢
  have hw : IsPrimitiveRoot (root (2 ^ h)) (2 * 2 ^ h) := second_root hh
  have h1 : 2 ^ h ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos hh
  have hn : root (2 ^ h) ^ 2 ^ h = -1 := (hw.pow (by positivity) (mul_comm _ _)).eq_neg_one_of_two_right
  refine spec_mono (extend_node h1 ht hn h 1 1 0 rows 0#usize k1 0#usize a (by omega) (one_mul _) one_pos hk (by simp) (by simp [hl]) hr)
    fun r ⟨s, t⟩ => ⟨s.1.trans hl, fun p hp c hc => ?_⟩
  beta_reduce
  rw [← spread_top (cast_ne (Nat.two_pow_pos h) (by unfold Moulin.P; omega)) hw (fun q => a q c) p x hx]
  exact (t p hp c hc).mono (by omega)
end Refine.Moulin.Fold
