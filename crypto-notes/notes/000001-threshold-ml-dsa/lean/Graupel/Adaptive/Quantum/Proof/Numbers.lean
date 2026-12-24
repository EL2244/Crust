import Graupel.Adaptive.Quantum.Proof.Plan
import Graupel.Proof.Top.NumQuantum
/-! # Adaptive corruption with calls in superposition: the hops add up to the bound -/
noncomputable section
namespace Graupel.Falls.Steady
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Adaptive Graupel.Proof Real
open Common (Sends Gains)
open Graupel.Proof.Sign (eCell eTau eName eSeed eSmooth eApart)
open Graupel.Falls.Signer.Steady (below beside beyond within)

/-! ## The gains below each layer -/
/-- The gains below front, below imitate and at the ideal signer, for M moves of the adversary. -/
def atWide (v : Gains) (M : ℕ) : Gains := v.under (max · 1) (2 ^ 14 * M + 3)
def atSums (v : Gains) (M : ℕ) : Gains := (atWide v M).under (max · 2) (300 * (2 ^ 21 * M) + 3)
def atSign (v : Gains) (M : ℕ) : Gains := (atSums v M).under (max · 1) (35 * (3 * (2 ^ 21 * M)) + 3)
/-- The messages to the ideal signer, and the calls besides the adversary's own at the places where gains are read. -/
def sent (M : ℕ) : ℕ := 129 * (3 * (2 ^ 21 * M))
def nearWide (M n : ℕ) : ℕ := n + 1 * (2 ^ 14 * M + 3)
def nearSign (M n : ℕ) : ℕ := n + 1 * (35 * (3 * (2 ^ 21 * M)) + 3) + 1 * (300 * (2 ^ 21 * M) + 3) + 2 * (2 ^ 14 * M + 3)
def far (M : ℕ) : ℕ := nearSign M (Sign.own caps + 1 * (128 * sent M))
variable (v : Gains) (M : ℕ)
theorem beyond_eq : beyond (atSign v M) (sent M) = v.freshX 2 (far M) (2 ^ 60) eCell + 2 * v.freshX 2 (far M) (2 ^ 60) Lock.mass +
    v.hideX 2 (nearSign M 0) eSeed + (2 * v.freshX 2 (far M) (2 ^ 64) eTau + v.freshX 2 (far M) (2 ^ 64) eName) := rfl
theorem within_eq : within (atSign v M) (sent M) = v.freshE 2 (far M) (2 ^ 60) eCell + 2 * v.freshE 2 (far M) (2 ^ 60) Lock.mass +
    v.hideE 2 (nearSign M 0) eSeed + (2 * v.freshE 2 (far M) (2 ^ 64) eTau + v.freshE 2 (far M) (2 ^ 64) eName) +
    (2 * eSmooth + eApart) + sent M / 2 ^ 960 := rfl
theorem beside_eq : beside (below (atSign v M) (sent M)) = 3 * v.freshE 2 (far M) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (far M) (2 ^ 60) eCell ^ 2 + (max 0 (v.search 2 (far M) (1 / 2 ^ 512)) + 1 / 2 ^ 198) := rfl
theorem sizes : (far M : ℝ) ≤ 2 ^ 37 * M + 2 ^ 66 ∧ (nearSign M 0 : ℝ) ≤ 2 ^ 30 * M + 12 ∧ (sent M : ℝ) ≤ 2 ^ 30 * M := by
  have : far M ≤ 2 ^ 37 * M + 2 ^ 66 ∧ nearSign M 0 ≤ 2 ^ 30 * M + 12 ∧ sent M ≤ 2 ^ 30 * M := by
    simp only [far, nearSign, sent, Sign.own, caps]; omega
  exact_mod_cast this
omit v
variable (q d h : ℕ)
theorem positive (c n) : Sign.Positive ((Mixed.mixed q d h).under c n) := fun _ _ _ _ _ => by
  simp only [Gains.under, Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

/-! ## The sizes -/
set_option exponentiation.threshold 6000 in
/-- The terms on oracles in the game with one ideal signer. -/
theorem inside : let D := d * q + Adaptive.calls (q + h) M; let v := atSign (Mixed.mixed q d h) M
    0 ≤ beyond v (sent M) ∧ 0 ≤ within v (sent M) ∧ ∃ s, 0 ≤ s ∧ within v (sent M) + Actual.proved.eK ≤ s ^ 2 ∧
      beyond v (sent M) + s ≤ √(D / 2 ^ 252) := by
  obtain ⟨k1, k2, k3⟩ := sizes M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ far M := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ nearSign M 0 := Nat.cast_nonneg _
  have x := Flood.two_small (k := 1480) 1480 (by norm_num)
  intro D v
  have n : 2 * q + 2 * h + 2 ^ 32 * M + 2 ^ 68 + d * q ≤ D := by simp only [D, Adaptive.calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 252 := by linarith
  have r := sq_sqrt D0
  simp only [v, beyond_eq, within_eq, Mixed.mixed, Gains.quantum, Actual.proved, eCell, eTau, eName, eSeed, eSmooth, eApart, Lock.mass,
    Nat.cast_pow, Nat.cast_ofNat]
  clear_value D
  refine ⟨by positivity, by positivity, 0.26 * √(D / 2 ^ 252), by positivity, by rw [mul_pow, r]; linarith, ?_⟩
  have small {μ : ℝ} (m : ℕ) (l : 2 ^ m * μ ≤ 1 / 2 ^ 320) :
      √((2 * q + (far M + 2 * h)) * 2 ^ m * μ) ≤ 0.001 * √(D / 2 ^ 252) :=
    root_le (by norm_num) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left l (by linarith)).trans (by linarith))
  have a1 := small (μ := 1 / 2 ^ 5359) 60 (by norm_num)
  have a2 := small (μ := 16 / 2 ^ 384) 60 (by norm_num)
  have a3 := small (μ := 1 / 2 ^ 512) 64 (by norm_num)
  have a4 := small (μ := 1 / 2 ^ 384) 64 (by norm_num)
  have a5 : √(2 * d * q * (1 / 2 ^ 256)) ≤ 0.36 * √(D / 2 ^ 252) := root_le (by norm_num) (by rw [mul_assoc 2]; linarith)
  linarith [sqrt_nonneg (D / 2 ^ 252)]
set_option exponentiation.threshold 6000 in
theorem small_beside (top : d * q + Adaptive.calls (q + h) M ≤ 2 ^ 250) : beside (below (atSign (Mixed.mixed q d h) M) (sent M)) ≤ 1 / 2 ^ 197 := by
  obtain ⟨k1, -, -⟩ := sizes M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ far M := Nat.cast_nonneg _
  rw [beside_eq]
  simp only [Mixed.mixed, Gains.quantum, Adaptive.calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  have a : √((far M + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 128 := root_le_self (by positivity) (by linarith)
  have b : √(2 * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 130 := root_le_self (by positivity) (by rw [mul_assoc 2]; linarith)
  have c := pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2
  rw [max_eq_right (sq_nonneg _), sq_sqrt (by positivity)]
  linarith
/-- The terms on oracles above that game, beside the root and under it, where a counts the reads under known keys. -/
def outsideX (v : Gains) (x : ℕ → ℕ → ℝ) (a m : ℕ) : ℝ := v.hideX 1 a eSeed + v.hideX 1 (56 * m) eSeed +
  (v.hideX 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 384) + x 1 (2 ^ 8 * (m + 2))) + v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)
def outsideE (v : Gains) (a m : ℕ) : ℝ := v.hideE 1 a eSeed + v.hideE 1 (56 * m) eSeed +
  (v.hideE 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 384) + 0 + max 0 (v.search 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 512)) +
    (2 ^ 8 * (m + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250) + v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)
set_option exponentiation.threshold 6000 in
theorem outside (a w : ℕ) (ha : a ≤ 2 ^ 9 * (2 ^ 21 * M)) (hw : w ≤ 2 ^ 29 * M + 6) :
    let D := d * q + Adaptive.calls (q + h) M; let v := (Mixed.mixed q d h).under (max · 1) w
    let x := outsideX v (fun k n => Mixed.part q d h (max k 1) (n + k * w)) a (2 ^ 21 * M)
    let e := outsideE v a (2 ^ 21 * M)
    0 ≤ x ∧ 0 ≤ e ∧ ∃ s y, 0 ≤ s ∧ 0 ≤ y ∧ (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) = y ^ 2 ∧
      e + 1 / 2 ^ 257 ≤ s ^ 2 ∧ x + y + s ≤ √(D / 2 ^ 251) + D / 2 ^ 250 := by
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have a1 : (0 : ℝ) ≤ a := a.cast_nonneg
  have a2 : (a : ℝ) ≤ 2 ^ 9 * (2 ^ 21 * M) := by exact_mod_cast ha
  have w1 : (0 : ℝ) ≤ w := w.cast_nonneg
  have w2 : (w : ℝ) ≤ 2 ^ 29 * M + 6 := by exact_mod_cast hw
  intro D v x e
  have n : 2 * q + 2 * h + 2 ^ 32 * M + 2 ^ 68 + d * q ≤ D := by simp only [D, Adaptive.calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 251 := by linarith
  have r := sq_sqrt D0; have r0 := sqrt_nonneg (D / 2 ^ 251)
  have two {u w : ℝ} (u0 : 0 ≤ u) (hu : u ≤ D) (w0 : 0 ≤ w) (hw : w ≤ D) : √(u * w / 2 ^ 512) ≤ D / 2 ^ 256 :=
    root_le_self (by linarith) (by have := mul_le_mul hu hw w0 (u0.trans hu); rw [div_pow]; linarith)
  simp only [x, e, v, outsideX, outsideE, Gains.under, max_self, show max 2 1 = 2 from rfl, Mixed.mixed, Gains.quantum, Mixed.part, Mixed.collide, Mixed.factor, eSeed,
    Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num, add_zero, zero_add]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 ^ 8 * (2 ^ 21 * M + 2) + w : ℕ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 ^ 15 * (M + 2) : ℕ) := ⟨_, rfl⟩
  rw [← ht, ← hu]
  push_cast at ht hu ⊢
  have t0 : 0 ≤ t := by linarith
  have u0 : 0 ≤ u := by linarith
  clear_value D
  rw [max_eq_right (sq_nonneg _)]
  refine ⟨by clear * - q0 t0; positivity, by clear * - q0 t0; positivity, 0.18 * √(D / 2 ^ 251), _, by linarith, ?_, rfl, ?_, ?_⟩
  · clear * - q0 u0; positivity
  · have s1 : √((t + h) * (2 ^ 64 / 2 ^ 512)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s2 : √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s3 := pow_le_pow_left₀ (by clear * - q0 t0; positivity) (show √((t + h) * (2 ^ 64 / 2 ^ 512)) +
      2 * √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.003 * √(D / 2 ^ 251) by linarith) 2
    rw [mul_pow, r] at s3 ⊢
    linarith
  · have s0 : √(d * q * (1 / 2 ^ 256)) ≤ 0.177 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s1 : √(d * q * (2 ^ 64 / 2 ^ 384)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s2 : √(2 * d * (2 * q) * (2 * q + (t + h)) / 2 ^ 512) ≤ 2 * (D / 2 ^ 256) :=
      (root_le (y := d * q * (2 * q + (t + h)) / 2 ^ 512) zero_le_two (le_of_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left (two a0 (by linarith) (by linarith) (by linarith)) zero_le_two)
    have s3 := two (u := t + h) (w := 2 * q + (t + h)) (by linarith) (by linarith) (by linarith) (by linarith)
    have s4 := two (u := d * q) (w := q + (u + h)) a0 (by linarith) (by linarith) (by linarith)
    have s5 := two (u := u + h) (w := q + (u + h)) (by linarith) (by linarith) (by linarith) (by linarith)
    have s6 : √((2 * q + (4 * (2 ^ 21 * M) + 2 * w + 2 * h)) * 2 ^ 64 * (1 / 2 ^ 505)) ≤ 0.001 * √(D / 2 ^ 251) :=
      root_le (by norm_num) (by linarith)
    rw [div_eq_mul_one_div] at s4 s5
    linarith

/-! ## The join -/
theorem near_join {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (e1 : 0 ≤ e')
    (x0 : 0 ≤ x') : Near a c (x + x') (e + e') := chains.2.1 _ _ _ _ _ _ _ b0 (add_nonneg c0 e1) e0 x0 h h'
set_option exponentiation.threshold 600 in
/-- The two roots gather their terms. -/
theorem closing {p col c ε S rows low core k b x s r all x' e u y r' r'' : ℝ} (e0 : 0 ≤ ε) (S0 : 0 ≤ S) (r1 : 0 ≤ rows) (r2 : 0 ≤ low)
    (j : 0 ≤ core) (k0 : 0 ≤ k) (b0 : 0 ≤ b) (x0 : 0 ≤ x) (s0 : 0 ≤ s) (ins : b + k ≤ s ^ 2) (ins' : x + s ≤ r)
    (inner : S ≤ splitFactor * (rows + k + (√(b + low + core) + x) ^ 2)) (sum : all = rows + low) (y0 : 0 ≤ x') (f0 : 0 ≤ e)
    (u0 : 0 ≤ u) (z0 : 0 ≤ y) (coll : c = y ^ 2) (out : e + 1 / 2 ^ 257 ≤ u ^ 2) (out' : x' + y + u ≤ r' + r'')
    (wide : p ≤ (√(ε + 1 / 2 ^ 193 + (1.04 * S) ^ (4095 / 4096 : ℝ) + e) + x') ^ 2) :
    col + 1 / 2 ^ 257 + c + p ≤
      col + (√(ε + 1 / 2 ^ 193 + (1.048 * (√(all + core) + r) ^ 2) ^ (4095 / 4096 : ℝ)) + r' + r'') ^ 2 := by
  have low' := gather (c := rows + k) (y := 0) (b := b + low + core) (b' := all + core) (x' := r) (by linarith) le_rfl (by linarith) x0 s0
    (by linarith) (by linarith) (by linarith)
  rw [zero_pow two_ne_zero, add_zero] at low'
  have f : 1.04 * splitFactor ≤ 1.048 := by norm_num [splitFactor]
  have le := rpow_le_rpow (mul_nonneg (by norm_num) S0) ((mul_le_mul_of_nonneg_left (inner.trans
    (mul_le_mul_of_nonneg_left low' (sq_nonneg _))) (by norm_num : (0 : ℝ) ≤ 1.04)).trans ((mul_assoc ..).symm.trans_le
      (mul_le_mul_of_nonneg_right f (sq_nonneg _)))) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p0 := rpow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.04) S0) (4095 / 4096)
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = W at le ⊢
  generalize (1.04 * S : ℝ) ^ (4095 / 4096 : ℝ) = W' at le p0 wide
  have up := gather (c := 1 / 2 ^ 257) (b := ε + 1 / 2 ^ 193 + W' + e) (b' := ε + 1 / 2 ^ 193 + W) (by positivity) z0
    (by positivity) y0 u0 (by linarith) (add_nonneg (by positivity) (p0.trans le)) out'
  rw [add_assoc (√_), coll]
  linarith
instance {E : Evaluator} (F : Primitives E) (T N : ℕ) : Nonempty (Holding F T N) :=
  let t : Table := .above (Classical.arbitrary _)
  ⟨⟨⟨t, []⟩, fun i => ⟨⟨i, 0, 0, t, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ⟨fun _ _ => none, fun _ => [], [], []⟩⟩⟩
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own in
theorem joined : Joined := fun H E F T N A rel ε q d h M t l l' e0 right gains parts sends => by
  have part0 (k n) : 0 ≤ Mixed.part q d h k n := by unfold Mixed.part Mixed.factor; positivity
  have seed : 0 ≤ eSeed := by unfold eSeed; positivity
  have tiny : (0 : ℝ) ≤ 2 ^ 64 / 2 ^ 384 ∧ (0 : ℝ) ≤ 1 / 2 ^ 505 ∧ (0 : ℝ) ≤ (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 ∧
    (0 : ℝ) ≤ 1 / 2 ^ 250 ∧ 0 ≤ if rel then 2 ^ (1.21 : ℝ) else (1 : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by split_ifs <;> positivity⟩
  have one : forging F T N rel A ≤ 1 := by
    unfold forging; split_ifs <;> exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have col : 0 ≤ Adaptive.advCollision F T N A := ENNReal.toReal_nonneg
  unfold Adaptive.Steady.limit Adaptive.Steady.bound
  rcases le_total (2 ^ 250) (d * q + Adaptive.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le col (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨p1, p2, p3⟩ := H.profiles E F T N
  obtain ⟨o1, s1⟩ := H.fronted E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 := w1.1 (inferInstanceAs (Nonempty (Holding F T N))) A _ _ o1 gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).under id (2 ^ 14 * M + 3) = atWide (Mixed.mixed q d h) M by
    simp only [atWide, Gains.under, id, mul_zero, add_zero]] at g1
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ (inferInstanceAs (Nonempty (Holding F T N))) p1 o1 parts
  simp only [id, mul_zero, add_zero] at x1
  obtain ⟨o2, s2⟩ := H.imitated E F T N _ _ c1
  have w2 := passes _ _ _ _ _ _ _ _ _ _ _ _ p2
  have g2 : (atSums (Mixed.mixed q d h) M).Bounds _ _ := w2.1 ⟨(.above (Classical.arbitrary _), .start,
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩, [])⟩ _ _ _ o2 g1
  have c2 := w2.2.1 _ _ s2
  obtain ⟨o3, s3⟩ := H.paid E T _ _ c2
  have w3 := passes _ _ _ _ _ _ _ _ _ _ _ _ p3
  have g3 : (atSign (Mixed.mixed q d h) M).Bounds _ _ := w3.1 ⟨(.above (Classical.arbitrary _), .start, .start)⟩ _ _ _ o3 g2
  have c3 := w3.2.1 _ _ s3
  have pos := positive q d h (max · 1) (2 ^ 14 * M + 3)
  have pos3 : Sign.Positive (atSign (Mixed.mixed q d h) M) := fun _ _ _ _ u => pos _ _ _ _ u
  have m0 := H.outer E F T N A M t l l' sends rel _ gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).collide 1 (2 ^ 15 * (M + 2)) = (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) from rfl] at m0
  have m0' := H.mirrors E F T N rel A t l l'
  have m1 := H.keys E F T N rel _ t l l' _ _ pos g1 c1
  have m2 := H.gates E F T N rel _ t l l' _ _ pos g1 c1
  have m3 := H.seals E F T N rel _ t l l' _ _ pos g1 c1 (fun k n => Mixed.part q d h (max k 1) (n + k * (2 ^ 14 * M + 3))) (fun _ _ => 0) x1
    (by intro k n; exact ⟨part0 _ _, le_rfl⟩)
  have m4 := H.coins E F T N rel _ t l l' _ _ pos g1 c1
  have m6 := H.pads E F T N rel ((front F T N).run A) t l l'
  have m7 := H.joins E F T N rel ((front F T N).run A) t l l'
  have m7' := H.spares E F T N rel ((front F T N).run A) t l l'
  have m8 := Sums.smudged E T ε rel ((Wide.Steady.imitate F T N).run ((front F T N).run A)) t (l.trans l') e0 right
  have m8' := H.fetches E T rel ((Wide.Steady.imitate F T N).run ((front F T N).run A)) t (l.trans l')
  have m9 := H.chain rel _ _ _ pos3 g3 c3 (H.hinted E F T N A) (small_beside M q d h top)
  have a1 := pos 1 0 0 _ seed
  have a2 := pos 1 (56 * (2 ^ 21 * M)) 0 _ seed
  have a3 := pos 1 (2 ^ 8 * (2 ^ 21 * M + 2)) 0 (2 ^ 64 / 2 ^ 384) tiny.1
  have a4 := pos 2 (4 * (2 ^ 21 * M)) (2 ^ 64) (1 / 2 ^ 505) tiny.2.1
  have e3 : 0 ≤ (atWide (Mixed.mixed q d h) M).hideE 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 384) + 0 +
      max 0 ((atWide (Mixed.mixed q d h) M).search 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 512)) +
      (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg a3.2.2.2 le_rfl) (le_max_left ..)) tiny.2.2.1) tiny.2.2.2.1
  have near := near_join (near_join (near_join m1 m2 (chance_nonneg ..) (chance_nonneg ..) a1.2.2.2 a2.2.2.2 a2.2.2.1) m3
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg a1.2.2.2 a2.2.2.2) e3 (add_nonneg a3.2.2.1 (part0 ..))) m4
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg (add_nonneg a1.2.2.2 a2.2.2.2) e3) a4.2.1 a4.1
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := inside M q d h
  obtain ⟨y0, f0, u, y, u0, z0, coll, out, out'⟩ := outside M q d h 0 (2 ^ 14 * M + 3) (Nat.zero_le _) (by omega)
  have r1 : 0 ≤ Signer.advOpening rel (Adaptive.Steady.central F T N A) + Signer.advCircular rel (Adaptive.Steady.central F T N A) :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have r2 : 0 ≤ Signer.advGenerator rel (Adaptive.Steady.central F T N A) + Signer.advLock rel (Adaptive.Steady.central F T N A) :=
    add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have j := rejection_nonneg (core := (if rel then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery rel (Adaptive.Steady.central F T N A))
    (mul_nonneg tiny.2.2.2.2 ENNReal.toReal_nonneg)
  have k0 : 0 ≤ Actual.proved.eK := rpow_nonneg zero_le_two _
  have S0 := chance_nonneg (Signer.sign caps engine rel) ((Sums.toSign E T).run ((Wide.Steady.imitate F T N).run ((front F T N).run A)))
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  dsimp only
  rw [← f3]
  refine m0.trans (closing e0 S0 r1 r2 j k0 b0 x0 s0 ins ins' (m8'.trans m9) (by unfold Signer.machinery; ring) y0 f0 u0 z0 coll out out'
    (m0'.trans (chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left (m6.trans (m7.trans (m7'.trans m8))) _) le_rfl near))))
end Graupel.Falls.Steady
