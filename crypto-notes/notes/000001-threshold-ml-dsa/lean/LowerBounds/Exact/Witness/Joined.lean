import LowerBounds.Exact.Witness.KeyOnly
import Common.KeyOnly.Main
import Common.Hops.Main
/-! # One stock attempt, joined to the reductions to key-only forgery

The signer `once` answers at most `2^70` attempts, and the adversary calls the hash at most `2^128` times. The game opens
every attempt. What the reduction loses beside key-only forgery and collisions is under `2^-161`. -/
noncomputable section
namespace LowerBounds.Exact.Once
open Classical Common Common.KeyOnly

def caps : Caps := ⟨2 ^ 70, 1, 1 / 2 ^ 6141⟩
theorem near_add {p r x e : ℝ} (h : Near p r x e) (p0 : 0 ≤ p) (p1 : p ≤ 1) (r0 : 0 ≤ r + e) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    p ≤ r + e + 3 * x := by
  rcases le_total 1 (r + e) with a | a
  · linarith
  · have s := Real.sqrt_le_one.2 a
    have := pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2
    rw [Real.sq_sqrt p0, add_sq, Real.sq_sqrt r0] at this
    nlinarith [Real.sqrt_nonneg (r + e)]
theorem pr_le (p : P Prop) : Pr p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
/-- The gains of reprogramming are small for `n` calls of the relay. -/
def Slight (v : Gains) (n : ℕ) : Prop := (0 ≤ v.freshX 1 n caps.Q caps.ε ∧ v.freshX 1 n caps.Q caps.ε ≤ 1 / 2 ^ 200) ∧
  0 ≤ v.freshE 1 n caps.Q caps.ε ∧ v.freshE 1 n caps.Q caps.ε ≤ 1 / 2 ^ 400
set_option exponentiation.threshold 600 in
theorem product {s : ℝ} (s0 : 0 ≤ s) (h : s ≤ 2 ^ 130) :
    0 ≤ s * (caps.Q : ℕ) * caps.ε ∧ s * (caps.Q : ℕ) * caps.ε ≤ 1 / 2 ^ 400 := by
  have e : caps.ε ≤ 1 / 2 ^ 600 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have e0 : 0 ≤ caps.ε := one_div_nonneg.2 (by positivity)
  have q : ((caps.Q : ℕ) : ℝ) = 2 ^ 70 := by norm_num [caps]
  rw [q]
  generalize caps.ε = ε at e e0
  exact ⟨by positivity, (mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity)) e e0 (by positivity)).trans (by norm_num)⟩
theorem slight_counted {q n : ℕ} (hq : q ≤ 2 ^ 128) (hn : n ≤ 2 ^ 128) : Slight (.counted q) n := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have b : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  exact ⟨⟨le_rfl, by show (0 : ℝ) ≤ _; positivity⟩, product (by positivity) (by push_cast; linarith)⟩
set_option exponentiation.threshold 400 in
theorem slight_quantum {q d h n : ℕ} (hq : q + h ≤ 2 ^ 128) (hn : n ≤ 2 ^ 128) : Slight (.quantum q d h) n := by
  have a : (q + h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have b : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have := product (s := (1 : ℕ) * q + (n + (1 : ℕ) * h)) (by positivity) (by push_cast; linarith)
  exact ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by positivity, this.2.trans (by norm_num)⟩⟩, this⟩
variable (A : KeyOnly.Forger (once caps)) {N : ℕ} (sends : Sends Sum.isLeft (fun _ : Unit => A) N)
  {v : Gains} (bounds : v.Bounds Sum.isLeft fun _ : Unit => A)
include sends bounds
set_option exponentiation.threshold 512 in
theorem ordinary_le (c0 : 0 ≤ v.collide 1 (N * (4 * 2) + 3) (1 / 2 ^ 512)) (slight : Slight v (((1 + 2) * 2 + 7) * (N + 2))) :
    Pr (gameAll (once caps) caps A) ≤ World.rom.nma65 true (toNma (once caps) A) +
      v.collide 1 (N * (4 * 2) + 3) (1 / 2 ^ 512) + (1 / 2 ^ 161 - 1 / 2 ^ 164) := by
  obtain ⟨close, -, light, -, -, -, bad⟩ := stock_attempt_fits caps (1 / 2 ^ 232) (by positivity) (by norm_num) le_rfl le_rfl
  obtain ⟨-, -, -, fresh, -, -, bad'⟩ := stock_attempt_fits caps 1 one_pos le_rfl le_rfl le_rfl
  have n0 : 0 ≤ World.rom.nma65 true (toNma (once caps) A) := ENNReal.toReal_nonneg
  have s0 : 0 ≤ spoilt (once caps) (Good (1 / 2 ^ 232)) := ENNReal.toReal_nonneg
  have q : ((caps.Q : ℕ) : ℝ) = 2 ^ 70 := by norm_num [caps]
  have h := forgery_to_key_only (once caps) caps Stock.key _ _ 1 _ A v N 2
    (fun s hs => by obtain rfl := List.mem_singleton.1 hs; exact ⟨one_pos, one_pos, le_rfl, by positivity⟩) close zero_le_one
    (fun _ => by simp [once]) (one_div_nonneg.2 (by positivity)) light sends bounds (by positivity) le_rfl
  obtain ⟨⟨x0, x1⟩, e0, e1⟩ := slight
  simp only [chain, Real.rpow_one, one_mul, q] at h
  have := near_add h ENNReal.toReal_nonneg (pr_le _) (add_nonneg (by positivity) e0) x0 (x1.trans (by norm_num))
  have u := (no_test_on_attempts _ _ _ A fresh).1
  change _ ≤ _ + v.freshE 1 (((1 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε + 3 * v.freshX 1 (((1 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε at this
  norm_num at bad bad' x1 e1 this ⊢
  linarith
set_option exponentiation.threshold 512 in
theorem released_le (c0 : 0 ≤ v.collide 1 (N * (2 * (1 + 2 + 3)) + 3) (1 / 2 ^ 512))
    (slight : Slight v (((1 + 2) * 2 + 7) * (N + 2))) (slight' : Slight v (((1 + 2 + 2) * 2 + 7) * (N + 2))) :
    Pr (strictAll (once caps) caps (fun st m w => (m, w) ∈ st) A) ≤ World.rom.nma65 true (toNmaStrict caps (sparing caps) A) +
      v.collide 1 (N * (2 * (1 + 2 + 3)) + 3) (1 / 2 ^ 512) + (1 / 2 ^ 161 - 1 / 2 ^ 164) := by
  obtain ⟨-, close, light, -, calls, -, bad⟩ :=
    stock_attempt_fits caps (1 / 2 ^ 232) (by positivity) (by norm_num) le_rfl le_rfl
  obtain ⟨-, -, -, fresh, -, fit, bad'⟩ := stock_attempt_fits caps 1 one_pos le_rfl le_rfl le_rfl
  have n0 : 0 ≤ World.rom.nma65 true (toNmaStrict caps (sparing caps) A) := ENNReal.toReal_nonneg
  have s0 : 0 ≤ spoilt (once caps) (Good (1 / 2 ^ 232)) := ENNReal.toReal_nonneg
  have s1 : 0 ≤ spoilt (once caps) (Good 1) := ENNReal.toReal_nonneg
  have q : ((caps.Q : ℕ) : ℝ) = 2 ^ 70 := by norm_num [caps]
  obtain ⟨⟨x0, x1⟩, e0, e1⟩ := slight
  obtain ⟨⟨x0', x1'⟩, e0', e1'⟩ := slight'
  set x' := v.freshX 1 (((1 + 2 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε
  set r := World.rom.nma65 true (toNmaStrict caps (sparing caps) A) + spoilt (once caps) (Good 1) +
    v.collide 1 (N * (2 * (1 + 2 + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
    v.freshE 1 (((1 + 2 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε with hr
  have r0 : 0 < r := by positivity
  have one := pr_le (strictAll (once caps) caps (fun st m w => (m, w) ∈ st) A)
  rcases le_total 1 r with big | small
  · norm_num at bad' e1' hr ⊢; linarith
  have y : (√r + x') ^ 2 ≤ r + 3 * x' := by
    have := Real.sqrt_le_one.2 small
    have : x' ≤ 1 := x1'.trans (by norm_num)
    rw [add_sq, Real.sq_sqrt r0.le]; nlinarith [Real.sqrt_nonneg r]
  have h := released_to_key_only (once caps) caps (sparing caps) _ Stock.key _ (Good 1) _ 1 (r + 3 * x') A v N 2
    (fun s hs => by obtain rfl := List.mem_singleton.1 hs; exact ⟨one_pos, one_pos, le_rfl, by positivity⟩) close zero_le_one
    (fun _ => by simp [once]) (one_div_nonneg.2 (by positivity)) light.step calls (fun _ _ => trivial) fit sends bounds
    (by positivity) ((one_mul _).trans_le y)
  simp only [chain, Real.rpow_one, one_mul, q] at h
  have := near_add h ENNReal.toReal_nonneg (pr_le _) (add_nonneg (by positivity) e0) x0 (x1.trans (by norm_num))
  have u := (no_test_on_attempts _ _ _ A fresh).2 fun st m w => (m, w) ∈ st
  change _ ≤ _ + v.freshE 1 (((1 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε + 3 * v.freshX 1 (((1 + 2) * 2 + 7) * (N + 2)) caps.Q caps.ε at this
  norm_num at bad bad' x1 e1 x1' e1' hr this ⊢
  linarith
omit sends bounds
set_option exponentiation.threshold 512 in
theorem collide_counted {q n : ℕ} (hq : q ≤ 2 ^ 128) (hn : n ≤ 2 ^ 128) (h1 : 1 ≤ n) :
    0 ≤ (Gains.counted q).collide 1 n (1 / 2 ^ 512) ∧ (Gains.counted q).collide 1 n (1 / 2 ^ 512) ≤ 1 / 2 ^ 164 := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have b : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have c : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have d : (0 : ℝ) ≤ q + n - 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have e : (q + n : ℝ) * (q + n - 1) ≤ 2 ^ 129 * 2 ^ 129 := mul_le_mul (by linarith) (by linarith) d (by positivity)
  simp only [Gains.counted, Nat.cast_one, one_mul]
  exact ⟨by positivity, by norm_num at e ⊢; linarith⟩
/-- **The pieces join at the figure `2^-161`,** in the ordinary game and in the game where a release excuses its own
commitment alone. The adversary sends at most `2^100` messages. With `2^128` classical calls the whole loss is under
`2^-161`. With `q` quantum calls in `d` layers and `h` classical ones, `2^128` in all, the term for collisions stands beside it. -/
theorem wide_joined (A : KeyOnly.Forger (once caps)) (N q d h : ℕ) (hN : N ≤ 2 ^ 100) (hq : q + h ≤ 2 ^ 128)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) N) :
    let won := Pr (gameAll (once caps) caps A)
    let won' := Pr (strictAll (once caps) caps (fun st m w => (m, w) ∈ st) A)
    let ko := World.rom.nma65 true (toNma (once caps) A)
    let ko' := World.rom.nma65 true (toNmaStrict caps (sparing caps) A)
    (Law.Calls Sum.isLeft A q → won ≤ ko + 1 / 2 ^ 161 ∧ won' ≤ ko' + 1 / 2 ^ 161) ∧
    ((Gains.quantum q d h).Bounds Sum.isLeft (fun _ : Unit => A) →
      won ≤ ko + (Gains.quantum q d h).collide 1 (N * 8 + 3) (1 / 2 ^ 512) + 1 / 2 ^ 161 ∧
      won' ≤ ko' + (Gains.quantum q d h).collide 1 (N * 12 + 3) (1 / 2 ^ 512) + 1 / 2 ^ 161) := by
  have hn : ((1 + 2) * 2 + 7) * (N + 2) ≤ 2 ^ 128 := by omega
  have hn' : ((1 + 2 + 2) * 2 + 7) * (N + 2) ≤ 2 ^ 128 := by omega
  have hq' := (Nat.le_add_right q h).trans hq
  refine ⟨fun calls => ?_, fun bounds => ?_⟩
  · have bounds := (Hop.meets _ _ _ _ _).1 (fun _ : Unit => A) q fun _ => calls
    have c := collide_counted (n := N * (4 * 2) + 3) hq' (by omega) (by omega)
    have c' := collide_counted (n := N * (2 * (1 + 2 + 3)) + 3) hq' (by omega) (by omega)
    exact ⟨by linarith [ordinary_le A sends bounds c.1 (slight_counted hq' hn), c.2],
      by linarith [released_le A sends bounds c'.1 (slight_counted hq' hn) (slight_counted hq' hn'), c'.2]⟩
  · have less (a : ℝ) : a + (1 / 2 ^ 161 - 1 / 2 ^ 164) ≤ a + 1 / 2 ^ 161 := add_le_add_right (sub_le_self _ (by positivity)) _
    exact ⟨(ordinary_le A sends bounds (by simp only [Gains.quantum]; positivity) (slight_quantum hq hn)).trans (less _),
      (released_le A sends bounds (by simp only [Gains.quantum]; positivity) (slight_quantum hq hn)
        (slight_quantum hq hn')).trans (less _)⟩
end LowerBounds.Exact.Once
