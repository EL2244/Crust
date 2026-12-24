import Block.Proof.Quantum.Solvers
import Block.Proof.Composed
import Common.LowBits.Main
/-! # The bound against quantum adversaries -/
noncomputable section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open MoulinUnaided.Quantum (chance_alike)
open MoulinTracked.Signer (Kit Loss Holds lines18)

section
variable {Q : Caps} {q d h M : ℕ}
theorem sqrt_le_of {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
/-- Both terms, from bounds on the counts. -/
theorem terms {x y z u v : ℕ} {r s s' : ℝ} (e : d + (h + 462 * M) ≤ x) (f : q + (h + 462 * M) ≤ y) (n : 64 * (48 * M + 2) + (h + 462 * M) ≤ z)
    (hd : d ≤ u) (hq : q ≤ v) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (s0' : 0 ≤ s') (hr : 2 * (x : ℝ) * y ≤ r ^ 2) (hs : (z : ℝ) * (1 / 2 ^ 512) ≤ s ^ 2)
    (hs' : (u : ℝ) * v * (1 / 2 ^ 512) ≤ s' ^ 2) :
    (gains q d h M).collide 1 (64 * (48 * M + 2)) (1 / 2 ^ 512) ≤ (2 * r + z) ^ 2 * ((y + z) * (1 / 2 ^ 512)) ∧
    searched q d h M ≤ (s + 2 * s') ^ 2 := by
  have e' : (d : ℝ) + (h + 462 * M : ℕ) ≤ x := by exact_mod_cast e
  have f' : (q : ℝ) + (h + 462 * M : ℕ) ≤ y := by exact_mod_cast f
  have n' : ((64 * (48 * M + 2) : ℕ) : ℝ) + (h + 462 * M : ℕ) ≤ z := by exact_mod_cast n
  have hd' : (d : ℝ) ≤ u := by exact_mod_cast hd
  have hq' : (q : ℝ) ≤ v := by exact_mod_cast hq
  simp only [searched, gains, Gains.quantum, Nat.cast_one, mul_one, one_mul, show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
  have h0 : (0 : ℝ) ≤ (h + 462 * M : ℕ) := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ (64 * (48 * M + 2) : ℕ) := Nat.cast_nonneg _
  generalize ((64 * (48 * M + 2) : ℕ) : ℝ) = N at *
  generalize ((h + 462 * M : ℕ) : ℝ) = H at *
  constructor
  · have a : √(2 * (d + H) * (q + H)) ≤ r := sqrt_le_of r0 <|
      (mul_le_mul (mul_le_mul_of_nonneg_left e' zero_le_two) f' (by positivity) (by positivity)).trans hr
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity) (by positivity)
  · have a : √((N + H) * (1 / 2 ^ 512)) ≤ s := sqrt_le_of s0 ((mul_le_mul_of_nonneg_right n' (by positivity)).trans hs)
    have b : √(d * q * (1 / 2 ^ 512)) ≤ s' := sqrt_le_of s0' <|
      (mul_le_mul_of_nonneg_right (mul_le_mul hd' hq' (by positivity) (by positivity)) (by positivity)).trans hs'
    exact pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2
set_option exponentiation.threshold 600 in
theorem sizes (u : Sized Q q d h M) : (gains q d h M).collide 1 (64 * (48 * M + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 78 ∧
    searched q d h M ≤ 1 / 2 ^ 228 := by
  obtain ⟨-, -, -, -, ⟨hd, hq, hM⟩ | ⟨hq, hd, hh, hM⟩⟩ := u
  · obtain ⟨a, b⟩ := terms (q := q) (d := d) (h := h) (M := M) (x := 2 ^ 141) (y := 2 ^ 141) (z := 2 ^ 142) (u := 2 ^ 140) (v := 2 ^ 140)
      (r := 2 ^ 142) (s := 1 / 2 ^ 185) (s' := 1 / 2 ^ 116) (by omega) (by omega) (by omega) (by omega) (by omega) (by positivity)
      (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩
  · obtain ⟨a, b⟩ := terms (q := q) (d := d) (h := h) (M := M) (x := 2 ^ 66) (y := 2 ^ 181) (z := 2 ^ 68) (u := 2 ^ 64) (v := 2 ^ 180)
      (r := 2 ^ 124) (s := 1 / 2 ^ 222) (s' := 1 / 2 ^ 134) (by omega) (by omega) (by omega) hd hq (by positivity)
      (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩
theorem added_le (u : Sized Q q d h M) : added Q q d h M ≤ 1 / 2 ^ 71 :=
  (add_le_add (sizes u).1 (checks_le Q u.1 u.2.1 u.2.2.1 u.2.2.2.1)).trans (by norm_num)
theorem cubic_le : 8 * (q + h : ℝ) ^ 3 / 2 ^ 512 ≤ added Q q q h M := by
  have c : 0 ≤ Q.checks := by unfold Caps.checks; positivity
  simp only [added, gains, Gains.quantum, Nat.cast_one, mul_one, one_mul, show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
  have h0 : (h : ℝ) ≤ (h + 462 * M : ℕ) := by exact_mod_cast Nat.le_add_right ..
  have n0 : (0 : ℝ) ≤ (64 * (48 * M + 2) : ℕ) := Nat.cast_nonneg _
  generalize ((64 * (48 * M + 2) : ℕ) : ℝ) = N at *
  generalize ((h + 462 * M : ℕ) : ℝ) = H at *
  have x0 : (0 : ℝ) ≤ q + h := by positivity
  have x1 : (q + h : ℝ) ≤ q + H := by linarith
  have r0 := Real.sqrt_nonneg (2 * (q + H) * (q + H))
  have r2 : √(2 * (q + H) * (q + H)) ^ 2 = 2 * (q + H) * (q + H) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  generalize √(2 * (q + H) * (q + H)) = r at *
  have a : 8 * (q + h : ℝ) ^ 2 ≤ (2 * r + N) ^ 2 := by nlinarith
  have := mul_le_mul a (mul_le_mul_of_nonneg_right (show (q + h : ℝ) ≤ q + H + N by linarith) (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity))
    (by positivity) (by positivity)
  exact (show _ = 8 * (q + h : ℝ) ^ 2 * ((q + h) * (1 / 2 ^ 512)) by ring).trans_le (le_add_of_le_of_nonneg this c)
end
set_option exponentiation.threshold 600 in
theorem cubic : Cubic := fun Q q h M => by
  have up {x : ℕ} (l : x ≤ q + h) : 8 * (x : ℝ) ^ 3 / 2 ^ 512 ≤ added Q q q h M := by
    have : (x : ℝ) ≤ q + h := by exact_mod_cast l
    exact le_trans (by gcongr) cubic_le
  exact ⟨cubic_le, fun l => le_trans (by norm_num) (up l), fun l => lt_of_lt_of_le (by norm_num) (up l)⟩
theorem cone_large {x y : ℝ} {m k n j : ℕ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : 1 / 2 ≤ 1 - m * x) (hn : n ≤ m * (k * j)) (hy : 2 ^ k ≤ y) :
    1 < 12 * y ^ j * (1 - x) ^ n := by
  have half : 1 / 2 ≤ (1 - x) ^ m := h.trans (by simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) m)
  have a : (1 / 2 : ℝ) ^ (k * j) ≤ (1 - x) ^ n := (pow_le_pow_left₀ (by norm_num) half _).trans (by
    rw [← pow_mul]; exact pow_le_pow_of_le_one (by linarith) (by linarith) hn)
  have b : (2 : ℝ) ^ (k * j) ≤ y ^ j := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hy _
  have c := mul_le_mul b a (by positivity) (le_trans (by positivity) b)
  rw [← mul_pow, show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_pow] at c
  rw [mul_assoc]; linarith
theorem probing : Probing := by
  refine ⟨cone_large (m := 12500000) (k := 45) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have := mul_le_mul_of_nonneg_left (show _ ≤ _ from LowBits.Main.total) zero_le_two
  exact (add_le_add this le_rfl).trans (by norm_num)
theorem small : Small := fun _ _ _ _ _ u => ⟨added_le u, (sizes u).2⟩

/-- Up to the added terms, a forger wins as often as the circuit does in the game on `μ`. -/
theorem to_mu [Kit] {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ} (on : Online) {cap l} (ideal : Holds cap l) {α}
    (hc : cap Q.signer) (u : Inside Q 𝒜 α q d h M) :
    forgery Q C 𝒜.shadow ≤ (MoulinTracked.Signer.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, a1, a2, counts, room⟩ := u
  have m := ((ideal Q.signer α hc a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := on Q C 𝒜.shadow h1
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl, chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem composes_of (on : Online) : Composes := by
  intro _ cap l ideal Q C 𝒜 α q d h M hc u
  have m := to_mu C on ideal hc u
  obtain ⟨-, a1, a2, counts, room⟩ := u
  obtain ⟨f, t, -⟩ := (ideal Q.signer α hc a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  exact ⟨⟨m.trans (add_le_add t le_rfl), m.trans (add_le_add f le_rfl)⟩, fun x y z pre S N L b b' =>
    m.trans (add_le_add (MoulinTracked.Signer.Main.at_stock cap l ideal Q.signer α _ _ _ _ _ pre S N L hc x y z a1 a2 (circuit_caps C counts)
      (circuit_sends C counts) (by omega) b b') le_rfl)⟩
theorem both_of (h : Composes) [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) (x : 1 ≤ l.a) (y : 0 ≤ l.c)
    (z : 0 ≤ l.e) : Secure N l ∧ AtStock N l :=
  ⟨fun Q C 𝒜 α q d n M r u => (h _ _ ideal Q C 𝒜 α q d n M r u).1, fun Q C 𝒜 α q d n M r u => (h _ _ ideal Q C 𝒜 α q d n M r u).2 x y z⟩
theorem lines_of (h : Composes) (w : WideSigner) : Lines ∧ LinesAtStock :=
  have a := @both_of h lines18 _ _ MoulinTracked.Signer.Main.lines18.1 (by norm_num) (by norm_num) (by norm_num)
  have a' := @both_of h lines18 _ _ MoulinTracked.Signer.Main.lines18.2 (by norm_num) (by norm_num) (by norm_num)
  have b := @both_of h wide18 _ _ w.1 (by norm_num) (by norm_num) (by norm_num)
  have b' := @both_of h wide18 _ _ w.2 (by norm_num) (by norm_num) (by norm_num)
  ⟨⟨⟨a.1, a'.1⟩, b.1, b'.1⟩, ⟨a.2, a'.2⟩, b.2, b'.2⟩
set_option exponentiation.threshold 5000 in
theorem inNumbers_of [kit : Kit] {N a E : ℕ} {c k p : ℝ} (H : Secure N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers N k p E :=
  fun Q C 𝒜 q d h M hN z u => by
  have s := (sizes z).2
  obtain ⟨h1, hr, -, ha, z⟩ := z
  obtain ⟨t, f⟩ := H Q C 𝒜 4096 q d h M ⟨hN, ha⟩ ⟨h1, by norm_num, by norm_num, u, by omega⟩
  have e0 : 0 ≤ added Q q d h M := add_nonneg (by simp only [gains, Gains.quantum]; positivity) (by unfold Caps.checks; positivity)
  have one : forgery Q C 𝒜.shadow ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ MoulinTracked.Signer.toForgery Q.signer (circuit Q C 𝒜 h M).shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s0 : 0 ≤ searched q d h M := sq_nonneg _
  have s1 : searched q d h M + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 227 := (add_le_add s le_rfl).trans (by norm_num)
  have last {Y : ℝ} (l : MoulinTracked.Signer.toForgery Q.signer (circuit Q C 𝒜 h M).shadow ≤ Y) := sub_le_iff_le_add.1
    (MoulinTracked.Signer.bound_figure (w := forgery Q C 𝒜.shadow - added Q q d h M) (Z := Y + 1 / 2 ^ 227) hr a1 c1 hE hk p0 hp (by linarith)
      (add_nonneg (add_nonneg f0 s0) (by positivity)) (by rw [add_assoc]; exact add_le_add l s1) (sub_le_iff_le_add.2 f))
  exact ⟨last le_rfl, sub_le_iff_le_add.1 (MoulinTracked.Signer.bound_figure (w := forgery Q C 𝒜.shadow - added Q q d h M) hr a1 c1 hE hk p0 hp
    (by linarith) (MoulinTracked.Signer.positive _ _) le_rfl (sub_le_iff_le_add.2 t)),
    fun pre S N L l l' => last (MoulinTracked.Signer.Main.to_stock _ _ pre S N L l l')⟩
theorem figure_of (h : Lines) : Figure :=
  ⟨⟨@inNumbers_of lines18 _ _ _ _ _ _ h.1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_of lines18 _ _ _ _ _ _ h.1.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers_of wide18 _ _ _ _ _ _ h.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_of wide18 _ _ _ _ _ _ h.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
theorem classical_of [Kit] {N : ℕ} {l : Loss} (H : Block.Secure N l) (x : 1 ≤ l.a) (y : 0 ≤ l.c) (z : 0 ≤ l.e) : ClassicalAtStock N l :=
  fun Q C A α n M pre S probes L r w a b => (H Q C A α n M r.1 r.2 w).2.trans (add_le_add (MoulinTracked.Signer.bound_mono x y z _ w.2.1
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by unfold hashed; positivity))
    (add_le_add (MoulinTracked.Signer.Main.to_stock _ _ pre S probes L a b) le_rfl)) le_rfl)
theorem classicalLines (a : Block.Lines) (b : WideLines) : ClassicalLines :=
  ⟨⟨@classical_of lines18 _ _ a.1 (by norm_num) (by norm_num) (by norm_num), @classical_of lines18 _ _ a.2 (by norm_num) (by norm_num) (by norm_num)⟩,
    @classical_of wide18 _ _ b.1 (by norm_num) (by norm_num) (by norm_num), @classical_of wide18 _ _ b.2 (by norm_num) (by norm_num) (by norm_num)⟩
end Block.Quantum
