import MoulinUnaided.Proof.Quantum.Solvers
import MoulinUnaided.Proof.Composed
/-! # The bound against quantum adversaries -/
noncomputable section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
variable {Q : Caps} (C : Finset ℕ) {𝒜 : Forger Q} {q d h M : ℕ}

/-- Up to the added terms, a forger wins as often as the circuit does in the game on `μ`. -/
theorem to_mu (on : Online) (ideal : IdealSigner.Quantum) {α} (u : Inside Q 𝒜 α q d h M) :
    forgery Q C 𝒜.shadow ≤ (IdealSigner.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
  obtain ⟨h1, range, counts, cap⟩ := u
  have m := (ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)).2.2
  have o := on Q C 𝒜.shadow h1
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl, chance_alike _ (circuit_alike C counts)] at o
  unfold added gains
  linarith
theorem checks_le (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22) (hb : Q.batches ≤ 2 ^ 55) (ha : Q.attempts ≤ 2 ^ 60) :
    Q.checks ≤ 3 / 2 ^ 73 := by
  have r : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hr
  have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast hb
  have a : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have c : Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / 16476570255361 ^ 3 := by
    rw [Caps.checks, h1, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  exact c.trans (by norm_num)
theorem sqrt_le_of {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, h⟩
set_option exponentiation.threshold 600 in
theorem sizes (u : Sized Q q d h M) : (gains q d h M).collide 1 (64 * (96 * M + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 80 ∧
    searched q d h M ≤ 1 / 2 ^ 228 := by
  obtain ⟨-, -, -, -, hd, hq, hM⟩ := u
  have c : (q : ℝ) + (h + 462 * M : ℕ) ≤ 2 ^ 141 := by exact_mod_cast (show q + (h + 462 * M) ≤ 2 ^ 141 by omega)
  have e : (d : ℝ) + (h + 462 * M : ℕ) ≤ 2 ^ 141 := by exact_mod_cast (show d + (h + 462 * M) ≤ 2 ^ 141 by omega)
  have n : ((64 * (96 * M + 2) : ℕ) : ℝ) ≤ 2 ^ 141 := by exact_mod_cast (show 64 * (96 * M + 2) ≤ 2 ^ 141 by omega)
  have hq' : (q : ℝ) ≤ 2 ^ 140 := by exact_mod_cast (show q ≤ 2 ^ 140 by omega)
  have hd' : (d : ℝ) ≤ 2 ^ 140 := by exact_mod_cast (show d ≤ 2 ^ 140 by omega)
  simp only [searched, gains, Gains.quantum, Nat.cast_one, mul_one, one_mul, show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
  have h0 : (0 : ℝ) ≤ (h + 462 * M : ℕ) := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ (64 * (96 * M + 2) : ℕ) := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  generalize ((64 * (96 * M + 2) : ℕ) : ℝ) = N at *
  generalize ((h + 462 * M : ℕ) : ℝ) = H at *
  constructor
  · have s : √(2 * (d + H) * (q + H)) ≤ 2 ^ 142 := sqrt_le_of (by positivity) <|
      (mul_le_mul (mul_le_mul_of_nonneg_left e zero_le_two) c (by positivity) (by positivity)).trans (by norm_num)
    have t : (2 * √(2 * (d + H) * (q + H)) + N) ^ 2 ≤ (2 ^ 144) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have v : (q + H + N) * (1 / 2 ^ 512 : ℝ) ≤ 2 ^ 142 * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul t v (by positivity) (by positivity)).trans (by norm_num)
  · have s : √((N + H) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 185 := sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (show N + H ≤ 2 ^ 142 by linarith) (by positivity)).trans (by norm_num)
    have t : √(d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 116 := sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (mul_le_mul hd' hq' q0 (by positivity)) (by positivity)).trans (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add s (mul_le_mul_of_nonneg_left t zero_le_two)) 2).trans (by norm_num)
theorem added_le (u : Sized Q q d h M) : added Q q d h M + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71 :=
  (add_le_add (add_le_add (sizes u).1 (checks_le u.1 u.2.1 u.2.2.1 u.2.2.2.1)) le_rfl).trans (by norm_num)
theorem small : Small := fun _ _ _ _ _ u => ⟨(le_add_of_nonneg_right (by positivity)).trans (added_le u), (sizes u).2⟩

theorem composes_of (on : Online) : Composes := fun ideal => by
  refine ⟨fun Q C 𝒜 α q d h M u => ?_, fun stock Q C 𝒜 α q d h M pre S N L u l l' => ?_, fun figure Q C 𝒜 q d h M z u => ?_⟩
  · have m := to_mu C on ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    obtain ⟨f, l, -⟩ := ideal Q.signer α _ _ _ _ _ range (circuit_caps C counts) (circuit_sends C counts) (by omega)
    exact ⟨m.trans (add_le_add l le_rfl), m.trans (add_le_add f le_rfl)⟩
  · have m := to_mu C on ideal u
    obtain ⟨-, range, counts, cap⟩ := u
    exact m.trans (add_le_add (stock Q.signer α _ _ _ _ _ pre S N L range (circuit_caps C counts) (circuit_sends C counts)
      (by omega) l l') le_rfl)
  · have a := added_le z
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_mu C on ideal ⟨h1, range, u, by omega⟩
    obtain ⟨f, l⟩ := figure Q.signer _ _ _ _ _ range hr (circuit_caps C u) (circuit_sends C u) hd (by omega)
    exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Quantum
