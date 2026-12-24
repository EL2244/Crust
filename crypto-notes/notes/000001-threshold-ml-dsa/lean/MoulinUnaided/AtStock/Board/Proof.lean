import MoulinUnaided.AtStock.Board.Statement
import MoulinUnaided.Refused.Late.Proof
import MoulinUnaided.Refused.Forms.Proof
import MoulinUnaided.Refused.Main
/-! # The classical terms beside the ending of the quantum claims -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.AtStock.Board
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (bound)

theorem hashed_cast (h M : ℕ) : ((1 : ℕ) : ℝ) * ((h + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed h M := by
  unfold hashed; push_cast; ring
theorem search_eq (h M : ℕ) : (Gains.quantum 0 0 (h + 462 * M)).search 1 (64 * (96 * M + 2)) (1 / 2 ^ 512) = hashed h M / 2 ^ 512 := by
  simp only [Gains.quantum, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
  rw [Real.sq_sqrt (by positivity), add_comm, hashed_cast, mul_one_div]
theorem collide_eq (Q : Caps) (h M : ℕ) :
    (Gains.counted (h + 462 * M)).collide 1 (64 * (96 * M + 2)) (1 / 2 ^ 512) + Q.checks = Q.extra h M := by
  simp only [Gains.counted, hashed_cast, mul_one_div, Caps.extra]
theorem calls {I Q α : Type} {R : Q → Type} {A : Attacker I Q R α} {o n} (c : A.Caps o 1 0 0 n) (i) : Law.Calls o (A.shadow i) n := by
  simpa using c.calls i
/-- From the game on messages around a circuit with no quantum call to the stock signer. -/
theorem ending {Q : Caps} {C 𝒜 α h M} (range : IdealSigner.Range Q.signer α) (counts : Quantum.Counts Q 𝒜 0 0 h M) (cap : h + 558 * M ≤ 2 ^ 256)
    (pre S N L) (l : 814 ≤ L) (l' : L ≤ 2 ^ 64) : (IdealSigner.game Q.signer .message).chance (Quantum.circuit Q C 𝒜 h M).shadow + Q.checks ≤
    bound Q.resharings Q.attempts α (IdealSigner.toStock Q.signer (Quantum.circuit Q C 𝒜 h M).shadow pre S N L + hashed h M / 2 ^ 512) + Q.extra h M := by
  have c := Quantum.circuit_caps C counts; have s := Quantum.circuit_sends C counts
  have m := (IdealSigner.secure_classical Q.signer α _ _ _ range (calls c) s (by omega)).2.2
  have e := IdealSigner.at_stock Q.signer α _ _ _ _ _ pre S N L range c s (by omega) l l'
  rw [search_eq] at e
  rw [← collide_eq, ← add_assoc]
  exact add_le_add (m.trans (add_le_add e le_rfl)) le_rfl
theorem single : Single := fun Q C 𝒜 α h M pre S N L ⟨h1, range, counts, cap⟩ l l' => by
  have o := onlineBorn Q C 𝒜.shadow h1
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl, Quantum.chance_alike _ (Quantum.circuit_alike C counts)] at o
  have e := o.trans (ending range counts (by omega) pre S N L l l')
  exact ⟨(Refused.online Q C _).1.trans e, e⟩
open MoulinUnaided.Quantum Lists in
theorem listed : Listed := fun Q C 𝒜 f α h M pre S N L h1 range c u cap l l' => by
  have counts := (unlisted_counts Q C 𝒜 f 0 0 h M c u).1
  have o := (Lists.toCore_holdsBorn Q C 𝒜.shadow h1).trans (Core.simulated Q _)
  rw [show Core.simulator Q (toCore Q C (unlist C 𝒜.shadow)) = reduction Q C (unlist C 𝒜.shadow) from rfl,
    chance_alike (B := (circuit Q C (unlisted Q C 𝒜 f h M) (h + M) (64 * M)).shadow) _ fun i => .trans (by
      rw [code_run, code_run]; exact Alike.bind_left (Alike.serve_left (like C f c u _) _ _) _) (circuit_alike C counts i)] at o
  have e := o.trans (ending range counts cap pre S N L l l')
  exact ⟨(lateLarger.2.2 Q C _).trans e, e⟩
open Released.Quantum in
theorem late : Late := fun Q C 𝒜 α h M pre S N L ⟨h1, range, counts, cap⟩ l l' => by
  have c := circuit_caps C counts; have s := circuit_sends C counts
  have m := (IdealSigner.Released.secure_classical Q.signer α _ _ _ range (calls c) s (by omega)).2.2
  have e := IdealSigner.Released.at_stock Q.signer α _ _ _ _ _ pre S N L range c s (by omega) l l'
  have o := Released.online_holdsBorn Q C 𝒜.shadow h1
  rw [Quantum.chance_alike _ (circuit_alike C counts)] at o
  rw [search_eq] at e
  have e := o.trans (add_le_add (m.trans (add_le_add e le_rfl)) le_rfl)
  rw [add_assoc, collide_eq] at e
  exact ⟨(lateLarger.1 Q C _).trans e, e⟩
theorem small : Small := fun Q h₀ M₀ h1 hr hb ha hn ⟨h, M⟩ hy => by
  have x : hashed h M ≤ 2 ^ 209 := by
    have : ((h + 462 * M + 64 * (96 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 209 : ℕ) := Nat.cast_le.2 (by
      rcases List.mem_pair.1 hy with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> omega)
    unfold hashed; push_cast at this; linarith
  have x0 : 1 ≤ hashed h M := by unfold hashed; have := h.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
  have y : hashed h M * (hashed h M - 1) ≤ 2 ^ 209 * 2 ^ 209 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have z : hashed h M * (hashed h M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 209 * 2 ^ 209 / 2 / 2 ^ 512 := by gcongr
  exact ⟨(add_le_add z (Quantum.checks_le h1 hr hb ha)).trans (by norm_num),
    (div_le_div_of_nonneg_right x (by positivity)).trans (by norm_num)⟩
/-- A lower bound on the added terms, from one on the root and one on the count. -/
theorem added_ge (Q : Caps) (q d h M : ℕ) : let H : ℝ := h + 462 * M; let n : ℝ := 64 * (96 * M + 2)
    (8 * (d + H) * (q + H) + 4 * H * n + n ^ 2) * (q + H + n) / 2 ^ 512 ≤ Quantum.added Q q d h M := by
  intro H n
  have c : 0 ≤ Q.checks := by unfold Caps.checks; positivity
  simp only [Quantum.added, Quantum.gains, Gains.quantum, Nat.cast_one, mul_one, one_mul, show max ((2 : ℝ) - 1) 0 = 1 by norm_num]
  rw [show ((h + 462 * M : ℕ) : ℝ) = H by push_cast; rfl, show ((64 * (96 * M + 2) : ℕ) : ℝ) = n by push_cast; rfl]
  have H0 : 0 ≤ H := by positivity
  have n0 : 0 ≤ n := by positivity
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  clear_value H n
  have r1 : H ≤ √(2 * (d + H) * (q + H)) := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg d0 q0, mul_nonneg d0 H0, mul_nonneg q0 H0, sq_nonneg H])
  have r2 : √(2 * (d + H) * (q + H)) ^ 2 = 2 * (d + H) * (q + H) := Real.sq_sqrt (by positivity)
  generalize √(2 * (d + H) * (q + H)) = r at *
  have a : 8 * (d + H) * (q + H) + 4 * H * n + n ^ 2 ≤ (2 * r + n) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right r1 n0]
  refine le_trans ?_ (le_add_of_nonneg_right c)
  rw [← mul_assoc, mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)
theorem moves (Q : Caps) (q d : ℕ) {h M x y : ℕ} (l : x ≤ h) (l' : y ≤ M) : let H : ℝ := x + 462 * y; let n : ℝ := 64 * (96 * y)
    (8 * H * H + 4 * H * n + n ^ 2) * (H + n) / 2 ^ 512 ≤ Quantum.added Q q d h M := by
  have a : (x : ℝ) ≤ h := by exact_mod_cast l
  have b : (y : ℝ) ≤ M := by exact_mod_cast l'
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine le_trans ?_ (added_ge Q q d h M)
  have u : (x + 462 * y : ℝ) ≤ h + 462 * M := by linarith
  have v : (64 * (96 * y) : ℝ) ≤ 64 * (96 * M + 2) := by linarith
  have u0 : (0 : ℝ) ≤ x + 462 * y := by positivity
  have v0 : (0 : ℝ) ≤ 64 * (96 * y) := by positivity
  generalize (x + 462 * y : ℝ) = H at *; generalize (64 * (96 * y) : ℝ) = n at *
  generalize (h + 462 * M : ℝ) = H' at *; generalize (64 * (96 * M + 2) : ℝ) = n' at *
  have := u0.trans u; have := v0.trans v
  gcongr <;> linarith
theorem cubic : Cubic := fun Q q h M => by
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have low : 8 * (q + h : ℝ) ^ 3 / 2 ^ 512 ≤ Quantum.added Q q q h M := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (added_ge Q q q h M)
    calc 8 * (q + h : ℝ) ^ 3 = (8 * (q + h) * (q + h) + 0 + 0) * (q + h + 0) := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith
  have up {x : ℕ} (l : x ≤ q + h) : 8 * (x : ℝ) ^ 3 / 2 ^ 512 ≤ Quantum.added Q q q h M := by
    have : (x : ℝ) ≤ q + h := by exact_mod_cast l
    exact le_trans (by gcongr) low
  refine ⟨low, fun l => le_trans (by norm_num) (up l), fun l => lt_of_lt_of_le (by norm_num) (up l),
    fun l => lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left (up l) (by positivity)), fun d => ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩⟩
  · exact lt_of_lt_of_le (by norm_num) (moves Q q d (Nat.zero_le h) l)
  · exact lt_of_lt_of_le (by norm_num) (moves Q q d (Nat.zero_le _) (show 2 ^ 158 ≤ 64 * M by omega))
  · exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left
      (moves Q q d (show 39 * 2 ^ 150 ≤ h + 39 * M by omega) (show 2 ^ 151 ≤ 2 * M by omega)) (by positivity))
end MoulinUnaided.AtStock.Board
