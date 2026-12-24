import Aggregate.Flat.Statement.DigestGames

/-! # Flat aggregates with a digest: rounding -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop

theorem words_of (N : ℕ) : ∀ m, N < (2 ^ 64) ^ m → ∃ ct : List Word, ct.length = m ∧ Nat.ofDigits (2 ^ 64) (ct.map Fin.val) = N := by
  intro m
  induction m generalizing N with
  | zero => exact fun h => ⟨[], rfl, by simp at h; simp [h]⟩
  | succ m ih =>
    intro h
    obtain ⟨ct, a, b⟩ := ih (N / 2 ^ 64) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))
    exact ⟨.ofNat _ N :: ct, by simp [a], by rw [List.map_cons, Nat.ofDigits_cons, b]; exact Nat.mod_add_div _ _⟩

theorem fields (B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ v, f v < B) :
    ∀ n, ∃ N < B ^ n, ∀ v < n, N / B ^ v % B = f v := by
  intro n
  induction n generalizing f with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨N, a, b⟩ := ih (fun v => f (v + 1)) fun v => hf _
    refine ⟨f 0 + B * N, ?_, fun v hv => ?_⟩
    · calc _ < B * (N + 1) := by rw [Nat.mul_succ]; have := hf 0; omega
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ a
    · cases v with
      | zero => simp [Nat.mod_eq_of_lt (hf 0)]
      | succ v =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]
        exact b v (by omega)

theorem packs (k₀ k₁ m n : ℕ) (hm : (k₀ + k₁) * n = 64 * m) (c : Fin 2 → ℕ → ℕ) (h0 : ∀ v, c 0 v < 2 ^ k₀)
    (h1 : ∀ v, c 1 v < 2 ^ k₁) : ∃ ct : List Word, ct.length = m ∧ ∀ h : Fin 2, ∀ v < n,
      Nat.ofDigits (2 ^ 64) (ct.map Fin.val) / 2 ^ ((k₀ + k₁) * v + k₀ * h) % 2 ^ ![k₀, k₁] h = c h v := by
  obtain ⟨N, a, b⟩ := fields (2 ^ (k₀ + k₁)) (by positivity) (fun v => c 0 v + 2 ^ k₀ * c 1 v) (fun v => by
    calc _ < 2 ^ k₀ * (c 1 v + 1) := by rw [Nat.mul_succ]; have := h0 v; omega
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (h1 v)) n
  obtain ⟨ct, l, e⟩ := words_of N m (by rwa [← pow_mul, ← hm, pow_mul])
  refine ⟨ct, l, fun h v hv => ?_⟩
  have hb := b v hv
  rw [← pow_mul] at hb
  rw [e, pow_add, ← Nat.div_div_eq_div_mul]
  generalize N / 2 ^ ((k₀ + k₁) * v) = X at hb
  fin_cases h
  · show X / 2 ^ (k₀ * 0) % 2 ^ k₀ = c 0 v
    rw [mul_zero, pow_zero, Nat.div_one, ← Nat.mod_mod_of_dvd X (pow_dvd_pow 2 (Nat.le_add_right k₀ k₁)), hb,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h0 v)]
  · show X / 2 ^ (k₀ * 1) % 2 ^ k₁ = c 1 v
    rw [mul_one, ← Nat.mod_mul_right_div_self, ← pow_add, hb, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (h0 v), zero_add]

theorem Proof.rounding : Rounding := by
  haveI : NeZero p := ⟨by norm_num⟩
  have lt (y : ZMod p) : y.val < 2 ^ 41 := (ZMod.val_lt y).trans (by norm_num)
  refine ⟨fun r Y => ?_, fun h τ hτ => ?_⟩
  · cases r
    · obtain ⟨ct, l, e⟩ := packs 41 41 5248 4096 (by norm_num) (fun h v => (Y h v).val) (fun _ => lt _) fun _ => lt _
      refine ⟨ct, l, fun h v hv => ⟨0, by simp, ?_⟩⟩
      have := e h v hv
      fin_cases h <;> simp [coefficient] at this ⊢ <;> simp [this]
    · obtain ⟨ct, l, e⟩ := packs 22 8 1920 4096 (by norm_num) (fun h v => (Y h v).val / 2 ^ ![19, 33] h)
        (fun v => by have := lt (Y 0 v); show _ / 2 ^ 19 < _; omega) fun v => by have := lt (Y 1 v); show _ / 2 ^ 33 < _; omega
      refine ⟨ct, l, fun h v hv => ⟨(Y h v).val % 2 ^ ![19, 33] h, Nat.mod_lt _ (by positivity), ?_⟩⟩
      have k : coefficient true ct h v = (((Y h v).val / 2 ^ ![19, 33] h * 2 ^ ![19, 33] h : ℕ) : ZMod p) := by
        rw [← e h v hv]; fin_cases h <;> rfl
      rw [k, ← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
  · fin_cases h
    · replace hτ : τ < 2 ^ 19 := hτ
      refine ⟨fun k => [(τ - 4000 * min 127 (τ / 4000)) % 128, (τ - 4000 * min 127 (τ / 4000)) / 128,
        min 127 (τ / 4000)].getD k 0, fun k => ?_, ?_⟩
      · rcases k with _ | _ | _ | k <;> simp <;> omega
      · rw [sum_filter]; simp [sum_range_succ, dropped]; omega
    · replace hτ : τ < 2 ^ 33 := hτ
      obtain ⟨e, he, r, hr, rfl⟩ : ∃ e ≤ 127, ∃ r < 2 ^ 28, τ = r + 65523616 * e :=
        ⟨min 127 (τ / 65523616), by omega, τ - 65523616 * min 127 (τ / 65523616), by omega, by omega⟩
      refine ⟨fun k => [0, 0, 0, r % 128, r / 128 % 128, r / 2 ^ 14 % 128, r / 2 ^ 21, e].getD k 0, fun k => ?_, ?_⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp <;> omega
      · rw [sum_filter]; simp [sum_range_succ, dropped]; omega

end Aggregate.Flat
