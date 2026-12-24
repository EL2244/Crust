import Common.Channels.Statement.Digest
import Common.Tools.Law
/-! # Proofs for the running digest and the figure -/
noncomputable section
namespace Common.Channels
open Classical
variable {S C D : Type} (h : S ⊕ D × C → D)

theorem chain_eq (s : S) (l : List C) : chain h s l = h (lastInput h s l) := by cases l <;> rfl
theorem parting_clash (s s' : S) : ∀ l l' : List C, (s, l) ≠ (s', l') → chain h s l = chain h s' l' →
    (parting h s s' l l').1 ≠ (parting h s s' l l').2 ∧ h (parting h s s' l l').1 = h (parting h s s' l l').2
  | [], [], ne, e => ⟨fun x => ne (by cases x; rfl), e⟩
  | [], _ :: _, _, e => ⟨nofun, e⟩
  | _ :: _, [], _, e => ⟨nofun, e⟩
  | c :: l, c' :: l', ne, e => by
    rw [parting]
    split_ifs with x
    · exact parting_clash s s' l l' (fun y => ne (by cases y; rw [x.2])) x.1
    · exact ⟨fun y => x (Prod.ext_iff.1 (Sum.inr.inj y)), e⟩
theorem running : Running := fun O S C D V RO E h read B inj => by
  rw [collision, collision, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  simp only [pure_bind, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
  exact mean_mono _ fun r _ => ind_mono fun x => parting_clash h _ _ _ _ (fun y => x.1 (inj y)) x.2
theorem square_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2 ^ 180 * (1 + 1 / 8)) : 2 * x ^ 2 / 2 ^ 512 ≤ 3 / 2 ^ 152 := by
  rw [show (2 : ℝ) ^ 512 = 2 ^ 180 * 2 ^ 180 * 2 ^ 152 by rw [← pow_add, ← pow_add], ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) (by positivity)
  generalize (2 : ℝ) ^ 180 = y at hx
  nlinarith
theorem sum_le {n q b N : ℕ} (hN : N ≤ 256) (hb : b ≤ 256) (hn : n ≤ 2 ^ 72) (hq : q ≤ 2 ^ 180) :
    (n : ℝ) * N / 2 ^ 256 + 2 * ((q : ℝ) + n * (b + N)) ^ 2 / 2 ^ 512 + 2 * ((q : ℝ) + n * (b + N)) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 149 := by
  have hN' : (N : ℝ) ≤ 256 := by exact_mod_cast hN
  have hb' : (b : ℝ) ≤ 256 := by exact_mod_cast hb
  have hn' : (n : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hn
  have hq' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have t : (q : ℝ) + n * (b + N) ≤ 2 ^ 180 + 2 ^ 72 * (256 + 256) := by gcongr
  have e1 : (n : ℝ) * N / 2 ^ 256 ≤ 1 / 2 ^ 152 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul hn' hN' (by positivity) (by positivity)) (by positivity)).trans ?_
    norm_num
  have e2 := square_le (by positivity) (t.trans (by norm_num))
  refine (add_le_add (add_le_add e1 e2) e2).trans ?_
  norm_num
theorem card_cast {A : Type} [Fintype A] {k : ℕ} (e : Fintype.card A = 2 ^ k) : (Fintype.card A : ℝ) = 2 ^ k := by
  rw [e, Nat.cast_pow, Nat.cast_ofNat]
theorem figure : Figure := fun τ _ ρ Γ n q b hT hR hF hN hb hn hq => by
  unfold guesses
  rw [card_cast hT, card_cast hR, card_cast hF]
  exact sum_le hN hb hn hq
end Common.Channels
