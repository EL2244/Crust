import MoulinMajority.AnyDepth.Proof.Wide
import MoulinHelped.AnyDepth.Hosts
import MoulinHelped.AnyDepth.Proof.Join
import MoulinHelped.Witness.OnBytes.Kit
noncomputable section
namespace MoulinHelped.AnyDepth
open MoulinMajority.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.OnBytes
open MoulinHelped.ByteMove.Wit (plainKem plain_fail plain_clash plain_ok)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G}

theorem fewHosts : FewHosts := fun _ _ _ ok c i => (card_le_fixed ok.2.2.1 i).trans c.2.2.2.2.2.2.1
theorem fixed_wide {M : ℕ} (c : WideCaps k M) : 0 ≤ fixedTerms k ∧ fixedTerms k ≤ 1 / 2 ^ 100 := by
  obtain ⟨c1, -, -, c4, -, c6, c7, c8, c9⟩ := c
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have e0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have κ := wide_kem c6 c7 f0 e0 c8 c9
  have q : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c1
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c4
  unfold fixedTerms checkError
  exact ⟨by positivity, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 23 / 2 ^ 133 + 6 * (2 ^ 64 / 2 ^ 329 + 2 ^ 64 / 2 ^ 169) + 3 * 2 ^ 23 / 2 ^ 146 + 1 / 2 ^ 102) (by norm_num)⟩
theorem manyHosts (level : ℕ) : ManyHosts level := fun G k n M ok c => by
  obtain ⟨y0, y1⟩ := fixed_wide c
  have hM : M ≤ 2 ^ 73 := c.2.2.2.2.1
  obtain ⟨a, b⟩ := combined level G k n M ok ⟨c.2.2.2.1, c.2.1, c.2.2.1, hM.trans (by norm_num)⟩
  have e (A : CombinedAdversary G) : further k level n A =
      hard k level n A + (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + fixedTerms k := add_right_comm ..
  refine ⟨fun A q d h cap hd hs => ⟨fun hq hh => ?_, fun hq hh => ?_⟩, fun A h cap hh hs => ?_⟩
  · exact (a A q d h cap (by omega) hs).trans (e _ ▸ (wide_le hd hM y0 y1).1 hq hh)
  · exact (a A q d h cap (by omega) hs).trans (e _ ▸ (wide_le hd hM y0 y1).2 hq hh)
  · have t := b A h cap (by omega) hs
    rw [e] at t
    linarith [wide_guessed hh hM, show (1 : ℝ) / 2 ^ 100 + 1.26 / 2 ^ 83 ≤ 1 / 2 ^ 81 by norm_num]

/-- R committees of N parties each. -/
def rows (f T N R : ℕ) : Setup :=
  { n := N * R, maxRuns := 2 ^ 64, maxKeys := 2 ^ 23, maxBatches := 2 ^ 64, maxReshares := 2 ^ 22, maxAttempts := 2 ^ 64
    corrupt := {j | j.val % N < f}, committee j := j.val / N, point j := j.val % N + 1, threshold _ := T, params _ := .c32, f _ := f }
theorem rows_cards {f T N R ρ : ℕ} (N0 : 0 < N) (hf : f ≤ N) (hρ : ρ < R) :
    #((rows f T N R).members ρ) = N ∧ #((rows f T N R).members ρ ∩ (rows f T N R).corrupt) = f := by
  constructor
  · have := card_row hρ N0 fun _ => True
    simp only [and_true, filter_true, card_range] at this
    exact this
  · exact (congrArg card (filter_and ..).symm).trans ((card_row hρ N0 (· < f)).trans (card_first hf))
theorem rows_none {f T N R ρ : ℕ} (hρ : ¬ ρ < R) : (rows f T N R).members ρ = ∅ :=
  filter_eq_empty_iff.2 fun j _ e => hρ (e ▸ row_lt j)
theorem ownHostsMet : OwnHostsMet := fun f T N h0 h1 h2 h4 h3 => by
  generalize hR : 2 ^ 23 = R
  have N0 : 0 < N := by omega
  have cards := fun ρ => rows_cards (f := f) (T := T) (R := R) (ρ := ρ) N0 (by omega)
  refine ⟨rows f T N R, ⟨plainKem, id, 2 ^ 39⟩, ⟨⟨fun j => ?_, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩, fun j => ?_, fun _ => rfl, plain_ok.2.2.2⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, plain_fail.trans_le (by positivity), plain_clash.trans (by norm_num)⟩, hR, ?_, fun _ => rfl,
    fun ρ hρ => ⟨rfl, rfl, cards ρ hρ⟩⟩
  · have := Nat.mod_lt j.val N0
    show 1 ≤ j.val % N + 1 ∧ j.val % N + 1 ≤ 128
    omega
  · exact row_rises ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h
  · by_cases hρ : ρ < R
    · exact ⟨(cards ρ hρ).2.le, .inr ⟨⟨h0, h1⟩, (max_le h2 h4).trans (cards ρ hρ).1.ge, rfl⟩⟩
    · rw [rows_none hρ]; exact ⟨by simp, .inl rfl⟩
  · exact (Nat.succ_le_of_lt (Nat.mod_lt j.val N0)).trans (cards _ (row_lt j)).1.ge
  · refine (card_le_univ _).trans ((Fintype.card_fin _).trans_le ?_)
    show N * R ≤ 2 ^ 32
    exact (Nat.mul_le_mul h3 hR.ge).trans (by norm_num)
  · show R * N ^ 2 ≤ 2 ^ 39
    exact (Nat.mul_le_mul hR.ge (Nat.pow_le_pow_left h3 2)).trans (by norm_num)
end MoulinHelped.AnyDepth
