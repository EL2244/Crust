import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Obstacles.ReshareLeak.Statement

/-! # Proofs for the resharing step -/

namespace ReshareLeak

theorem q_eq : q = 8380417 := rfl
theorem P_eq : P = 16476570255361 := by norm_num [P, q]
theorem half_eq : half = 4190209 := by norm_num [half, q]

theorem verdict_some {recv : ℤ → ℤ → Option ℤ} {d₁ d₂ : Dealer} {x p : ℤ}
    (h : recv (d₁.pad + d₂.pad) x = some p) :
    verdict recv d₁ d₂ x = .passed ↔ p = (d₁.point 3 + d₂.point 3) % q := by
  unfold verdict; rw [h]; dsimp only; split_ifs with e <;> simp [e]

theorem verdict_none {recv : ℤ → ℤ → Option ℤ} {d₁ d₂ : Dealer} {x : ℤ}
    (h : recv (d₁.pad + d₂.pad) x = none) : verdict recv d₁ d₂ x = .refused := by
  unfold verdict; rw [h]

theorem recvFaulty_low {pads x : ℤ} (h₀ : -(P / 2) ≤ x - pads) (h₁ : x - pads ≤ P / 2) :
    recvFaulty pads x = some ((x - pads) % q) := by
  simp only [recvFaulty, centred, P_eq, q_eq, Option.some.injEq] at *
  split_ifs <;> omega

theorem recvFaulty_high {pads x : ℤ} (h₀ : P / 2 < x - pads) (h₁ : x - pads < P) :
    recvFaulty pads x = some ((x - pads - 1) % q) := by
  simp only [recvFaulty, centred, P_eq, q_eq, Option.some.injEq] at *
  split_ifs <;> omega

theorem word_range (d : Dealer) : 0 ≤ d.word ∧ d.word < q := by
  simp only [Dealer.word, q_eq]; omega

theorem point_range (d : Dealer) (j : ℤ) : 0 ≤ d.point j ∧ d.point j < q := by
  simp only [Dealer.point, q_eq]; omega

theorem honest_point (d₁ d₂ : Dealer) :
    (honestSum d₁ d₂ - (d₁.pad + d₂.pad)) % q = (d₁.point 3 + d₂.point 3) % q := by
  simp only [honestSum, Dealer.word, q_eq]; omega

theorem honest_runs_pass' : HonestRunsPass := by
  intro d₁ d₂ h₁ h₂ recv hr
  have w₁ := word_range d₁
  have w₂ := word_range d₂
  have p₁ := point_range d₁ 3
  have p₂ := point_range d₂ 3
  have e₁ : d₁.word - d₁.pad < q := by simp only [Dealer.Valid, q_eq] at *; omega
  have e₂ : d₂.word - d₂.pad < q := by simp only [Dealer.Valid, q_eq] at *; omega
  have key : recv (d₁.pad + d₂.pad) (honestSum d₁ d₂) = some ((honestSum d₁ d₂ - (d₁.pad + d₂.pad)) % q) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · apply recvFaulty_low <;> simp only [honestSum, Dealer.Valid, P_eq, q_eq] at * <;> omega
    · unfold recvLate; rw [if_neg]; simp only [honestSum, q_eq] at *; omega
    · unfold recvFixed; rw [if_neg]; simp only [honestSum, q_eq] at *; omega
  exact (verdict_some key).2 (honest_point d₁ d₂)

theorem fixed_is_affine' : FixedIsAffine := by
  intro ν hν
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pads x p _ h
    unfold recvFixed at h
    split_ifs at h
    simp only [Option.some.injEq, q_eq] at *
    omega
  · intro d₁ d₂ _ _
    have w₁ := word_range d₁
    have w₂ := word_range d₂
    refine (verdict_some ?_).2 (honest_point d₁ d₂)
    unfold recvFixed; rw [if_neg]; simp only [honestSum, q_eq] at *; omega
  · intro pads x x' p p' _ _ h h'
    unfold recvFixed at h h'
    split_ifs at h h'
    simp only [Option.some.injEq, q_eq] at *
    omega
  · intro pads pads' x _ _; unfold recvFixed; split_ifs <;> rfl

theorem affine_verdict {recv : ℤ → ℤ → Option ℤ} (h : Affine recv) {d₁ d₂ : Dealer} (v₁ : d₁.Valid) (v₂ : d₂.Valid)
    {x : ℤ} (x₀ : 0 ≤ x) (x₁ : x < P) : verdict recv d₁ d₂ x =
      if (recv 0 x).isSome then (if (x - honestSum d₁ d₂) % q = 0 then .passed else .failed) else .refused := by
  have hc := h.honest d₁ d₂ v₁ v₂
  have w₁ := word_range d₁
  have w₂ := word_range d₂
  have lx : Legal (d₁.pad + d₂.pad) x := by simp only [Legal, Dealer.Valid, q_eq] at *; omega
  have lh : Legal (d₁.pad + d₂.pad) (honestSum d₁ d₂) := by
    simp only [Legal, honestSum, Dealer.Valid, P_eq, q_eq] at *; omega
  rw [← h.refusal (d₁.pad + d₂.pad) 0 x lx ⟨le_refl _, by decide, x₀, x₁⟩]
  cases e₀ : recv (d₁.pad + d₂.pad) (honestSum d₁ d₂) with
  | none => rw [verdict_none e₀] at hc; cases hc
  | some p₀ =>
    rw [verdict_some e₀] at hc
    cases e : recv (d₁.pad + d₂.pad) x with
    | none => rw [verdict_none e]; rfl
    | some p =>
      have m := h.moves _ _ _ _ _ lh lx e₀ e
      have r := h.residue _ _ _ lx e
      have r₀ := h.residue _ _ _ lh e₀
      have : p = (d₁.point 3 + d₂.point 3) % q ↔ (x - honestSum d₁ d₂) % q = 0 := by
        rw [← hc, ← m]; simp only [q_eq] at *; omega
      simp only [verdict, e, this, Option.isSome_some, if_true]

theorem affine_parts_none' : AffinePartsNoWorlds := by
  rintro recv h ⟨d₁, d₁', d₂, x, v₁, v₁', v₂, hv, x₀, x₁, hne⟩
  have hw : d₁.word = d₁'.word := congrArg Prod.fst hv
  rw [affine_verdict h v₁ v₂ x₀ x₁, affine_verdict h v₁' v₂ x₀ x₁] at hne
  exact hne (by unfold honestSum; rw [hw])

theorem view_hides_share' : ViewHidesShare := by
  intro share w p o hw hp ho
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * share - o) % 8380417 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (4190209 * (p - c)) % 8380417 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (w - (c + m * 3) % 8380417) % 8380417 := ⟨_, rfl⟩
  have halve : ∀ c' m' : ℤ, 0 ≤ m' → m' < 8380417 →
      ((c' + m' * 2) % 8380417 = p ↔ m' = (4190209 * (p - c')) % 8380417) := by
    intro c' m' m₀ m₁
    rw [q_eq] at hp
    constructor
    · intro e
      obtain ⟨k, hk⟩ : ∃ k, p = c' + m' * 2 + 8380417 * k := ⟨-((c' + m' * 2) / 8380417), by omega⟩
      rw [show 4190209 * (p - c') = m' + 8380417 * (m' + 4190209 * k) by rw [hk]; ring, Int.add_mul_emod_self_left]
      exact (Int.emod_eq_of_lt m₀ m₁).symm
    · intro e
      obtain ⟨k, hk⟩ : ∃ k, m' = 4190209 * (p - c') + 8380417 * k :=
        ⟨-(4190209 * (p - c') / 8380417), by rw [e, Int.emod_def]; ring⟩
      rw [show c' + m' * 2 = p + 8380417 * (p - c' + 2 * k) by rw [hk]; ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hp.1 hp.2
  have mr : 0 ≤ m ∧ m < 8380417 := hm ▸ ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  refine ⟨(c, m, a), ?_, ?_⟩
  · have e := (halve c m mr.1 mr.2).2 hm
    clear halve hm
    simp only [Dealer.view, Dealer.word, Dealer.point, Dealer.offset, q_eq, Prod.mk.injEq] at *
    omega
  · rintro ⟨c', m', a'⟩ ⟨h₁, h₂, h₃, hv⟩
    simp only [Dealer.view, Dealer.word, Dealer.point, Dealer.offset, q_eq, Prod.mk.injEq] at h₁ h₂ h₃ hv ho ⊢
    have ec : c' = c := by clear halve hm; omega
    subst ec
    have em : m' = m := hm ▸ (halve c' m' h₂.1 h₂.2).1 hv.2.1
    subst em
    clear halve hm
    omega

theorem fixed_is_simulated' : FixedIsSimulated := by
  intro d₁ d₂ x
  have hp := honest_point d₁ d₂
  unfold verdict simulate recvFixed
  by_cases h : 2 * q ≤ x
  · simp [h]
  · simp only [h, if_false]
    have : ((x - (d₁.pad + d₂.pad)) % q = (d₁.point 3 + d₂.point 3) % q) ↔ (x - honestSum d₁ d₂) % q = 0 := by
      rw [← hp]; simp only [q_eq]; omega
    simp only [this]

theorem faulty_has_threshold' : FaultyHasThreshold := by
  intro pads x h₀ h₁
  constructor
  · intro h
    by_contra hc
    rw [recvFaulty_high (not_le.mp hc) h₁] at h
    simp only [Option.some.injEq, q_eq] at h
    omega
  · intro h
    apply recvFaulty_low _ h
    simp only [P_eq] at *; omega

theorem faulty_shows_pad' : VerdictShowsPad recvFaulty (P / 2) := by
  intro d₁ d₂ h₁ h₂ hr
  have hx : aimedWord (P / 2) d₂ - (d₁.pad + d₂.pad) = half + P / 2 - d₁.pad := by unfold aimedWord; ring
  refine ⟨by simp only [aimedWord, Dealer.Valid, half_eq, P_eq, q_eq] at *; omega,
    by simp only [aimedWord, Dealer.Valid, half_eq, P_eq, q_eq] at *; omega, ?_⟩
  by_cases h : half ≤ d₁.pad
  · rw [verdict_some (recvFaulty_low (by rw [hx]; simp only [Dealer.Valid, half_eq, P_eq, q_eq] at *; omega)
      (by rw [hx]; omega)), hx]
    simp only [Rushing, Dealer.word, half_eq, P_eq, q_eq] at *
    omega
  · rw [verdict_some (recvFaulty_high (by rw [hx]; omega)
      (by rw [hx]; simp only [Dealer.Valid, half_eq, P_eq, q_eq] at *; omega)), hx]
    simp only [Rushing, Dealer.word, half_eq, P_eq, q_eq] at *
    omega

theorem late_shows_pad' : VerdictShowsPad (recvLate 2) (2 * q - 1) := by
  intro d₁ d₂ h₁ h₂ hr
  have hx : aimedWord (2 * q - 1) d₂ - (d₁.pad + d₂.pad) = half + (2 * q - 1) - d₁.pad := by unfold aimedWord; ring
  refine ⟨by simp only [aimedWord, Dealer.Valid, half_eq, q_eq] at *; omega,
    by simp only [aimedWord, Dealer.Valid, half_eq, P_eq, q_eq] at *; omega, ?_⟩
  by_cases h : half ≤ d₁.pad
  · have e : recvLate 2 (d₁.pad + d₂.pad) (aimedWord (2 * q - 1) d₂) = some ((half + (2 * q - 1) - d₁.pad) % q) := by
      unfold recvLate; rw [hx, if_neg (by omega)]
    rw [verdict_some e]
    simp only [Rushing, Dealer.word, half_eq, q_eq] at *
    omega
  · have e : recvLate 2 (d₁.pad + d₂.pad) (aimedWord (2 * q - 1) d₂) = none := by
      unfold recvLate; rw [hx, if_pos (by omega)]
    rw [verdict_none e]
    simp [h]

theorem faulty_parts' : PartsSmallKeys recvFaulty :=
  ⟨⟨0, 0, 0, 0⟩, ⟨4190209, 1, 4190208, 4190209⟩, ⟨0, 1, 0, 0⟩, P / 2 + 1, 0, 1, by simp only [Dealer.Valid]; decide⟩

theorem late_parts' : PartsSmallKeys (recvLate 2) :=
  ⟨⟨0, 0, 0, 0⟩, ⟨4190209, 1, 4190208, 4190209⟩, ⟨0, 0, 0, 0⟩, 2 * q, 0, 1, by simp only [Dealer.Valid]; decide⟩

theorem not_affine_of_parts {recv : ℤ → ℤ → Option ℤ} (h : PartsSmallKeys recv) : ¬ Affine recv := by
  obtain ⟨d₁, d₁', d₂, x, -, -, v₁, v₁', v₂, hv, x₀, x₁, -, -, -, -, n, p⟩ := h
  exact fun a => affine_parts_none' recv a ⟨d₁, d₁', d₂, x, v₁, v₁', v₂, hv, x₀, x₁, p ▸ n⟩

theorem fixed_parts_none' : ¬ PartsTwoWorlds (recvFixed 2) := by
  rintro ⟨d₁, d₁', d₂, x, -, -, -, hv, -, -, hne⟩
  have hw : d₁.word = d₁'.word := congrArg Prod.fst hv
  rw [fixed_is_simulated', fixed_is_simulated'] at hne
  exact hne (by unfold honestSum; rw [hw])

theorem pad_shows_parity' : PadShowsParity := by
  intro d₁ d₂ s η hs hk hlo hhi
  have step : ∀ a : ℤ, ∃ k, a % q = a + q * k := fun a => ⟨-(a / q), by rw [Int.emod_def]; ring⟩
  obtain ⟨k₁, e₁⟩ := step (d₁.constant + d₁.slope * 3)
  obtain ⟨k₂, e₂⟩ := step (d₁.point 3 + d₁.pad)
  obtain ⟨k₃, e₃⟩ := step (d₁.constant + d₁.slope * 2)
  obtain ⟨k₄, e₄⟩ := step (2 * d₁.share - d₁.constant)
  obtain ⟨k₅, e₅⟩ := step (d₁.word - half * (3 * d₁.point 2 - d₂.share + d₁.offset))
  obtain ⟨k₆, e₆⟩ := step (2 * d₁.share - d₂.share - s)
  have hb : 0 ≤ padLessHalfKey d₁.view d₂.share ∧ padLessHalfKey d₁.view d₂.share < q := by
    simp only [padLessHalfKey, q_eq]; omega
  have b : padLessHalfKey d₁.view d₂.share =
      d₁.word - half * (3 * d₁.point 2 - d₂.share + d₁.offset) + q * k₅ := e₅
  have a₃ : d₁.point 3 = d₁.constant + d₁.slope * 3 + q * k₁ := e₁
  have w : d₁.word = d₁.point 3 + d₁.pad + q * k₂ := e₂
  have a₂ : d₁.point 2 = d₁.constant + d₁.slope * 2 + q * k₃ := e₃
  have o : d₁.offset = 2 * d₁.share - d₁.constant + q * k₄ := e₄
  rw [hk] at e₆
  have h2 : 2 * half = q + 1 := by rw [half_eq, q_eq]; norm_num
  have main : 2 * d₁.pad - 2 * padLessHalfKey d₁.view d₂.share - s =
      q * ((3 * d₁.point 2 - d₂.share + d₁.offset) - 2 * k₁ - 2 * k₂ + 3 * k₃ + k₄ - 2 * k₅ - k₆) := by
    linear_combination (-2) * b - 2 * w - 2 * a₃ + 3 * a₂ + o - e₆ +
      (3 * d₁.point 2 - d₂.share + d₁.offset) * h2
  generalize (3 * d₁.point 2 - d₂.share + d₁.offset) - 2 * k₁ - 2 * k₂ + 3 * k₃ + k₄ - 2 * k₅ - k₆ = K at main
  generalize padLessHalfKey d₁.view d₂.share = B at *
  rw [abs_le] at hs
  rw [Int.even_iff]
  clear e₁ e₂ e₃ e₄ e₅ e₆ b a₃ w a₂ o hk h2
  simp only [half_eq, q_eq] at *
  have lo : -8380417 < 8380417 * K := by rw [← main]; clear main; omega
  have hi : 8380417 * K < 2 * 8380417 := by rw [← main]; clear main lo; omega
  have hK : K = 0 ∨ K = 1 := by clear main; omega
  rcases hK with rfl | rfl <;> omega

theorem pass_shows_parity {recv : ℤ → ℤ → Option ℤ} {edge : ℤ} (h : VerdictShowsPad recv edge) :
    PassShowsParity recv edge := by
  intro d₁ d₂ s η v₁ v₂ hr hs hk hp
  have up := (h d₁ d₂ v₁ v₂ hr).2.2.1 hp
  by_cases lo : d₁.pad < half + η
  · exact .inl ⟨up, lo⟩
  by_cases hi : q - η ≤ d₁.pad
  · exact .inr (.inl ⟨hi, v₁.2⟩)
  exact .inr (.inr (pad_shows_parity' d₁ d₂ s η hs hk (not_lt.mp lo) (not_le.mp hi)))

end ReshareLeak
