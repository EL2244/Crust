import SeedEngine.Specified.Witness.Size
/-! # The instance at the sizes of the specification: what it lacks, and the figures beside the price -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open Setup.Witness (toyKem)

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool)

/-- **What the program of a link alone lacks.** It has no output, carried or lasting wire, claim or key for covers, and nothing to choose as a private value, an entry or a
known value. Its two places are sums, and none has a private reply. -/
theorem lacks : (∀ s, IsEmpty ((G Z).Out s)) ∧ (∀ s, IsEmpty ((G Z).Car s)) ∧ (∀ s, IsEmpty ((G Z).Las s)) ∧ IsEmpty (G Z).Claim ∧
    (G Z).family = ∅ ∧ Subsingleton (G Z).Priv ∧ Subsingleton (G Z).Entry ∧ Subsingleton (G Z).Read ∧ Fintype.card (G Z).Place = 2 ∧
    (∀ p, ∃ S a w c b, (program Z pick).role p = .sum S a w c b) ∧ ∀ p, (program Z pick).target p = none :=
  ⟨fun _ => inferInstanceAs (IsEmpty Empty), fun _ => inferInstanceAs (IsEmpty Empty), fun _ => inferInstanceAs (IsEmpty Empty),
    inferInstanceAs (IsEmpty Empty), rfl, inferInstanceAs (Subsingleton Unit), inferInstanceAs (Subsingleton Unit),
    inferInstanceAs (Subsingleton Unit), Fintype.card_bool, fun _ => ⟨_, _, _, _, _, rfl⟩, fun _ => rfl⟩

/-- **The KEM of the instances hides nothing.** Its public key is its secret key, so anyone opens each ciphertext. -/
theorem toy_open : (∀ y ∈ toyKem.keygen.support, (y.1 : GyreHelped.Links.Key) = y.2) ∧
    ∀ e, ∀ y ∈ (toyKem.encaps e).support, y.1 - e = y.2 := by
  constructor
  · intro y hy
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rfl
  · intro e y hy
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact add_sub_cancel_right _ _

/-- **The price of counter mode from below.** It is at least `2⁻⁸³` for each call that may bring a new label. It is over `2⁻¹⁹` at `2⁶⁴` such calls, over `2⁻¹⁴` at
25 times as many, and over 1 at `2⁸³`, which the caps allow. -/
theorem squares_ge [Fact (Z.N ≤ 31)] (P : Setup.Setting) (enc F₀) :
    let c := (aesForm Z pick P enc F₀).squares {(G Z).plus}
    (∀ n : ℕ, (n : ℝ) / 2 ^ 83 ≤ c n) ∧ 1 / 2 ^ 19 < c (2 ^ 64) ∧ 1 / 2 ^ 14 < c (25 * 2 ^ 64) ∧ 1 < c (2 ^ 83) ∧ 2 ^ 83 ≤ caps.steps := by
  have c : Fintype.card Block = 2 ^ 128 :=
    (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  have k (n : ℕ) : (aesForm Z pick P enc F₀).squares {(G Z).plus} n = 3 * (n : ℝ) * (6324224 * (6324224 - 1) / 2 / 2 ^ 128) := by
    change ((#{(G Z).plus} : ℕ) : ℝ) * ((3 : ℕ) * n) * ((blockCount : ℕ) * ((blockCount : ℕ) - 1) / 2 / (Fintype.card Block : ℕ)) = _
    rw [card_singleton, c, show blockCount = 6324224 from rfl]
    push_cast
    ring
  refine ⟨fun n => ?_, ?_, ?_, ?_, by norm_num [caps]⟩ <;> rw [k]
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  all_goals norm_num

/-- **The work of solvers among 25 holders.** There are 5,200,300 seeds. A seed has 2,508,288 pages under a name, 1,633 times those that hold data, or three streams of 193
times `2¹⁵` blocks. A bound `b` on the pages under a label makes the count of the claim on solvers pass `2⁴³` for each call that reads and `2¹⁶³` at `2¹²⁰` such calls. An answer of the
chain has over 17.8 million bytes. -/
theorem work (pick : Fin among25.N → Bool) : Fintype.card (G among25).Sets = 5200300 ∧
    (∀ n U, ∑ k, ((keccak among25 pick).reach (.inl (.seed n U))).count k = 2508288) ∧ 2508288 = 1633 * (3 * 2 ^ 9) ∧ blockCount = 193 * 2 ^ 15 ∧
    (∀ b, (∀ l, ∑ k, ((keccak among25 pick).reach l).count k ≤ b) →
      2 ^ 43 < b * Fintype.card (G among25).Sets ∧ 2 ^ 163 < b * Fintype.card (G among25).Sets * 2 ^ 120) ∧
    (G among25).Tail = (Fin 2 → Fin (2 ^ 13) → Fin 1088 → Fin 256) ∧ 17800000 < 2 * 2 ^ 13 * 1088 := by
  have c : Fintype.card (G among25).Sets = 5200300 := by
    have := Fintype.card_finset_len (α := Fin 25) 12
    rw [Fintype.card_fin, show Nat.choose 25 12 = 5200300 by norm_num [Nat.choose]] at this
    exact (Fintype.card_congr (Equiv.refl _)).trans this
  have e (n U) : ∑ k, ((keccak among25 pick).reach (.inl (.seed n U))).count k = 2508288 := by
    simp only [sum_const, card_univ, Fintype.card_fin]; decide
  refine ⟨c, e, by norm_num, by decide, fun b h => ?_, rfl, by norm_num⟩
  have a := h (.inl (.seed 0 (G among25).plus))
  rw [e] at a
  rw [c]
  constructor <;> omega

end SeedEngine.Specified.Witness.Size
