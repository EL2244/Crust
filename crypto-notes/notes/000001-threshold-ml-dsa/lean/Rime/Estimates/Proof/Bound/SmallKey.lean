import Rime.Estimates.Proof.Bound.SmallGain
import Rime.Estimates.Proof.KeyGeneration.Plan
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Bound
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Keygen
open Rime.Estimates.Num (sqrt_le root_le)
open Rime.Bound (root_at)
variable {v : Gains} {B : ℕ} {E κ : ℝ}
theorem hop_le (L : Low v B E) (hE : E ≤ 2 ^ 142) {k n : ℕ} (hk : k ≤ 8) (hn : n ≤ B) {μ : ℝ} (j : ℕ) (h0 : 0 ≤ μ) (h : μ ≤ 1 / 2 ^ (2 * j)) :
    0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 / 2 ^ j ∧ v.hideE k n μ ≤ 2 ^ 142 / 2 ^ (2 * j) :=
  ⟨(L.hideX k hk n μ h0).1, (L.hideX k hk n μ h0).2.trans ((mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ j) (by positivity)
    (h.trans (le_of_eq (by rw [one_div_pow, ← pow_mul, mul_comm])))) (by norm_num)).trans (le_of_eq (by ring))),
    (L.hideE k hk n hn μ h0).2.trans ((mul_le_mul hE h h0 (by norm_num)).trans (le_of_eq (by ring)))⟩
theorem sum_le {ι : Type} (s : Finset ι) {f : ι → ℝ} {ε : ℝ} {m : ℕ} (h : ∀ i, f i ≤ ε) (h0 : 0 ≤ ε) (hm : #s ≤ m) : ∑ i ∈ s, f i ≤ m * ε :=
  (sum_le_card_nsmul s f ε fun i _ => h i).trans (by rw [nsmul_eq_mul]; gcongr)
theorem over_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) / s ≤ c) : (0 : ℝ) ≤ a / s ∧ (a : ℝ) / s ≤ c :=
  ⟨by positivity, le_trans (by gcongr) hc⟩
theorem square_le {a b : ℕ} (h : a ≤ b) {s c : ℝ} (hs : 0 < s) (hc : (b : ℝ) ^ 2 / s ≤ c) : (a : ℝ) ^ 2 / s ≤ c := le_trans (by gcongr) hc
theorem parts_length (G : Setting) : (pieceSets G).length ≤ G.n.choose (G.t - 1) := by
  have nd : (pieceSets G).Nodup := by
    refine List.Pairwise.filterMap _ (fun m m' h C hC C' hC' e => ?_)
      (List.Pairwise.and_mem.1 (List.nodup_range (n := 2 ^ G.n)))
    obtain ⟨a, b, c⟩ := h
    dsimp only at hC hC'
    split_ifs at hC hC'
    cases hC; cases hC'
    refine c (Nat.eq_of_testBit_eq fun k => ?_)
    by_cases l : k < G.n
    · have := congrArg (fun s : PieceSet G => (⟨k, l⟩ : Party G) ∈ s.1) e
      simpa using this
    · have p := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 l)
      rw [Nat.testBit_lt_two_pow ((List.mem_range.1 a).trans_le p), Nat.testBit_lt_two_pow ((List.mem_range.1 b).trans_le p)]
  refine nd.length_le_card.trans (le_of_eq ?_)
  rw [Fintype.card_subtype, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
structure Few (G : Setting) : Prop where (n : G.n ≤ 10) (corrupt : #G.W.C ≤ 7) (parts : G.n.choose (G.t - 1) ≤ 252)
variable {G : Setting}
theorem good_le (hn : G.n ≤ 10) : #(univ : Finset (HonestParty G)) ≤ 10 := (Fintype.card_subtype_le _).trans (by simpa using hn)
theorem width_le (f : Few G) : width G ≤ 8 := by have := f.corrupt; unfold Keygen.width; omega
end Rime.Estimates.Bound
