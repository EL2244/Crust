import Rime.Reasons.Proof.AnyReason
/-! # The bound with numbers for the game that shows secrets, and the count of explain's calls -/
open Common.Hop Rime.Model Rime.Model.Closed Rime.Model.Identity
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Reasons.Tops
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool Rime
open Rime.Model.Closed (Advantages eps size ch entry one_le_side)
variable {ρ : Row} {W : World ρ.n}

theorem own_small : ∀ ρ ∈ allowed, ∀ (W : World ρ.n) N, own W 30 N < 2 ^ 22 * (N + 2) := fun ρ hρ W N => by
  obtain ⟨z, -⟩ := entry ρ hρ
  have w : Share.work ρ ≤ 8330 := (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 34 by have := z.n; omega)
    (show ρ.K + 1 ≤ 245 by have := z.K; omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ 16 := Nat.succ_le_succ (width_le hρ W)
  have uu : work (setting ρ W) (Share.work ρ) ≤ 92850 := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  have : calls (setting ρ W) (Share.work ρ) N ≤ 92850 * (N + 2) := Nat.mul_le_mul_right _ uu
  unfold own; omega
theorem room_more (hρ : ρ ∈ allowed) (W : World ρ.n) (q N : ℕ) : Closed.Roomy.Room ρ (q + 2 ^ 24 * (N + 2)) N (Closed.size ρ q N) ∧
    (1 + 1) * (q + 2 ^ 24 * (N + 2)) + (calls (setting ρ W) (Share.work ρ) (2 * N) + 1 * 0) ≤ Closed.size ρ q N := by
  obtain ⟨z, -⟩ := entry ρ hρ
  have a := own_small ρ hρ W (2 * N)
  have tq : 2 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ z.t.1
  have tm : ρ.t * (2 ^ 24 * (N + 2)) ≤ 5 * (2 ^ 24 * (N + 2)) := Nat.mul_le_mul_right _ z.t.2
  have sz : Closed.size ρ q N = ρ.t * q + q + 2 ^ 35 * (N + 1) + 2 ^ 86 := by unfold Closed.size; ring
  unfold Closed.Roomy.Room own at *
  rw [Nat.mul_add ρ.t]
  omega
theorem shown_closed (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {dl} (fit : Bound.Fit U dl) (cap : Closed.Capped W)
    {m : Notion W.identity} (om : m.Ok) {x : Tests} (hx : x.Ok ρ) {k : Model.Counts} (hk : k.Under W) (weak) {w} (hw : Wired w) {q N}
    {A : Player (both (code w)) ShownValues (Output ρ W)} (hq : ∀ i, Law.Calls Sum.isLeft (A i) (q + 2 ^ 24 * (N + 2)))
    (n : Sends Sum.isLeft A N) :
    let ε := eps (Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) m U dl weak (Shown.fromBoth (moved h A)) ε (a h)) →
      chance (secrets W) x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added m N ε)) ∧
    ∀ a, Covers m U dl weak (Shown.fromBoth A) ε a → chance (secrets W) x _ k False weak A ≤ Closed.side ρ W weak ε a + added m N ε := by
  intro ε
  have T : Ties := ⟨Shown.same, Shown.rare, Shown.relayed, Shown.least⟩
  have ok : ch.Ok := ⟨by norm_num [ch], by norm_num [ch], by norm_num [ch], by norm_num [ch]⟩
  have few : #W.C < ρ.t := (card_le_card fit.sub).trans_lt (by
    have e : #U.1 = ρ.t - 1 := U.2; have := (entry ρ hρ).1.t.1; change #U.1 < ρ.t; omega)
  have ε0 : 0 ≤ ε := by unfold ε eps; positivity
  obtain ⟨room, hf⟩ := room_more hρ W q N
  have b := (tools.meets _ _ _ _ _).1 _ _ hq
  obtain ⟨-, mv⟩ := T.least ρ hρ W w A hw
  have one (a) (k : Covers m U dl weak (Shown.fromBoth A) ε a) := covers_named T hρ om fit cap.1 (Nat.le_add_left _ _) hf b n k
  have each (h) (hh : h ∉ W.C) (a) (k : Covers (W := counting W h) m U dl weak (Shown.fromBoth (moved h A)) ε a) :
      Closed.Covers (W := counting W h) U dl weak (Shown.fromBoth (moved h A)) ε { a with identity := a.identity + added m N ε } := by
    rw [← show added (W := counting W h) m N ε = added m N ε by cases m <;> rfl]
    exact covers_named (W := counting W h) T hρ om (fit_counting fit hh) cap.1 (Nat.le_add_left _ _) hf ((mv h).1 _ b) ((mv h).2 N n) k
  simp only [← side_add]
  by_cases hQ : Closed.size ρ q N ≤ 2 ^ 256
  · have p := pos_counted (q + 2 ^ 24 * (N + 2))
    refine ⟨fun a k => (le_fewest (m := .named) T hρ fit ok trivial hx hk p hw _ b n).trans (sum_le_sum fun h hh => ?_),
      fun a k => (le_both (m := .named) T hρ fit ok trivial hx hk p hw _ b n).trans ?_⟩
    · exact Closed.Roomy.row_le (W := counting W h) Num.claims passes hρ cap few room hQ
        (each h (mem_sdiff.1 hh).2 _ (k h (mem_sdiff.1 hh).2))
    · exact Closed.Roomy.row_le Num.claims passes hρ cap few room hQ (one a k)
  · have ε1 : 1 ≤ ε := by
      have : (2 : ℝ) ^ 256 ≤ Closed.size ρ q N := by exact_mod_cast (not_le.1 hQ).le
      unfold ε eps; linarith only [this]
    refine ⟨fun a k => (chance_le_one _ _).trans (ε1.trans ?_),
      fun a k => (chance_le_one _ _).trans (ε1.trans (one_le_side ε0 (one a k)))⟩
    let s (h) := Closed.side ρ W weak ε { a h with identity := (a h).identity + added m N ε }
    have le (h) (hh : h ∈ univ \ W.C) : ε ≤ s h :=
      one_le_side (W := counting W h) ε0 (each h (mem_sdiff.1 hh).2 _ (k h (mem_sdiff.1 hh).2))
    have mem : W.h ∈ univ \ W.C := mem_sdiff.2 ⟨mem_univ _, fit.honest⟩
    exact (le _ mem).trans (single_le_sum (f := s) (fun h hh => ε0.trans (le h hh)) mem)
end Rime.Reasons.Tops
