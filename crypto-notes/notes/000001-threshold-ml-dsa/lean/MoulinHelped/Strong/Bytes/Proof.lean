import Common.Hops.Proof.ToolsHold
import MoulinHelped.Strong.Bytes.Statement
import MoulinHelped.Strong.Proof.Forms
import MoulinHelped.Strong.Proof.Bounded
import MoulinHelped.Proof.ManyKeys.All
/-! # From ideal channels to bytes -/
open Common Moulin.Proof MoulinHelped.ManyKeys MoulinHelped.CleanOnBytes
noncomputable section
namespace MoulinHelped.Strong.OnBytes
open MoulinMajority.Strong (Many keyLoss)
open Finset _root_.Real
open MoulinMajority.CleanOnBytes (hashes_le staged_search staged_fresh)
open Moulin.Proof.Chain (eCell steps_below)
open Common.Hop (tools)
open MoulinHelped.Byte (near_final staged_collide)
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem price_mono {a b x c : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (h : x ≤ c) : MoulinMajority.Mix.price a b x (1 / 2 ^ 512) ≤ MoulinMajority.Mix.price a b c (1 / 2 ^ 512) := by
  unfold MoulinMajority.Mix.price; gcongr
theorem price_nonneg {a b x : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) : 0 ≤ MoulinMajority.Mix.price a b x (1 / 2 ^ 512) := by unfold MoulinMajority.Mix.price; positivity
theorem calls_own (M : ℕ) : (calls M : ℝ) ≤ own M ∧ ((1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ own M := by
  constructor <;> exact_mod_cast (by simp only [own, calls]; omega)
theorem kems_nonneg (k : Kit G) {α : Type} (last) (A : ByteAdversary G α) : 0 ≤ kemTerms' (k := k) last A := by
  have f : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have c : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  exact add_nonneg (by positivity) (abs_nonneg _)
theorem loss_nonneg (B : Adversary G (ℕ × Many)) {e : ℝ} (e0 : 0 ≤ e) :
    0 ≤ loss G B fun κ => World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ B)) + e := by
  refine add_nonneg (by positivity) (sum_nonneg fun κ _ => ?_)
  have a : 0 ≤ World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ B)) + e := add_nonneg (MoulinMajority.Forms.nma_eq _ ▸ MoulinMajority.KeyOnly.nma_nonneg _) e0
  have b : 0 ≤ msis G κ B := ENNReal.toReal_nonneg
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (mul_nonneg (by norm_num) a) _))
    (mul_nonneg (by norm_num) (rpow_nonneg b _))) (by norm_num)
theorem loss_le (B : Adversary G (ℕ × Many)) {e : ℝ} (e0 : 0 ≤ e) {adv} (h : adv ∈ endings) :
    (loss G B fun κ => World.rom.nma65 true (MoulinMajority.Strong.forger G.caps (inner G κ B)) + e) ≤ loss G B fun κ => adv (MoulinMajority.Strong.forger G.caps (inner G κ B)) + e := by
  rcases List.mem_cons.1 h with e | h
  · exact e ▸ le_rfl
  · rw [List.mem_singleton.1 h]
    exact add_le_add le_rfl (sum_le_sum fun κ _ => keyLoss_mono (add_nonneg (MoulinMajority.Forms.nma_eq _ ▸ MoulinMajority.KeyOnly.nma_nonneg _) e0)
      (add_le_add ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl))
theorem search_calls {M j : ℕ} (hj : j ≤ 2 ^ 73 * (2 ^ 30 * (M + 2) + 2)) : ((j + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ forgerCalls M := by
  exact_mod_cast (by simp only [forgerCalls]; omega)

attribute [local irreducible] forgerCalls
theorem againstClassical : AgainstClassical := fun G k M n A ok hs hn hA hM => by
  intro c
  have hv := (tools.meets _ _ _ _ ByteMove.isOra).1 A n hA
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k _ ok A _ M hv hM
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := forgery_le ok.1 (M := 2 ^ 30 * (M + 2)) hs _ _ hu hs' (e := (2 * n + forgerCalls M) / 2 ^ 512)
    (fun j hj => by
      rw [staged_search]; simp only [Gains.counted, Nat.cast_ofNat]
      have := search_calls hj
      refine max_le (div_nonneg (add_nonneg (by positivity) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)) ?_
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    (fun j hj ε h => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2))) (by have := hs.2.2.2; omega) hs.2.2.1 h
      simp only [Gains.counted]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, sqrt_nonneg _⟩)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p1 := MoulinMajority.CleanOnBytes.pairs_le (c := c) (x := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Gains.counted n).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ c ^ 2 / 2 / 2 ^ 512 := by
    rw [staged_collide]; simp only [Gains.counted, Nat.cast_ofNat]
    exact (le_max_right _ _).trans (MoulinMajority.CleanOnBytes.pairs_le (by positivity) (by simp only [c]; linarith))
  have two : 7 * c ^ 2 / 2 ^ 512 = 6 * c ^ 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 := by ring
  have fin (last) (z y : ℝ) (z0 : 0 ≤ z) (hy : y ≤ z + c ^ 2 / 2 / 2 ^ 512) (h : Close' (k := k) last (Gains.counted n) M A y) :
      (onBytes k last).chance A ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 := by
    unfold Close' Near at h
    simp only [Gains.counted, Nat.cast_ofNat, max_self, mul_zero, add_zero] at h
    have h' := h.trans (sqrt_le_sqrt (show _ ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 by rw [two]; linarith))
    exact (sqrt_le_sqrt_iff (add_nonneg (add_nonneg (add_nonneg z0 (kems_nonneg ..)) (by positivity)) (by positivity))).1 h'
  have e0 : (0 : ℝ) ≤ (2 * n + forgerCalls M) / 2 ^ 512 := div_nonneg (add_nonneg (by positivity) (Nat.cast_nonneg _)) (pow_nonneg zero_le_two _)
  exact fun adv ha => fin _ _ _ ((loss_nonneg _ e0).trans (loss_le _ e0 ha)) (K.trans (add_le_add (loss_le _ e0 ha) p2))
    ((ManyKeys.linked G k _ (wins false) ok fun _ _ _ => rfl).1 A _ M hv hM)

theorem againstQuantum : AgainstQuantum := fun G k M n d h A ok hs hn hA hM => by
  intro c x₀
  have hv := MoulinMajority.Mix.claim _ _ _ _ _ A n d h hA
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k _ ok A.shadow _ M hv hM
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ 3 * n := by positivity
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := forgery_le ok.1 (M := 2 ^ 30 * (M + 2)) hs _ _ hu hs'
    (e := (√((2 * h + forgerCalls M) / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2)
    (fun j hj => by
      rw [staged_search]; simp only [MoulinMajority.Mix.mixed, Gains.quantum, Nat.cast_ofNat]
      have := search_calls hj
      refine max_le (sq_nonneg _) ?_
      rw [mul_one_div, mul_one_div, add_comm (2 * h : ℝ)]
      gcongr)
    (fun j hj ε e => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2) + 2 * h)) (by have := hs.2.2.2; omega) hs.2.2.1 e
      simp only [MoulinMajority.Mix.mixed, Gains.quantum]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, le_rfl⟩)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := calls M + 2 * h) (by positivity) (by simp only [c]; linarith)
  have p1 := price_mono (b := 3 * d) (c := c) (x := calls M + 2 * h) n0 (by positivity) (by simp only [c]; linarith)
  have p2 : ((((MoulinMajority.Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512) := by
    rw [staged_collide]; simp only [MoulinMajority.Mix.mixed, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
    exact price_mono n0 (by positivity) (by simp only [c]; linarith)
  have p0 := price_nonneg (b := 3 * d) (x := calls M + 2 * h) n0 (by positivity)
  have fin (last) (z y : ℝ) (hy : y ≤ z + MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))
      (hc : Close' (k := k) last (MoulinMajority.Mix.mixed n d h) M A.shadow y) : (onBytes k last).chance A.shadow ≤
      (x₀ + √(z + kemTerms' (k := k) last A.shadow + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
    unfold Close' at hc
    simp only [MoulinMajority.Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num] at hc
    rw [max_eq_right p0] at hc
    have hx : max 0 (2 * √(2 * d * n * (2 / 2 ^ 256 : ℝ))) + 3 * max 0 (2 * √(2 * d * n * ((calls M : ℝ) / 2 ^ 512))) ≤ x₀ := by
      rw [max_eq_right (by positivity), max_eq_right (by positivity),
        show (2 * d * n * (2 / 2 ^ 256) : ℝ) = 2 ^ 2 * (d * n / 2 ^ 256) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have : √(2 * d * n * ((calls M : ℝ) / 2 ^ 512)) ≤ √(2 * d * n * own M / 2 ^ 512) := by
        rw [mul_div_assoc]; gcongr
      simp only [x₀]; linarith
    have := near_final (B₁ := z + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512)
      (B₂ := 2 * MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512)) hc (Byte.chance_nonneg _ _) hx (by linarith) le_rfl
    refine this.trans_eq ?_
    congr 3; ring
  exact fun adv ha => fin _ _ _ (K.trans (add_le_add (loss_le _ (sq_nonneg _) ha) p2)) ((ManyKeys.linked G k _ (wins false) ok fun _ _ _ => rfl).1 A.shadow _ M hv hM)
theorem bounded : Bounded := fun G k α A n M ok hA hM =>
  ⟨_, by convert Strong.bounded G α (reduced (k := k) A) ok.1, (ManyKeys.linked G k α _ ok fun _ _ _ => rfl).2.1 A n M hA hM⟩
end MoulinHelped.Strong.OnBytes
