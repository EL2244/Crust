import MoulinMajority.Counted.Kept.Proof.Base
import MoulinMajority.Counted.Kept.Proof.ShelfMid
import MoulinMajority.Counted.Proof.Forgery.AnsLay
open MoulinMajority.Counted.Forgery
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Gen
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
variable {L : Lent} {low : Bool} {a g b i j u v p m m' ℓ k t₀ : ℕ} {N S : _root_.Cost.Val} {T C : Ab'} {c : ℕ → ℕ} {t : List ℕ} {s : Shape}

instance (priority := 1200) siz_span {l w : ℕ} : Siz (Ab'.span l w) (max (w + 1) 3) := ⟨le_rfl⟩
theorem gt_far : Gt' L a g far (midAb N b i j u v) (kn (num (i - 193 + (j - 25337)))) (2 * i.size + 2 * j.size + 44) := by
  have := Nat.size_le_size (Nat.sub_le i 193); have := Nat.size_le_size (Nat.sub_le j 25337)
  exact Gt'.le inferInstance (by simp +ground only []; omega)
theorem once_le {n P x : ℕ} (h : n ≤ 1088 * P + 1 ∨ 2 ^ 28 ≤ 1088 * P) : once (Ans.skip (n - 10240)) x ≤ if 9 < P then x else 0 := by
  unfold once Ans.skip; split_ifs <;> omega
abbrev row : List ℕ := [19273, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1]
theorem read_le (ha : b ≤ a) : 5 * b + (520 + b + 2 * a) * a ≤ (525 + 3 * a) * a := by nlinarith
theorem ends_near (r : Row c 3 t row) (hb : b ≤ 300) (ha : b ≤ a) (hi : i ≤ 193) (hj : j ≤ 25337) (hk : u + v ≤ 1274)
    (B : Gt' (lanes low a 0 2 (.table S (.bits 268435457))) a g (.ite carry long brief) (finAb N b i j u v C T) (midAb N b i j u v) m)
    (B' : Gt' (lanes low a 0 2 (.table S (.bits 268435457))) a g mid (midAb N b i j u v) (outAb b u v) m')
    (h : m + m' + 2 * (u + v) + 2 * i.size + 2 * j.size ≤ 7066 + 7 * ℓ.size + 3 * b + (520 + b + 2 * a) * a) (hs : (finAb N b i j u v C T).Has s) :
    ∃ x ∈ lay (lanes low a 0 2 (.table S (.bits 268435457))) a g fin s, ∀ d, x.pre + (x.back d).1 + 3 ≤ ends c a g 3 (u + v) ℓ (perms 3 d) := by
  have e : i - 193 + (j - 25337) = 0 := by omega
  have H := (tot_after B (tot_after (gt_pair (h := gt_far) (h' := B')) (tot_test (c := .comp twoL .snd) (c' := .comp readL .snd) gt_fst
    (by rw [if_pos e]; exact tot_after gt_snd (tot_digest nz_heldL (by decide)))))).trade
    (f' := fun n => 14914 + 7 * ℓ.size + once (Ans.skip (n - 10240)) 5401 + (3 * min n 10241 + min n 268435456 + 2 * min (n - 10240) 268425217))
    (e' := fun n => 525 + 3 * a + (641 + min (max 2 (n + 1)) (268435457 + 1) + 2 * a)) fun n => by
      have := read_le ha
      rw [Nat.add_mul (525 + 3 * a)]
      generalize (641 + _ + 2 * a) * a = X; generalize 3 * min n 10241 + min n 268435456 + 2 * min (n - 10240) 268425217 = Y
      simp +ground only []
      unfold once; split_ifs <;> omega
  refine tot_ends H hs r (by decide) (width_stream (by decide)) fun n P n1 n2 => ⟨?_, ?_, ?_⟩
  · have := once_le (x := 5401) n2
    split_ifs at this <;> omega
  · rw [if_pos hk]
    have := sponge_two (m := u + v + 899) (j := 3) (z := max (1 + 1) 3 + (max (4 + 1) 3 + (max (b + 1) 3 + (max (u + 1) 3 + max (v + 553 + 1) 3 + 1) + 1) + 1 +
      (Nat.size 10240 + 1) + 1) + 1) (z' := max (1 + 1) 3 + (max (4 + 1) 3 + (max (b + 1) 3 + (max (u + 1) 3 + max (v + 553 + 1) 3 + 1) + 1) + 1 +
      (Nat.size 268425216 + 1) + 1) + 1) (by simp +ground only []; omega) (by simp +ground only []; omega) n2 (by decide)
    simp only [one_mul] at this ⊢; omega
  · rw [if_pos hk]; omega
theorem ends_far (r : Row c 3 t row) (hb : b ≤ 300) (ha : b ≤ a) (hi : ¬ (i ≤ 193 ∧ j ≤ 25337)) (hu : u ≤ 1088) (hv : v ≤ 1088) {τ : Shape}
    (B : Gt' (lanes low a 0 2 τ) a g (.ite carry long brief) (finAb N b i j u v C T) (midAb N b i j u v) m)
    (B' : Gt' (lanes low a 0 2 τ) a g mid (midAb N b i j u v) (outAb b u v) m')
    (h : m + m' + 2 * i.size + 2 * j.size ≤ 6000 + 7 * ℓ.size + 3 * b + (520 + b + 2 * a) * a) (hs : (finAb N b i j u v C T).Has s) :
    ∃ x ∈ lay (lanes low a 0 2 τ) a g fin s, ∀ d, x.pre + (x.back d).1 + 3 ≤ ends c a g 3 (u + v) ℓ (perms 3 d) := by
  have e : ¬ i - 193 + (j - 25337) = 0 := by omega
  have H := (tot_after B (tot_after (gt_pair (h := gt_far) (h' := B')) (tot_test (c := .comp twoL .snd) (c' := .comp readL .snd) gt_fst
    (by rw [if_neg e]; exact tot_after gt_snd nz_twoL.tot)))).trade
    (f' := fun n => 12200 + 7 * ℓ.size + once (Ans.skip (n - 10240)) 6400 +
      (min n 10241 + min n 10240 + min (Ans.skip (n - 10240)) 268425217 + min n 268435456))
    (e' := fun n => 525 + 3 * a) fun n => by
      have := read_le ha
      generalize min n 10241 + min n 10240 + min (Ans.skip (n - 10240)) 268425217 + min n 268435456 = Y
      simp +ground only []
      unfold once; split_ifs <;> omega
  refine tot_ends H hs r (by decide) (width_stream (by decide)) fun n P n1 n2 => ⟨?_, ?_, by omega⟩
  · have := once_le (x := 6400) n2; have := two_le n2
    generalize min n 10241 + min n 10240 + min (Ans.skip (n - 10240)) 268425217 + min n 268435456 = Y at *
    split_ifs at * <;> omega
  · refine (sponge_two (m := u + v + 899) (j := 3) (by simp +ground only []; omega) (by simp +ground only []; omega) n2 (by decide)).trans ?_
    simp only [one_mul]; omega
end MoulinMajority.Counted.Kept.Gen
