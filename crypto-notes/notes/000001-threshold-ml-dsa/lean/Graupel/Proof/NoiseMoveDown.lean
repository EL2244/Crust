import Graupel.Proof.NoiseMoveBase
import Graupel.Proof.NoiseRuleSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem prod_pos {l s : ℕ} {ps : List ℕ} (sub : ∀ p ∈ ps, p ∈ primes l s) : 0 < ps.prod :=
  List.prod_pos fun p hp => (primes_prime (sub p hp)).pos
theorem tp_coprime {l s : ℕ} {ps : List ℕ} (sub : ∀ p ∈ ps, p ∈ primes l s) (e : ℕ) : IsCoprime (Rows.tp ^ e) ((ps.prod : ℕ) : RingSk) := by
  have c : (769 : ℕ).Coprime ps.prod := Nat.coprime_list_prod_right_iff.2 fun p hp =>
    (Nat.coprime_primes (by norm_num) (primes_prime (sub p hp))).2 fun e => absurd ((List.mem_append.1 (e ▸ sub p hp)).elim
      List.mem_of_mem_take fun h => List.mem_of_mem_drop (List.mem_of_mem_take h)) (by decide)
  exact (c.cast.of_isCoprime_of_dvd_left ⟨-five tpBar, by rw [mul_neg, tp_bar]; norm_num⟩).pow_left
theorem top_coprime {l s p : ℕ} (hl : l ≤ 29) (d : ℕ) (hp : p ∈ chainPrimes.take (l - d)) :
    IsCoprime (p : RingSk) (((dropped l d ++ specials s).prod : ℕ) : RingSk) := by
  have nd := primes_split l d s ▸ primes_nodup hl s
  have pr {q : ℕ} (hq : q ∈ chainPrimes.take (l - d) ++ (dropped l d ++ specials s)) : q.Prime := primes_prime (primes_split l d s ▸ hq)
  exact (Nat.coprime_list_prod_right_iff.2 fun q hq => (Nat.coprime_primes (pr (List.mem_append_left _ hp))
    (pr (List.mem_append_right _ hq))).2 ((List.nodup_append.1 nd).2.2 p hp q hq)).cast
theorem down_sound (down : Down) (x e l d : ℕ) : Sound (.down x e l d) := fun G h ws vs o B g r => by
  obtain ⟨rfl, rfl, -, r, c, near, div, rfl⟩ := r
  obtain ⟨hl, -, K, inv, k, m⟩ := g x (by simp [Step.inputs])
  generalize ws x = w at *
  have split := primes_split w.level d w.special
  have high (p : ℕ) (hp : p ∈ dropped w.level d ++ specials w.special) : p ∈ primes w.level w.special :=
    split ▸ List.mem_append_right _ hp
  have rest : Cong (primes w.level w.special) (Rows.tp ^ w.e * (h.phase w.sub w.c - h.phase w.sub r))
      ((specials w.special).prod * vs x + Rows.tp ^ w.e * (K - h.phase w.sub r)) := by
    convert cong_add inv (cong_refl _ (-(Rows.tp ^ w.e * h.phase w.sub r))) using 1 <;> ring
  obtain ⟨v, hv⟩ : (((dropped w.level d ++ specials w.special).prod : ℕ) : RingSk) ∣
      (specials w.special).prod * vs x + Rows.tp ^ w.e * (K - h.phase w.sub r) :=
    (Rows.prod_dvd_iff _ _ (List.nodup_append.1 (split ▸ primes_nodup hl w.special)).2.1 fun p hp => primes_prime (high p hp)).2
      fun p hp => by
        convert dvd_sub ((phase_cong h w.sub near p hp).mul_left (Rows.tp ^ w.e)) (rest p (high p hp)) using 1
        ring
  have pos := prod_pos high
  refine ⟨v, good ⟨rfl, rfl⟩ ((Nat.sub_le ..).trans hl) (fun p hp => (top_coprime (s := w.special) hl d hp).dvd_of_dvd_mul_left ?_) ?_, ?_⟩
  · have a := (phase_cong h w.sub div p (primes_zero _ ▸ hp)).mul_left (Rows.tp ^ w.e)
    rw [phase_nsmul, phase_sub] at a
    convert dvd_add a (rest p (split ▸ List.mem_append_left _ hp)) using 1
    rw [hv]; ring
  · refine meets_congr (down _ _ (RingSk.ofOk h.S2) _ _ _ _ _ w.sub _ _ (fun σ => σ K / (dropped w.level d ++ specials w.special).prod) B.sub
      (fun σ => by rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right (k σ) (Nat.cast_nonneg _)) m) fun σ => ?_
    have := congrArg σ hv
    rw [List.prod_append] at pos this ⊢
    simp only [phase_eq, under, map_add, map_mul, map_sub, map_pow, map_natCast, Nat.cast_mul] at this ⊢
    have a : ((dropped w.level d).prod : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right pos).ne'
    have b : ((specials w.special).prod : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left pos).ne'
    field_simp
    linear_combination -this
  · refine (tp_coprime (fun p hp => high p (List.mem_append_right _ hp)) w.e).dvd_of_dvd_mul_left ⟨K - h.phase w.sub r, ?_⟩
    rw [List.prod_append, Nat.cast_mul] at hv
    linear_combination -hv
end Graupel.Proof.Noise.Moves
