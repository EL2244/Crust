import Aggregate.Inner.Proof.Verifier.Mass
open Compressed

open Finset Polynomial

namespace Aggregate.Iop.Inner

theorem brv13_eq (y : ℕ) :
    brv13 y = ∑ j : Fin 13, 2 ^ (j : ℕ) * if y.testBit (12 - j) then 1 else 0 := by
  rw [brv13, ← sum_range_reflect, sum_range]
  refine sum_congr rfl fun j _ => ?_
  have : 12 - (13 - 1 - (j : ℕ)) = j := by have := j.2; omega
  rw [this]
  split_ifs <;> simp

theorem brv13_lt (y : ℕ) : brv13 y < 8192 := by
  rw [brv13_eq]
  exact bits_lt 13 _ fun _ => by split_ifs <;> simp

theorem brv13_inj {y y' : ℕ} (hy : y < 8192) (hy' : y' < 8192) (h : brv13 y = brv13 y') :
    y = y' := by
  rw [brv13_eq, brv13_eq] at h
  have h1 := bits_inj 13 _ _ (fun _ => by split_ifs <;> simp) (fun _ => by split_ifs <;> simp) h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 13
  · have h2 := congrFun h1 ⟨12 - i, by omega⟩
    simp only [show 12 - (12 - i) = i by omega] at h2
    cases e : y.testBit i <;> cases e' : y'.testBit i <;> simp [e, e'] at h2 ⊢
  · have h64 : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem order_full (p g : ℕ) [Fact p.Prime] (fs : List ℕ) (hg : g % p ≠ 0)
    (hfs : (p - 1).primeFactorsList.all (· ∈ fs) = true)
    (h : fs.all (fun r => g ^ ((p - 1) / r) % p != 1) = true) : orderOf (g : ZMod p) = p - 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hg0 : (g : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun e => hg (Nat.mod_eq_zero_of_dvd e)
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hg0)
    fun r hr hdvd e => ?_
  have h1 : r ∈ fs := by
    simpa using List.all_eq_true.1 hfs r
      ((Nat.mem_primeFactorsList (by omega)).2 ⟨hr, hdvd⟩)
  have h2 := List.all_eq_true.1 h r h1
  rw [cast_pow_mod, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_mod,
    Nat.mod_eq_of_lt hp] at e
  simp [e] at h2

theorem gen_order (π : Fin 2) : orderOf (gen π : ZMod (prime π)) = prime π - 1 := by
  fin_cases π
  · exact @order_full 8380417 10 ⟨prime_prime 0⟩ [2, 3, 11, 31] (by norm_num)
      (by simp [Nat.primeFactorsList_ofNat]) (by decide +kernel)
  · exact @order_full 8257537 5 ⟨prime_prime 1⟩ [2, 3, 7] (by norm_num)
      (by simp [Nat.primeFactorsList_ofNat]) (by decide +kernel)

theorem injOn_of_bounds (π : Fin 2) (P : Set (ℕ × ℕ)) (hP : ∀ x ∈ P, x.1 < 512 ∧ x.2 < 8192) :
    Set.InjOn (regPoint π) P := by
  rintro ⟨k, y⟩ hx₀ ⟨k', y'⟩ hx₀' h
  have hx : k < 512 ∧ y < 8192 := hP _ hx₀
  have hx' : k' < 512 ∧ y' < 8192 := hP _ hx₀'
  have hb := brv13_lt y
  have hb' := brv13_lt y'
  have hc : ((prime π - 1) / 8192 = 1023 ∧ prime π - 1 = 8380416) ∨
      ((prime π - 1) / 8192 = 1008 ∧ prime π - 1 = 8257536) := by
    fin_cases π
    · exact Or.inl (by decide +kernel)
    · exact Or.inr (by decide +kernel)
  have he : k + brv13 y * ((prime π - 1) / 8192) = k' + brv13 y' * ((prime π - 1) / 8192) := by
    refine pow_injOn_Iio_orderOf ?_ ?_ h <;> rw [gen_order, Set.mem_Iio] <;>
      rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega
  have hk : k = k' ∧ brv13 y = brv13 y' := by
    rcases hc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at he <;> omega
  rw [hk.1, brv13_inj hx.2 hx'.2 hk.2]

theorem mem_positions (x : ℕ × ℕ) :
    x ∈ (positions : Set (ℕ × ℕ)) ↔ x.1 < 512 ∧ x.2 < 8192 := by
  simp only [positions, coe_product, coe_range, Set.mem_prod, Set.mem_Iio]

theorem regPoint_injOn (π : Fin 2) : Set.InjOn (regPoint π) positions :=
  injOn_of_bounds π _ fun x => (mem_positions x).1

theorem prod_le_mean_pow {n : ℕ} (hn : 0 < n) (z : Fin n → ℚ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin n => (n : ℝ)⁻¹)
    (fun i => (z i : ℝ)) (fun _ _ => by positivity) (by simp [hn'.ne'])
    (fun i _ => by exact_mod_cast hz i)
  have h0 : ∀ i, (0 : ℝ) ≤ z i := fun i => by exact_mod_cast hz i
  rw [Real.finsetProd_rpow _ _ fun i _ => h0 i, ← mul_sum] at h
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => h0 i) _) h n
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => h0 i) hn.ne', inv_mul_eq_div] at h1
  exact_mod_cast h1

theorem queryAt_eq (f y' wd : ℕ) :
    queryAt f y' wd = (wd / 2 ^ 16 % 512, y' * 2 ^ (13 - f) + wd % 2 ^ (13 - f)) := by
  rw [queryAt, Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]

def stratum (S : Finset (ℕ × ℕ)) (f y' : ℕ) : Finset (ℕ × ℕ) :=
  S.filter fun x => x.2 / 2 ^ (13 - f) = y'

theorem stratum_chance (S : Finset (ℕ × ℕ)) {f : ℕ} (hf : f ≤ 13) (y' : ℕ) :
    chance {wd : Fin (2 ^ 64) | queryAt f y' wd ∈ S} ≤
      (stratum S f y').card * 2 ^ f / (8192 * 512) := by
  classical
  let T := stratum S f y' ×ˢ range (2 ^ 39) ×ˢ range (2 ^ (3 + f))
  have hB : 0 < 2 ^ (13 - f) := by positivity
  have hsplit : 2 ^ 16 = 2 ^ (13 - f) * 2 ^ (3 + f) := by rw [← pow_add]; congr 1; omega
  have h : {wd : Fin (2 ^ 64) | queryAt f y' wd ∈ S}.ncard ≤ (↑T : Set ((ℕ × ℕ) × ℕ × ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn
      (fun wd => (queryAt f y' wd, (wd : ℕ) / 2 ^ 25, (wd : ℕ) % 2 ^ 16 / 2 ^ (13 - f)))
      (fun wd hwd => ?_) (fun wd _ wd' _ e => ?_) T.finite_toSet
    · have h1 := wd.2
      have h2 : (wd : ℕ) % 2 ^ 16 / 2 ^ (13 - f) < 2 ^ (3 + f) :=
        Nat.div_lt_of_lt_mul (hsplit ▸ Nat.mod_lt _ (by norm_num))
      simp only [T, stratum, coe_product, coe_range, coe_filter, Set.mem_prod, Set.mem_Iio,
        Set.mem_ofPred_eq]
      refine ⟨⟨hwd, ?_⟩, by omega, h2⟩
      rw [queryAt_eq, mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), add_zero]
    · simp only [queryAt_eq, Prod.mk.injEq, add_right_inj] at e
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
      have hd : 2 ^ (13 - f) ∣ 2 ^ 16 := Dvd.intro _ hsplit.symm
      have e5 : (wd : ℕ) % 2 ^ 16 = (wd' : ℕ) % 2 ^ 16 := by
        rw [← Nat.div_add_mod ((wd : ℕ) % 2 ^ 16) (2 ^ (13 - f)), e4, Nat.mod_mod_of_dvd _ hd, e2,
          ← Nat.mod_mod_of_dvd (wd' : ℕ) hd, Nat.div_add_mod]
      apply Fin.ext
      omega
  rw [Set.ncard_coe_finset] at h
  simp only [T, card_product, card_range] at h
  have h' : (({wd : Fin (2 ^ 64) | queryAt f y' wd ∈ S}.ncard : ℕ) : ℚ) ≤
      (stratum S f y').card * (2 ^ 39 * (2 ^ 3 * 2 ^ f)) := by
    rw [← pow_add 2 3 f]; exact_mod_cast h
  rw [OpFrame.chance_eq, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h' (by norm_num)).trans (le_of_eq ?_)
  push_cast
  ring

theorem strata_sum (S : Finset (ℕ × ℕ)) (f : ℕ) :
    ∑ y' : Fin (2 ^ f), (stratum S f y').card ≤ S.card := by
  rw [← sum_range fun y' => (stratum S f y').card]
  simp only [stratum]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem family_chance (S : Finset (ℕ × ℕ)) {f : ℕ} (hf : f ≤ 13) :
    ∏ y' : Fin (2 ^ f), chance {wd : Fin (2 ^ 64) | queryAt f y' wd ∈ S} ≤
      ((S.card : ℚ) / (8192 * 512)) ^ 2 ^ f := by
  refine (prod_le_mean_pow (by positivity) _ fun _ => chance_nonneg _).trans ?_
  refine pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => chance_nonneg _) (by positivity)) ?_ _
  have h1 := sum_le_sum fun (y' : Fin (2 ^ f)) (_ : y' ∈ univ) => stratum_chance S hf y'
  rw [← sum_div, ← sum_mul] at h1
  have h2 : (∑ y' : Fin (2 ^ f), ((stratum S f y').card : ℚ)) ≤ S.card := by
    exact_mod_cast strata_sum S f
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  push_cast
  rw [div_mul_eq_mul_div]
  gcongr

theorem sum_set_bits : ∀ (n t : ℕ), t < 2 ^ n →
    ∑ f ∈ range n, (if t.testBit f then 2 ^ f else 0) = t
  | 0, t, h => by simp at h ⊢; omega
  | n + 1, t, h => by
    have ih := sum_set_bits n (t / 2) (by rw [pow_succ] at h; omega)
    rw [sum_range_succ']
    have : ∑ f ∈ range n, (if t.testBit (f + 1) then 2 ^ (f + 1) else 0) = 2 * (t / 2) := by
      conv_rhs => rw [← ih, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [this, Nat.testBit_zero]
    split_ifs with h0 <;> simp at h0 <;> omega

theorem queries_land {t capLog : ℕ} (hc : capLog ≤ 13) (ht : t < 2 ^ (capLog + 1))
    (S : Finset (ℕ × ℕ)) : chance {wd : Query t capLog → Fin (2 ^ 64) |
      ∀ j, queryAt j.1 j.2 (wd j) ∈ S} ≤ ((S.card : ℚ) / (8192 * 512)) ^ t := by
  classical
  refine le_trans (chance_pi fun j : Query t capLog =>
    {wd : Fin (2 ^ 64) | queryAt j.1 j.2 wd ∈ S}).le ?_
  rw [Fintype.prod_sigma]
  conv_rhs => rw [← sum_set_bits _ t ht, sum_range, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun f _ => prod_nonneg fun _ _ => chance_nonneg _) fun f _ => ?_
  have key : ∀ n, n = (if t.testBit f then 2 ^ (f : ℕ) else 0) →
      ∏ y' : Fin n, chance {wd : Fin (2 ^ 64) | queryAt f y' wd ∈ S} ≤
        ((S.card : ℚ) / (8192 * 512)) ^ n := by
    intro n hn
    split_ifs at hn <;> subst hn
    · exact family_chance S (by have := f.2; omega)
    · simp
  exact key _ rfl

theorem queryAt_mem {f y' : ℕ} (hf : f ≤ 13) (hy : y' < 2 ^ f) (wd : ℕ) :
    queryAt f y' wd ∈ positions := by
  have h1 : wd % 2 ^ (13 - f) < 2 ^ (13 - f) := Nat.mod_lt _ (by positivity)
  have h2 : (y' + 1) * 2 ^ (13 - f) ≤ 2 ^ f * 2 ^ (13 - f) := Nat.mul_le_mul_right _ hy
  rw [← pow_add, show f + (13 - f) = 13 by omega, add_mul] at h2
  simp only [queryAt_eq, positions, mem_product, mem_range]
  omega

theorem queries_roots {t capLog : ℕ} (hc : capLog ≤ 13) (ht : t < 2 ^ (capLog + 1)) (π : Fin 2)
    (P : Finset (ℕ × ℕ)) (hinj : Set.InjOn (regPoint π) P)
    (hmem : ∀ {f y' : ℕ}, f ≤ 13 → y' < 2 ^ f → ∀ wd, queryAt f y' wd ∈ P)
    (D : ℕ) (G : (F π)[X]) (hG : G ≠ 0) (hD : G.natDegree < D) :
    chance {wd : Query t capLog → Fin (2 ^ 64) | ∀ j, G.eval (algebraMap (ZMod (prime π)) (F π)
      (regPoint π (queryAt j.1 j.2 (wd j)))) = 0} ≤ (((D : ℚ) - 1) / (8192 * 512)) ^ t := by
  classical
  let pt : ℕ × ℕ → F π := fun x => algebraMap (ZMod (prime π)) (F π) (regPoint π x)
  let S := P.filter fun x => G.eval (pt x) = 0
  have hS : S.card ≤ G.natDegree := by
    refine le_trans (card_le_card_of_injOn pt (t := G.roots.toFinset) (fun x hx => ?_)
      fun x hx y hy e => ?_) ((Multiset.toFinset_card_le _).trans (card_roots' G))
    · simpa [hG] using (mem_filter.1 hx).2
    · exact hinj (mem_filter.1 hx).1 (mem_filter.1 hy).1
        ((algebraMap (ZMod (prime π)) (F π)).injective e)
  refine le_trans (le_trans (chance_mono ?_) (queries_land hc ht S)) ?_
  · intro wd hwd j
    refine mem_filter.2 ⟨hmem (by have := j.1.2; omega) ?_ _, hwd j⟩
    have := j.2.2
    split_ifs at this
    · exact this
    · omega
  · have : (S.card : ℚ) + 1 ≤ D := by exact_mod_cast lt_of_le_of_lt hS hD
    gcongr
    linarith

theorem queries_land_of_subset {t capLog : ℕ} (hc : capLog ≤ 13) (ht : t < 2 ^ (capLog + 1))
    (P : Finset (ℕ × ℕ)) : ∀ S ⊆ P, chance {wd : Query t capLog → Fin (2 ^ 64) |
      ∀ j, queryAt j.1 j.2 (wd j) ∈ S} ≤ ((S.card : ℚ) / (8192 * 512)) ^ t :=
  fun S _ => queries_land hc ht S

theorem queries_sound : QueriesStmt := by
  intro t capLog hc ht
  refine ⟨queries_land_of_subset hc ht positions, ?_⟩
  intro π
  exact queries_roots hc ht π positions (regPoint_injOn π) (@queryAt_mem)

end Aggregate.Iop.Inner
