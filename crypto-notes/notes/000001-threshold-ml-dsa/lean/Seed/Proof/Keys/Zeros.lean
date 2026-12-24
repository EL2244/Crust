import Seed.Proof.Keys.Law
/-! # The chance of over 32 zeros, and pack -/
noncomputable section
namespace Seed.Keys
open Classical Finset

/-- The count of functions into Zp with at most m zeros. -/
theorem card_few_zeros (n m : ℕ) : #{a : Fin n → Zp | #{u | a u = 0} ≤ m} =
    ∑ k ∈ range (m + 1), n.choose k * 3328 ^ (n - k) := by
  have hfib : ∀ Z : Finset (Fin n), #{a : Fin n → Zp | ({u | a u = 0} : Finset (Fin n)) = Z} = 3328 ^ (n - #Z) := fun Z => by
    have : ({a : Fin n → Zp | ({u | a u = 0} : Finset (Fin n)) = Z} : Finset _) =
        Fintype.piFinset fun u => if u ∈ Z then {0} else univ.erase 0 := by
      ext a
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      refine forall_congr' fun u => ?_
      by_cases hu : u ∈ Z <;> simp [hu]
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite card, card_singleton, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, filter_mem_eq_inter, univ_inter, card_univ_sdiff,
      Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise (f := fun a : Fin n → Zp => ({u | a u = 0} : Finset (Fin n)))
    (t := {Z | #Z ≤ m}) (fun a ha => by simpa using ha)]
  rw [← sum_fiberwise_of_maps_to (s := ({Z | #Z ≤ m} : Finset (Finset (Fin n)))) (t := range (m + 1)) (g := card)
    (fun Z hZ => by simpa [Nat.lt_succ_iff] using hZ)]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [sum_congr rfl (g := fun _ => 3328 ^ (n - k)) fun Z hZ => ?_, sum_const, smul_eq_mul]
  · congr 1
    rw [show n.choose k = #(powersetCard k (univ : Finset (Fin n))) by rw [card_powersetCard, card_univ, Fintype.card_fin]]
    congr 1
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hk', h⟩⟩
  · have hZ := mem_filter.1 hZ
    rw [← hZ.2, ← hfib Z]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hZ.2 ▸ hk', h⟩⟩

theorem zeros_figure : (3329 ^ 8224 - ∑ k ∈ range (32 + 1), (8224 : ℕ).descFactorial k / k.factorial * 3328 ^ (8224 - k)) *
    (10 * 2 ^ 83) ≤ 9 * 3329 ^ 8224 := by
  simp only [sum_range_succ, sum_range_zero]
  decide +kernel

theorem card_vec (n : ℕ) : Fintype.card (Fin n → Zp) = 3329 ^ n := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem many_zeros (n m l : ℕ) (hl : l + m = n) : #{a : Fin n → Zp | ¬ l ≤ #{u | (a * a) u ≠ 0}} +
    ∑ k ∈ range (m + 1), n.descFactorial k / k.factorial * 3328 ^ (n - k) ≤ 3329 ^ n := by
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  rw [← card_few_zeros, ← card_vec]
  refine (card_union_of_disjoint (disjoint_filter.2 fun a _ h h' => h ?_)).symm.trans_le (card_le_univ _)
  · have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun u => a u = 0
    rw [card_univ, Fintype.card_fin] at h1
    rw [filter_congr (q := fun u => ¬ a u = 0) fun u _ => by simp]
    omega
theorem ratio_le {c X M : ℕ} (hM : 0 < M) (h1 : c + X ≤ M) (h2 : (M - X) * (10 * 2 ^ 83) ≤ 9 * M) :
    (c : ℝ) / M ≤ 0.9 / 2 ^ 83 := by
  have h3 : c * (10 * 2 ^ 83) ≤ 9 * M := (Nat.mul_le_mul_right _ (by omega)).trans h2
  have h4 : (c : ℝ) * (10 * 2 ^ 83) ≤ 9 * M := by exact_mod_cast h3
  rw [div_le_div_iff₀ (Nat.cast_pos.2 hM) (by positivity)]
  linarith

theorem none_iff (a : Fin 8224 → Zp) : secret a = none ↔ ¬ 8192 ≤ #{u | (a * a) u ≠ 0} := by
  refine ⟨fun h h' => ?_, secret_neg⟩
  rw [secret_pos h'] at h
  cases h
theorem share_tail (n m l : ℕ) (hl : l + m = n) (E : (Fin n → Zp) → Prop)
    (hE : ∀ a, E a ↔ ¬ l ≤ #{u | (a * a) u ≠ 0})
    (h : (3329 ^ n - ∑ k ∈ range (m + 1), n.descFactorial k / k.factorial * 3328 ^ (n - k)) * (10 * 2 ^ 83) ≤
      9 * 3329 ^ n) : share E ≤ 0.9 / 2 ^ 83 := by
  rw [share_eq, card_vec, filter_congr fun a _ => hE a]
  exact ratio_le (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))) (many_zeros n m l hl) h
theorem keyLikely : KeyLikely := share_tail 8224 32 8192 rfl _ none_iff zeros_figure

/-- Five digits below 5 are fixed by their value in base 5, mod 3329. -/
theorem digits_inj {x y : Fin 5 → Zp} (hx : ∀ e, (x e).val ≤ 4) (hy : ∀ e, (y e).val ≤ 4)
    (h : ∑ e : Fin 5, 5 ^ (e : ℕ) * x e = ∑ e : Fin 5, 5 ^ (e : ℕ) * y e) : x = y := by
  have hc : ∀ z : Fin 5 → Zp, ∑ e : Fin 5, 5 ^ (e : ℕ) * z e =
      (((z 0).val + 5 * (z 1).val + 25 * (z 2).val + 125 * (z 3).val + 625 * (z 4).val : ℕ) : Zp) := fun z => by
    simp only [Fin.sum_univ_five, Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id]
    norm_num
  rw [hc, hc, ZMod.natCast_eq_natCast_iff'] at h
  have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
  have := hy 0; have := hy 1; have := hy 2; have := hy 3; have := hy 4
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have h0 : (x 0).val = (y 0).val := by omega
  have h1 : (x 1).val = (y 1).val := by omega
  have h2 : (x 2).val = (y 2).val := by omega
  have h3 : (x 3).val = (y 3).val := by omega
  have h4 : (x 4).val = (y 4).val := by omega
  funext e
  refine ZMod.val_injective _ ?_
  fin_cases e
  exacts [h0, h1, h2, h3, h4]

theorem pack_inj : Set.InjOn pack {s | InRange 2 s} := fun s hs s' hs' h => by
  funext i k
  have hi := i.isLt; have hk := k.isLt
  have hb : ∀ {s : Vec}, InRange 2 s → ∀ (g : Fin 205) (e : Fin 5), (if h : 5 * g.val + e < 1024 then
      s ⟨(5 * g + e) / 256, by omega⟩ (.ofNat _ (5 * g + e)) + 2 else 0).val ≤ 4 := fun hs g e => by
    split_ifs
    · exact hs _ _
    · simp
  have := congrFun (digits_inj (hb hs ⟨(256 * i + k) / 5, by omega⟩) (hb hs' _) (congrFun h _))
    ⟨(256 * i + k) % 5, by omega⟩
  have e : 5 * ((256 * i.val + k) / 5) + (256 * i + k) % 5 = 256 * i + k := by omega
  simp only [e] at this
  rw [dif_pos (by omega), dif_pos (by omega), add_left_inj] at this
  have e1 : (⟨(256 * i.val + k) / 256, by omega⟩ : Fin 4) = i := Fin.ext (by simp only; omega)
  have e2 : Fin.ofNat 256 (256 * i.val + k) = k := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rwa [e1, e2] at this
end Seed.Keys
