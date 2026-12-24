import Rime.Proof.Lemmas.Sampler.Law

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler

lemma bitsNat_lt (X : ℕ → Bool) (pos : ℕ → ℕ) (k : ℕ) : bitsNat X pos k < 2 ^ k := by
  unfold bitsNat
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> rw [pow_succ] <;> omega

lemma foldl_inv (c : ℕ → Bool) (F : (ℤ × ℤ × Bool × List ℤ) → ℕ → (ℤ × ℤ × Bool × List ℤ))
    (hF : ∀ st g, ∃ x, (F st g).2.2.2 = x :: st.2.2.2 ∧ (x ≠ 0 → c g = true))
    (init : ℤ × ℤ × Bool × List ℤ) (hinit : init.2.2.2 = []) :
    ∀ n, ((List.range n).foldl F init).2.2.2.reverse.length = n ∧
      ∀ k, ((List.range n).foldl F init).2.2.2.reverse.getD k 0 ≠ 0 → c k = true := by
  intro n
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨x, hx, hxc⟩ := hF ((List.range n).foldl F init) n
    rw [hx, List.reverse_cons]
    refine ⟨by rw [List.length_append, ih.1]; rfl, fun k hk => ?_⟩
    rw [List.getD_eq_getElem?_getD] at hk
    by_cases hlt : k < n
    · rw [List.getElem?_append_left (by rw [ih.1]; exact hlt)] at hk
      exact ih.2 k (by rw [List.getD_eq_getElem?_getD]; exact hk)
    · rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1] at hk
      by_cases hkn : k = n
      · subst hkn
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hk
        exact hxc hk
      · rw [List.getElem?_eq_none (by simp; omega)] at hk
        exact absurd rfl hk

lemma pList_cut (num den : ℕ) (m : List ℕ) (k : ℕ) (hk : (pList num den m).getD k 0 ≠ 0) :
    inCut num den m.length k = true := by
  unfold pList at hk
  refine (foldl_inv (inCut num den m.length) _ ?_ _ rfl 256).2 k hk
  intro st g
  split_ifs with h <;> first
    | exact ⟨0, rfl, fun h0 => absurd rfl h0⟩
    | (refine ⟨_, rfl, fun _ => ?_⟩
       simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
       exact h.2)

lemma weight_pos_cut (num den : ℕ) (k : ℕ) (hk0 : 0 < k)
    (hk : 0 < (weights num den).getD k 0) : inCut num den (ladder num den).length k = true := by
  apply pList_cut num den (ladder num den) k
  intro h0
  unfold weights weightsOf at hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop] at hk
  rw [List.getD_eq_getElem?_getD] at h0
  cases hp : (pList num den (ladder num den))[1 + k']? with
  | none => rw [hp] at hk; simp at hk
  | some x =>
    rw [hp] at hk
    rw [show k' + 1 = 1 + k' by omega, hp] at h0
    simp only [Option.getD_some] at h0
    simp only [Option.map_some, Option.getD_some, h0, zero_mul, Int.zero_fdiv] at hk
    exact lt_irrefl 0 hk

lemma le_cut_of_inCut (num den j k : ℕ) (hden : 0 < den) (hk : k < 256) (h : inCut num den j k = true) :
    k ≤ min 255 (Nat.sqrt (144 * num / (4 ^ j * den))) := by
  unfold inCut at h
  rw [decide_eq_true_eq] at h
  refine le_min (by omega) (Nat.le_sqrt'.2 ?_)
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by positivity) hden)]
  linarith [h]

lemma le_cut_of_pos (num den k : ℕ) (hden : 0 < den) (hk : k < 256)
    (hpos : 0 < (weights num den).getD k 0) :
    k ≤ min 255 (Nat.sqrt (144 * num / (4 ^ (ladder num den).length * den))) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  · exact le_cut_of_inCut num den _ k hden hk (weight_pos_cut num den k h0 hpos)

def ladTot (m : List ℕ) : ℤ := ((List.range m.length).map fun l => (m.getD l 0 : ℤ) * 2 ^ l).sum

lemma ladTot_even_of_head (a : ℕ) (rest : List ℕ) (ha : a % 2 = 0) : 2 ∣ ladTot (a :: rest) := by
  unfold ladTot
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  apply dvd_add
  · simp only [List.getD_cons_zero, pow_zero, mul_one]
    exact_mod_cast Nat.dvd_of_mod_eq_zero ha
  · apply List.dvd_sum
    intro x hx
    simp only [List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨l, _, rfl⟩ := hx
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero l)) _

lemma ladder_even (num den : ℕ) : 2 ∣ ladTot (ladder num den) := by
  unfold ladder
  split
  · simp [ladTot]
  · rename_i m0 rest _
    exact ladTot_even_of_head _ rest (by omega)

lemma half_eq (m : List ℕ) (h : 2 ∣ ladTot m) : 2 * half m = ladTot m := by
  unfold half
  obtain ⟨c, hc⟩ := h
  change 2 * Int.fdiv (ladTot m) 2 = ladTot m
  rw [hc, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num : (0 : ℤ) ≤ 2),
    Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

lemma wsum_le_all (ws : List ℕ) (bit : ℕ → Bool) (off : ℕ) :
    wsum ws bit off ≤ wsum ws (fun _ => true) off := by
  induction ws generalizing off with
  | nil => exact le_rfl
  | cons w ws ih =>
    simp only [wsum, if_true]
    split_ifs <;> linarith [ih (off + 1)]

lemma ladSum_all (m : List ℕ) : ladSum m (fun _ => true) = ladTot m := by
  unfold ladSum ladTot
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [if_true, List.map_const', List.sum_replicate, List.length_range]
  ring

lemma ladSum_nonneg (m : List ℕ) (bit : ℕ → Bool) : 0 ≤ ladSum m bit := by
  rw [ladSum_eq]; exact Nat.cast_nonneg _

lemma ladSum_le (m : List ℕ) (bit : ℕ → Bool) : ladSum m bit ≤ ladTot m := by
  rw [← ladSum_all, ladSum_eq, ladSum_eq]
  exact_mod_cast wsum_le_all _ _ _

theorem bound_holds (num den : ℕ) (hden : 0 < den) (h : AliasExact (weights num den)) :
    BoundHolds num den := by
  intro X b1 b2 g hB
  obtain ⟨thr, al, ht, _, _, hrange, _, hpos⟩ := h
  have hblk : blk num den = ⟨ladder num den, thr, al⟩ := by unfold blk; rw [ht]; rfl
  unfold value
  dsimp only
  rw [hB, hblk]
  dsimp only
  set m := ladder num den with hm
  set cut := min 255 (Nat.sqrt (144 * num / (4 ^ m.length * den)))
  have hidx : idxOf X g < 256 := bitsNat_lt X _ 8
  have hmag : magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) ≤ cut := by
    unfold magOf
    dsimp only
    split_ifs with hlt
    · have h0 : 0 < thr.getD (idxOf X g) 0 := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
      exact le_cut_of_pos num den _ hden hidx ((hpos _ hidx).1 h0)
    · exact le_cut_of_pos num den _ hden (hrange _ hidx).2.2
        ((hpos _ hidx).2 (hrange _ hidx).2.1)
  have hL0 := ladSum_nonneg m (ladBit X b1.m.sum g)
  have hL1 := ladSum_le m (ladBit X b1.m.sum g)
  have hh := half_eq m (ladder_even num den)
  have hsgn : |(1 : ℤ) - 2 * (if X (352 + g) then 1 else 0)| = 1 := by split_ifs <;> norm_num
  unfold bound
  rw [← hm]
  have hmagZ : ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) ≤ (cut : ℤ) := by
    exact_mod_cast hmag
  have h2 : (0 : ℤ) < 2 ^ m.length := by positivity
  calc |2 ^ m.length * ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) *
          (1 - 2 * (if X (352 + g) then 1 else 0)) + ladSum m (ladBit X b1.m.sum g) - half m|
      ≤ |2 ^ m.length * ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) *
          (1 - 2 * (if X (352 + g) then 1 else 0))| + |ladSum m (ladBit X b1.m.sum g) - half m| := by
        rw [add_sub_assoc]; exact abs_add_le _ _
    _ ≤ 2 ^ m.length * (cut : ℤ) + half m := by
        rw [abs_mul, hsgn, mul_one, abs_mul, abs_of_pos h2, abs_of_nonneg (Nat.cast_nonneg _)]
        refine add_le_add (mul_le_mul_of_nonneg_left hmagZ h2.le) ?_
        rw [abs_le]; constructor <;> linarith

end Rime.Lemmas.Sampler
