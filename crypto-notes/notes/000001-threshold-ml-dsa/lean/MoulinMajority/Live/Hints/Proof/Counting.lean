import MoulinMajority.Live.Hints.Proof.CountingCross
/-! # The least offset and the count by inclusion and exclusion -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games
open scoped ENNReal

theorem score_eq (p : Digits) : score row p = (total fun i => res (p i) : ℕ) := by
  rw [score, total, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ψ, res, ZMod.val_natCast 1024, Nat.cast_pow, Int.toNat_eq_max, max_comm, show ((row.near : ℕ) : ℤ) = 122 from rfl]
  generalize |((((p i).val + 512) % 1024 : ℕ) : ℤ) - 512| = t
  rw [show 122 - 512 + t = t - 390 by ring]
theorem head_least {α : Type} {l : List α} {le : α → α → Bool} (tr : ∀ a b c, le a b → le b c → le a c) (tot : ∀ a b, le a b || le b a)
    (d : α) {x : α} (hx : x ∈ l) {j : ℕ} (hj : j = 0) : le ((l.mergeSort le).getD j d) x := by
  subst hj
  have s := List.pairwise_mergeSort tr tot l
  have m : x ∈ l.mergeSort le := List.mem_mergeSort.2 hx
  generalize l.mergeSort le = L at s m
  cases L with
  | nil => cases m
  | cons a L =>
    rcases List.mem_cons.1 m with rfl | m
    · simpa using tot x x
    · exact List.rel_of_pairwise_cons s m
theorem sorted_head_le {m : ℕ} (f : Fin m → ℤ) (d n : Fin m) {j : ℕ} (hj : j = 0) :
    f (((List.finRange m).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD j d) ≤ f n := by
  have := head_least (l := List.finRange m) (le := fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k')
    (fun a b c => by simp only [decide_eq_true_eq]; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) d
    (List.mem_finRange n) hj
  simp only [decide_eq_true_eq] at this
  omega
theorem least_le (r : Row) (A : Mat) (wt : Digits) (n : Fin 8192) : score r (moved A wt (least r A wt 0)) ≤ score r (moved A wt n) := by
  unfold least
  exact sorted_head_le (fun k => score r (moved A wt k)) 0 n rfl
attribute [local irreducible] least

theorem pairs_count {ι : Type} [Fintype ι] [LinearOrder ι] (B M : ι → Prop) (sub : ∀ n, B n → M n) {m : ι} (hm : M m) :
    ∑ n, ind (B n) ≤ ind (B m) + ∑ n, ∑ n' with n' < n, ind (M n ∧ M n') := by
  have ne : (univ.filter M).Nonempty := ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩⟩
  obtain ⟨u, hu, low⟩ := exists_min_image _ id ne
  have hu := (mem_filter.1 hu).2
  have pair : ∑ n ∈ univ.erase u, ind (M n) ≤ ∑ n, ∑ n' with n' < n, ind (M n ∧ M n') := by
    refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset (erase_subset ..))
    by_cases h : M n
    · have lt : u < n := lt_of_le_of_ne (low n (mem_filter.2 ⟨mem_univ _, h⟩)) (ne_of_mem_erase hn).symm
      exact le_trans (ind_mono fun _ => ⟨h, hu⟩) (single_le_sum (f := fun n' => ind (M n ∧ M n')) (fun _ _ => zero_le)
        (mem_filter.2 ⟨mem_univ _, lt⟩))
    · rw [ind_neg h]; exact zero_le
  have swap : ∑ n ∈ univ.erase m, ind (M n) = ∑ n ∈ univ.erase u, ind (M n) := by
    have a := add_sum_erase univ (fun n => ind (M n)) (mem_univ m)
    have b := add_sum_erase univ (fun n => ind (M n)) (mem_univ u)
    rw [ind_pos hm] at a; rw [ind_pos hu] at b
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (a.trans b.symm)
  rw [← add_sum_erase univ (fun n => ind (B n)) (mem_univ m)]
  exact add_le_add le_rfl ((sum_le_sum fun n _ => ind_mono (sub n)).trans (swap.trans_le pair))

theorem offset_small (n : Fin 8192) : ∃ o : Vec 5 ℤ, offset n = modq o ∧ ∀ p, |o p| ≤ 1 := by
  refine ⟨fun p => let mono (e : ℕ) : ℤ := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
    if p.divNat = 0 then mono (n % 512) else if p.divNat = 1 then mono (n / 512) else 0, funext fun p => ?_, fun p => ?_⟩
  · simp only [offset, modq]; split_ifs <;> simp
  · dsimp only; split_ifs <;> simp
theorem size_le {m : ℕ} {v : Fin m → ℤ} {b : ℕ} (h : ∀ i, |v i| ≤ b) : size v ≤ b :=
  Finset.sup_le fun i _ => by have := h i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem gap_eq (A : Mat) (k : Pair) (c) (z : Pair) : gap A k c (nonceOf k c z).2 = modq (z.2 - tilt A k c) := by
  rw [gap, nonceOf, tilt, sub_add_cancel, modq_sub, modq_scale]
theorem good_of (rho A k c) (κ : Reals) (z : Pair) (long : ¬ Long z) (wide : ¬ Wide (tilt A k c) z)
    {n} (hn : least row A (digitsOf A (nonceOf k c z)) 0 = n)
    (few : #{i | Crosses (places A k c z n i) (lean A k c κ n i) (z.2 i - κ.2 i)} ≤ 55) : Good rho A k c z := by
  subst hn
  unfold Good
  intro y p
  refine ⟨?_, ?_, le_trans (card_le_card fun i hi => ?_) few⟩
  · obtain ⟨o, eo, ho⟩ := offset_small p.k
    have e : (signatureOf rho A k y p).z = modq (z.1 + o) := by
      show modq z.1 - scale c (modq k.1) + offset p.k + scale c (modq k.1) = _
      rw [eo, modq_add]; abel
    rw [e]
    refine lt_of_le_of_lt ((size_centred_modq _).trans (size_le (b := 524091) fun j => ?_)) (by norm_num)
    have a := not_le.1 (not_exists.1 long j)
    have b := ho j
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by omega)
  · show size (centred (gap A k c (nonceOf k c z).2)) ≤ _
    rw [gap_eq]
    refine (size_centred_modq _).trans (size_le fun i => ?_)
    have a := not_le.1 (not_exists.1 wide i)
    rw [Pi.sub_apply]; omega
  · refine mem_filter.2 ⟨mem_univ _, by_contra fun h => ?_⟩
    have set : useHint false (recomputed ⟨rho, A, high (image A k)⟩ p.c (y.1 + offset p.k + scale p.c (modq k.1)) i) ≠
        bucket (moved A (digitsOf A y) p.k) i := by
      simpa only [mem_filter, mem_univ, true_and, signatureOf, assemble, decide_eq_true_eq] using hi
    refine set ?_
    have e := recomputed_eq rho A k y p
    have g : gap A k p.c y.2 = modq (z.2 - tilt A k c) := gap_eq A k c z
    rw [e, g]
    exact no_hint (A.app y.1 + y.2) (rot (p.k.val : ZMod 512) (column A 0)) (rot (p.k.val / 512 : ℕ) (column A 1)) i (z.2 i - tilt A k c i)
      (by simp only [lean, slips]; push_cast; ring) h
theorem counting : Counting := ⟨slip_le, fun rho A k c κ z s₀ B sub => by
  intro r
  by_cases some : ∃ n, B (r n)
  swap
  · rw [sum_eq_zero fun n _ => ind_neg (not_exists.1 some n)]; exact zero_le
  obtain ⟨n, hn⟩ := some
  have least' (n) : total (r (least row A (digitsOf A (nonceOf k c z)) 0)) ≤ total (r n) := by
    have := least_le row A (digitsOf A (nonceOf k c z)) n
    rw [score_eq, score_eq] at this
    exact_mod_cast this
  generalize hm : least row A (digitsOf A (nonceOf k c z)) 0 = m at least'
  refine (pairs_count (fun n => B (r n)) (fun n => total (r n) ≤ s₀) (fun n => sub _) ((least' n).trans (sub _ hn))).trans ?_
  rw [add_right_comm]
  refine add_le_add ?_ le_rfl
  by_cases b : B (r m)
  swap
  · rw [ind_neg b]; exact zero_le
  by_cases far : Long z ∨ Wide (tilt A k c) z
  · exact le_add_left (le_trans (ind_mono fun _ => ⟨b, far⟩)
      (single_le_sum (f := fun n => ind (B (r n) ∧ (Long z ∨ Wide (tilt A k c) z))) (fun _ _ => zero_le) (mem_univ m)))
  refine le_add_right ?_
  by_cases many : 56 ≤ #{i | Crosses (r m i) (lean A k c κ m i) (z.2 i - κ.2 i)}
  · exact le_add_left (le_trans (ind_mono fun _ => ⟨b, many⟩) (single_le_sum
      (f := fun n => ind (B (r n) ∧ 56 ≤ #{i | Crosses (r n i) (lean A k c κ n i) (z.2 i - κ.2 i)})) (fun _ _ => zero_le) (mem_univ m)))
  · exact le_add_right (ind_mono fun _ => good_of rho A k c κ z (not_or.1 far).1 (not_or.1 far).2 hm (Nat.le_of_lt_succ (not_le.1 many)))⟩
end MoulinMajority.Live.Hints
