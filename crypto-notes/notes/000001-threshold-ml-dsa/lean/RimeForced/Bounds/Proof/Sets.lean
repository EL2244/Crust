import RimeForced.Bounds.Statement.Sets
/-! # One signer set for each cheater: the proofs -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset

variable {N : ℕ}

theorem Fails.mono {rule : List (Fin N) → Finset (Fin N)} {C C' : Finset (Fin N)} (h : C ⊆ C') :
    ∀ {l}, Fails rule C l → Fails rule C' l
  | [], _ => trivial
  | _ :: _, ⟨a, b, c⟩ => ⟨h a, b, c.mono h⟩

theorem exists_fails (rule : List (Fin N) → Finset (Fin N)) (hr : ∀ l, (rule l).Nonempty) :
    ∀ k, ∃ l : List (Fin N), l.length = k ∧ Fails rule l.toFinset l
  | 0 => ⟨[], rfl, trivial⟩
  | k + 1 => by
    obtain ⟨l, hl, h⟩ := exists_fails rule hr k
    obtain ⟨x, hx⟩ := hr l
    exact ⟨x :: l, by simp [hl], by simp, hx, h.mono (by simp)⟩

theorem oneSetEach : OneSetEach := by
  intro N T f h1 hT rule hr
  obtain ⟨l, hl, h⟩ := exists_fails rule (fun l => card_pos.1 (by rw [hr]; omega)) f
  obtain ⟨C, hC, -, hc⟩ := exists_subsuperset_card_eq (subset_univ l.toFinset) (n := f)
    ((List.toFinset_card_le l).trans hl.le) (by simp; omega)
  exact ⟨C, hc, l, hl, h.mono hC⟩

/-- The mean loss among `n` parties with no event, `j` of them cheaters. -/
def loss (T : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | n, j + 1 => (1 - ((n - (j + 1)).choose T : ℝ) / n.choose T) * (1 + loss T (n - 1) j)

theorem lost_eq (T : ℕ) (C : Finset (Fin N)) (hC : T + #C ≤ N) (shows : List (Fin N) → Finset (Fin N) → Fin N)
    (hs : ∀ l S, ¬ Disjoint S C → shows l S ∈ S ∩ C) :
    ∀ (k : ℕ) (l : List (Fin N)), l.toFinset ⊆ C → #(C \ l.toFinset) ≤ k →
      lost T C shows k l = loss T (N - #l.toFinset) #(C \ l.toFinset)
  | 0, l, _, hk => by rw [Nat.le_zero.1 hk]; simp [lost, loss]
  | k + 1, l, hl, hk => by
    have cu : #(univ \ l.toFinset) = N - #l.toFinset := by simp [card_sdiff]
    have cl : #(C \ l.toFinset) + #l.toFinset = #C := card_sdiff_add_card_eq_card hl
    have clean : ((univ \ l.toFinset).powersetCard T).filter (Disjoint · C) = (univ \ C).powersetCard T := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.mono_right hl, h.2⟩, h.1⟩⟩
    have cc : #(((univ \ l.toFinset).powersetCard T).filter (Disjoint · C)) = (N - #C).choose T := by
      rw [clean, card_powersetCard]; simp [card_sdiff]
    have pos : (0 : ℝ) < (N - #l.toFinset).choose T := by exact_mod_cast Nat.choose_pos (by omega)
    have step : ∀ S ∈ (univ \ l.toFinset).powersetCard T, (if Disjoint S C then 0 else 1 + lost T C shows k (shows l S :: l)) =
        (1 - if Disjoint S C then 1 else 0) * (1 + loss T (N - #l.toFinset - 1) (#(C \ l.toFinset) - 1)) := by
      intro S hS
      by_cases d : Disjoint S C
      · simp [d]
      have x := mem_inter.1 (hs l S d)
      have nx : shows l S ∉ l.toFinset := (mem_sdiff.1 ((mem_powersetCard.1 hS).1 x.1)).2
      have e : C \ (shows l S :: l).toFinset = (C \ l.toFinset).erase (shows l S) := by
        ext y; simp [and_left_comm]
      have m : shows l S ∈ C \ l.toFinset := mem_sdiff.2 ⟨x.2, nx⟩
      rw [if_neg d, if_neg d, sub_zero, one_mul, lost_eq T C hC shows hs k _ (by simp [insert_subset_iff, x.2, hl])
        (by rw [e, card_erase_of_mem m]; omega), e, card_erase_of_mem m, List.toFinset_cons, card_insert_of_notMem nx,
        Nat.sub_add_eq]
    rw [lost]
    rw [sum_congr rfl step, ← sum_mul, sum_sub_distrib, sum_boole, cc, card_powersetCard, cu, sum_const, card_powersetCard, cu,
      nsmul_eq_mul, mul_one]
    rcases h : #(C \ l.toFinset) with _ | j
    · rw [show #C = #l.toFinset by omega]; simp [loss]
    · rw [loss, show N - #l.toFinset - (j + 1) = N - #C by omega, Nat.add_sub_cancel]
      field_simp

theorem uniformDraws : UniformDraws := by
  intro C shows hs k hk
  have key (j : ℕ) (hj : #C = j) (h8 : j ≤ 8) : lost 17 C shows k [] = loss 17 25 j := by
    rw [lost_eq 17 C (by omega) shows hs k [] (by simp) (by simp; omega)]
    simp [hj]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [key _ h (by norm_num)] <;>
    simp only [loss, Nat.reduceAdd, Nat.reduceSub, Nat.choose_eq_factorial_div_factorial (by norm_num : 17 ≤ 25),
      Set.mem_Icc] <;> norm_num [Nat.choose]

end RimeForced.Bounds
