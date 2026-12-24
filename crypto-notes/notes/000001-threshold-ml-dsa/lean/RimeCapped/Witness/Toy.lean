import RimeCapped.Witness.SmallParts
/-! # The toy is steady and short, and the small row has a path of zeros -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Real Common Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {m : ℕ}

/-! ## The books -/
theorem small_ledgered : (small m).Ledgered := by norm_num [Ledgered, small]
theorem small_holds {n : ℕ} (hn : n ≤ 4) : (Books.empty : Books (small m)).Holds n := by
  have hn : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  refine ⟨fun v => ?_, fun v => ?_⟩ <;>
  · refine (zero_add _).trans_le (mul_le_mul_of_nonneg_right ?_ (energy_nonneg v))
    norm_num [Books.empty, Books.reserve1, Books.reserve2, small]
    linarith
theorem toy_steady (m : ℕ) : Steady (toyDraws m) 2 where
  piece o ho := by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ⟨_, rfl, fun _ => trivial⟩
  draws := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl⟩
  tests := ⟨fun _ _ => rfl, fun _ o => ⟨trivial, peak_sample o⟩⟩
  room := ⟨small_ledgered (m := m), le_rfl, one_le_two, le_rfl, show 2 * 2 ≤ 1024 by norm_num, show 2 ≤ 1024 by norm_num,
    small_holds (m := m) le_rfl⟩

/-! ## The grid point below -/
theorem down_grid {d : ℕ} (a : Fq) : OnGrid d (a + down d a) := by
  have lt : a.val < 8380417 := a.val_lt
  have e : a + down d a = ((a.val + down d a : ℤ) : Fq) := by simp
  rw [e, onGrid_int, down]
  split_ifs with h
  · rw [h]; norm_num [q]
  · have h : a.val ≠ 8380416 := h
    have l := Nat.mod_le a.val d
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨?_, by omega⟩
    rw [← sub_eq_add_neg, ← Nat.cast_sub l, Int.natCast_dvd_natCast]
    exact Nat.dvd_sub_mod _
theorem down_mem {d : ℕ} (hd : 0 < d) (a : Fq) : -(d : ℤ) < down d a ∧ down d a ≤ 1 := by
  have := Nat.mod_lt a.val hd
  unfold down; split_ifs <;> omega
theorem whole_smul (s : Pair) : whole ((1024 : ℤ) • s) = s :=
  Prod.ext (funext fun i => Int.mul_ediv_cancel_left (s.1 i) (by norm_num)) (funext fun i => Int.mul_ediv_cancel_left (s.2 i) (by norm_num))
theorem toy_short (m : ℕ) : Short (toyDraws m) 4 255 16368 16368 0 where
  grids := ⟨show 32 * 4 ∣ 523776 by norm_num, by norm_num [q], show 2 * 2 * (16368 / (523776 / 32 / 4) + 1) < 64 by norm_num⟩
  piece x hx := by
    obtain ⟨s, hs, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rw [← Option.some.inj e, whole_smul]; exact Stock.key_short hs
  draws A v y hy := by
    have e1 : y.1 = fun i => ((v i).val : ℤ) := congrArg Prod.fst (Option.some.inj hy).symm
    have e2 (p) : y.2 p = down 16368 (A.app (modq y.1) p) := by
      rw [show modq y.1 = fun i => ((v i).val : Fq) from funext fun i => by simp [modq, e1]]
      rw [← Option.some.inj hy]
    have img (p) : image A y p = A.app (modq y.1) p + (y.2 p : Fq) := rfl
    refine ⟨size_le_iff.2 fun i => by have := (v i).2; rw [e1]; simp only [Int.natAbs_natCast]; omega,
      fun p => by rw [img, e2, show (toy m).dA = 16368 from small_dA (m := m)]; exact down_grid _, fun I _ r hr => ?_⟩
    have er (p) : r p = if p ∈ I.1 then down 4092 (A.app (modq y.1) p) - y.2 p else 0 := congrFun (Option.some.inj hr).symm p
    have b1 (p) := down_mem (d := 16368) (by norm_num) (A.app (modq y.1) p)
    have b2 (p) := down_mem (d := 4092) (by norm_num) (A.app (modq y.1) p)
    refine ⟨size_le_iff.2 fun p => ?_, size_le_iff.2 fun p => ?_, fun p => ?_⟩
    · have := b1 p; have := b2 p; rw [er, e2]; split_ifs <;> omega
    · have := b1 p; have := b2 p; rw [Pi.add_apply, er, e2]; split_ifs <;> omega
    · rw [er]
      split_ifs
      · rw [img, Int.cast_sub, add_assoc, add_sub_cancel, show (toy m).dB = 4092 from small_dB (m := m)]; exact down_grid _
      · rfl
  sizes := ⟨fun _ => size_le_iff.2 fun _ => le_rfl, show 0 + 2 * (255 + 49 * 4) < _ by norm_num,
    show 2 * (16368 + 49 * 4 + 3) + 200705 < _ by norm_num⟩

/-! ## Places -/
theorem card_row (r : Fin 6) (E : Fin 256 → Prop) [DecidablePred E] : #{p : Place | p.divNat = r ∧ E p.modNat} = #{k | E k} := by
  refine (card_bij (fun k _ => finProdFinEquiv (r, k)) (fun k hk => ?_) (fun k _ k' _ h => ?_) fun p hp => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, Negacyclic.divNat_pair .., (Negacyclic.modNat_pair r k).symm ▸ (mem_filter.1 hk).2⟩
  · exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
  · obtain ⟨rfl, h⟩ := (mem_filter.1 hp).2
    exact ⟨p.modNat, mem_filter.2 ⟨mem_univ _, h⟩, Negacyclic.pair_div_mod p⟩
theorem card_row_all (r : Fin 6) : #{p : Place | p.divNat = r} = 256 := by simpa using card_row r fun _ => True
theorem toy_places (A x keys e) : (places (ρ := toy 256) A x keys e).isSome := by
  unfold places
  refine Option.isSome_dite.2 ⟨(sum_eq_zero fun _ _ => rfl).le, fun r => ?_⟩
  refine Eq.trans (congrArg card (filter_congr_decidable .. |>.trans ?_)) (card_row_all r)
  refine congrArg₂ _ rfl (filter_true_of_mem fun p _ => ?_)
  refine lt_of_lt_of_eq (card_lt_card ⟨fun p' h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩, fun h => ?_⟩) (card_row_all p.divNat)
  exact lt_irrefl _ (mem_filter.1 (h (mem_filter.2 ⟨mem_univ p, rfl⟩))).2.2
/-- Keys that order each row of places by the number of the place. -/
def rowKeys (m : ℕ) : (small m).Keys := fun p => p.modNat
theorem small_places (hm : m ≤ 256) (A : Mat) (x : (small m).Low) (e) (b)
    (h : ∀ p, x p + ((moved A e p + (small m).dA / 2) / (small m).dA : ℕ) = b) : (places A x (rowKeys m) e).isSome := by
  unfold places
  simp only [h]
  refine Option.isSome_dite.2 ⟨(sum_eq_zero fun _ _ => rfl).le, fun r => ?_⟩
  have one (p : Place) : #{p' : Place | p'.divNat = p.divNat ∧
      ((small m).nK : ℤ) * (small m).gain b - (rowKeys m p).val < ((small m).nK : ℤ) * (small m).gain b - (rowKeys m p').val} = p.modNat := by
    refine Eq.trans (congrArg card (filter_congr fun p' _ => and_congr_right fun _ => ?_)) ((card_row p.divNat (· < p.modNat)).trans ?_)
    · rw [sub_lt_sub_iff_left, Nat.cast_lt]; rfl
    · rw [filter_gt_eq_Iio, Fin.card_Iio]
  simp only [one, filter_filter]
  refine Eq.trans (congrArg card (filter_congr fun p _ => and_comm)) ((card_row r fun k => k.val < m).trans ?_)
  rw [Fin.card_filter_val_lt]; exact min_eq_right hm
theorem small_places_zero (hm : m ≤ 256) (A : Mat) (e) : (places A 0 (rowKeys m) e).isSome := by
  refine small_places hm A 0 e 0 fun p => ?_
  have : moved (ρ := small m) A e p = 0 := by
    rw [moved, show (small m).offset e = 0 from rfl, modq_zero, app_zero]; exact ZMod.val_zero
  rw [this, small_dA]; simp

/-! ## A path of zeros -/
theorem mem_each {β : Type} {n : ℕ} {p : Fin n → PMF β} {v : Fin n → β} (h : ∀ i, v i ∈ (p i).support) : v ∈ (each n p).support := by
  rw [PMF.mem_support_iff, each_apply]; exact prod_ne_zero_iff.2 fun i _ => h i
theorem zero_roundTo {d : ℕ} {v N : ℝ} (hv : 0 < v) (h : ∀ a, normaliser d v a ≤ N) (u : ℝ) : some 0 ∈ (roundTo d v N 0 u).support := by
  rw [PMF.mem_support_iff, roundTo_some hv (h _), if_pos (by simp [OnGrid, q])]
  exact (ENNReal.ofReal_pos.2 (div_pos (dens_pos hv _) (pos_of_normaliser_le hv (h 0)))).ne'
theorem small_piece : 0 ∈ (small m).piece.support := by
  change 0 ∈ (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_each fun _ => Gauss.mem_support_gauss (by norm_num [small]) _ _, 0,
    mem_each fun _ => Gauss.mem_support_gauss (by norm_num [small]) _ _, rfl⟩
theorem small_check (s) : (small m).check 0 s := by
  change 0.105 * energy (real 0).1 + 0.9 * energy (real 0).2 ≤ (7000 : ℝ)
  simp [energy, real]
theorem small_coarse_zero (A : Mat) : some 0 ∈ ((small m).coarse 0 (small m).NA A 0 0).support := by
  change some 0 ∈ (PMF.bind _ fun z => PMF.bind _ fun x => PMF.pure ((every x).map (z, ·))).support
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨0, mem_each fun _ => Gauss.mem_support_gauss (by norm_num [small]) _ _, fun _ => some 0, mem_each fun p => ?_,
    by rw [every_some (fun _ => (0 : ℤ))]; rfl⟩
  rw [modq_zero, app_zero, sub_zero]
  exact zero_roundTo (by norm_num [small]) (small_coarse (by norm_num)) _
theorem small_nonce (A : Mat) : 0 ∈ (sure ((small m).coarse 0 (small m).NA A 0 0)).support :=
  (mem_sure fun z => small_coarse_zero A (le_zero_iff.1 (((ENNReal.le_tsum _).trans_eq (isSome_true _).symm).trans_eq z))).2 (small_coarse_zero A)
theorem small_finer (A : Mat) (I : Places m) : some 0 ∈ (Row.finer (ρ := small m) 0 A 0 0 0 I).support := by
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => some 0, mem_each fun p => ?_, every_some (fun _ => (0 : ℤ))⟩
  split_ifs
  · refine (PMF.mem_support_map_iff _ _ _).2 ⟨some 0, ?_, rfl⟩
    rw [Prod.fst_zero, modq_zero, app_zero, sub_zero]
    exact zero_roundTo (by norm_num [small, fineVar]) (fun a => (small_fine (.inl rfl) a).trans (by norm_num [small])) _
  · exact (PMF.mem_support_pure_iff _ _).2 rfl
/-- At the piece 0 and the nonce 0 the test has θ = -log 3, so it accepts with a chance above d₀. -/
theorem small_theta (I : Places m) (c : Challenge) : smallChoice.d0 ≤ min 1 (exp (theta (ρ := small m) I c (real 0) 0)) := by
  have z : (small m).shift c (real 0) = 0 := by
    have : real 0 = 0 := Prod.ext (funext fun _ => by simp [real]) (funext fun _ => by simp [real])
    rw [this, shift, turn, Prod.fst_zero, Prod.snd_zero, scale_zero, scale_zero, smul_zero, smul_zero]; rfl
  have : theta (ρ := small m) I c (real 0) 0 = -log 3 := by
    simp only [theta, nu, z, Row.inner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, zero_div, sum_const_zero, add_zero, sqrt_zero]
    norm_num [small]
  rw [this, exp_neg, exp_log (by norm_num)]
  norm_num [smallChoice]
end RimeCapped.Wit
