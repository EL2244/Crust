import RobustTables.Proof.Luck.LaneStep
import RobustTables.Proof.Luck.RarePlan

/-! # (Z1): false points of a cheater seldom pass -/
noncomputable section
namespace RobustTables.Luck.Lane
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
open MoulinCores (bits)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {ε : ℝ} {H : Bytes → Out} {ν : Shares → PMF Pair}

/-- If the test holds, the table shows a hit. -/
theorem hit_of_luck {L : X.Log} {s : X.State} {T : Tabs X} (rd : Read C (fun z => ¬ LaneCell z) L T) :
    ∀ r ∈ (lawWith (lanes g H ν) (laneLuck C C' key L s) T).support, r.1 → Hit C C' key L s T := by
  intro r hr h
  obtain ⟨l, hl, e⟩ := mem_fixed_map.1 (mem_fixed_laid hr (Grown.refl _))
  rw [e] at h
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have f := mem_fixed_mapM.1 hl
  have hi' : i < L.length := f.length_eq ▸ hi
  have m := List.getElem_mem hi'
  have k := List.forall₂_iff_get.1 f |>.2 i hi' hi
  simp only [List.get_eq_getElem] at k
  generalize L[i] = x at m k
  generalize l[i] = b at h k
  rcases x with x | ⟨x, t, M⟩
  · exact absurd h (by rw [mem_fixed_pure.1 k]; exact id)
  · have cell : LaneCell (aft (.lanes x.v x.i t) : Cell X) := ⟨_, _, _, rfl⟩
    obtain ⟨χ, eχ⟩ := Option.ne_none_iff_exists'.1 ((rd.check x t M m).resolve_left (not_not.2 cell))
    simp only [fixed_lift, mem_fixed_bind, mem_fixed_pure, asked, mem_fixed_own] at k
    obtain ⟨χ', e', rfl⟩ := k
    have : χ' = χ := by rw [e', laid, if_neg (not_not.2 cell), grown_mixed hr _ _ eχ]; rfl
    exact ⟨x, t, M, χ, m, eχ, this ▸ h⟩
/-- Double counting: each cell lies in the spots of at most two entries. -/
theorem spent_le {L : X.Log} {T : Tabs X} {n : ℕ} (hn : filled LaneCell T ≤ n)
    (two : ∀ c : Name, (L.countP fun | .inr y => decide (y.1.v.list.coin = c) | _ => false) ≤ 2) : spent L T ≤ (2 * n : ℕ) := by
  have fin : {z | LaneCell z ∧ T z ≠ none}.Finite := Set.finite_of_encard_le_coe hn
  let In (z : Cell X) : Entry X → Bool := fun | .inr y => decide (Spot y.1.v y.1.i z) | _ => false
  have e (L : X.Log) : spent L T = (∑ z ∈ fin.toFinset, L.countP (In z) : ℕ) := by
    induction L with
    | nil => simp [spent]
    | cons y L ih =>
      have : share T y = (∑ z ∈ fin.toFinset, if In z y then 1 else 0 : ℕ) := by
        cases y with
        | inl y => simp [share, In]
        | inr y =>
          rw [← card_filter, ← Set.encard_coe_eq_coe_finsetCard]
          refine congrArg Set.encard (Set.ext fun z => ?_)
          simp only [In, decide_eq_true_eq, coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
          exact ⟨fun ⟨⟨s, e⟩, h⟩ => ⟨⟨⟨_, _, s, e⟩, h⟩, s, e⟩, fun h => ⟨h.2, h.1.2⟩⟩
      simp only [List.countP_cons, sum_add_distrib, Nat.cast_add]
      rw [← ih, ← this, add_comm]; rfl
  rw [e, Nat.cast_le]
  refine (sum_le_card_nsmul _ _ 2 fun z hz => ?_).trans ?_
  · obtain ⟨⟨v, i, s, rfl⟩, -⟩ := fin.mem_toFinset.1 hz
    refine (List.countP_mono_left fun y _ h => ?_).trans (two v.list.coin)
    cases y with
    | inl y => exact h
    | inr y =>
      obtain ⟨s', e⟩ : Spot y.1.v y.1.i _ := of_decide_eq_true h
      have : v = y.1.v := by simp only [aft, Sum.inl.injEq, Sum.inr.injEq, Late.lanes.injEq] at e; exact e.1
      simp [this]
  · have : #fin.toFinset ≤ n := by rw [filled, fin.encard_eq_coe_toFinset_card] at hn; exact_mod_cast hn
    rw [smul_eq_mul, mul_comm]; omega
theorem checks_le (L : X.Log) : checks L ≤ L.countP Counted := List.countP_mono_left fun y _ h => by
  cases y with
  | inl y => exact absurd h (by simp)
  | inr y => rfl
theorem cost_le (n h' : ℕ) (N : X.Net Z.σ) (z s T) :
    cost C C' key n h' ((N, [.inl z]), s, T) ≤ n / 2 ^ 256 + p.f / Fintype.card X.F * h' := by
  by_cases a : Above n h' [.inl z] T
  · rw [cost_above a]; exact zero_le
  · rw [cost_below a, ind_neg (by simp [Hit]), zero_add]
    gcongr
    exacts [tsub_le_self, Nat.sub_le _ _]
/-- The mean of the potential at the end. -/
theorem run_le (hk : Sound.Keeps) (hn : Sound.KeepsNet) (fine : X.Fine C C' ε) (n h' : ℕ) (next : Books p → Turn p) (steps : ℕ) :
    mean (lawWith (onDeed C C' Q key g Z H ν) (coordinator' X Q next steps) (({ own := Z.start }, []), ({}, {}, {}), fun _ => none))
      (fun r => cost C C' key n h' r.2) ≤ n / 2 ^ 256 + p.f / Fintype.card X.F * h' := by
  show mean ((onDeed C C' Q key g Z H ν (.inl (.inr .key)) _).bind _) _ ≤ _
  rw [mean_bind]
  refine mean_le _ fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨⟨⟨a, N⟩, t, T⟩, hw, rfl⟩ := mem_lawWith_map.1 hy
  cases a with
  | none => exact (mean_lawWith_pure _ _ _ _).le.trans (cost_le n h' N _ t T)
  | some k =>
    obtain ⟨s, k₁, k₂, k₃⟩ := after_key hk fine (plays_of_mem hw).1 (some_ne rfl)
    refine (mean_le_inv (Inv := Inv C key g) (fun x σ i => ?_) (fun x σ i => ?_) _ ⟨s, k₁, k₂, netted_laid.1 k₃, by simp⟩).trans (cost_le n h' N _ t T)
    · cases x with
      | inl z => exact fun r hr => (order_step hk hn fine n h' z i r hr).1
      | inr x => exact check_keeps x i
    · cases x with
      | inl z => exact mean_le _ fun r hr => (order_step hk hn fine n h' z i r hr).2
      | inr x => exact check_step fine n h' x i
theorem figures (fine : X.Fine C C' ε) (h' m : ℕ) : ((2 * (h' + m) : ℕ) : ℝ≥0∞) / 2 ^ 256 + p.f / Fintype.card X.F * h' ≤
    .ofReal (2 * (h' + m) * ε + p.f * h' / Fintype.card X.F) := by
  have b : (1 : ℝ) / 2 ^ 256 ≤ ε := le_of_eq_of_le (by rw [bits, Real.rpow_neg (by norm_num), one_div]; norm_num) fine.ok.salts
  have b0 : 0 ≤ ε := le_trans (by positivity) b
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b (by positivity)))
    rw [mul_one_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast]; simp
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]; ring

/-- The bound on the fourth test. -/
theorem _root_.RobustTables.Luck.rareLane_of (hk : Sound.Keeps) (hn : Sound.KeepsNet) (ht : Sound.Twice) (hl : Logged) : Sound.RareLane := by
  intro p X C C' Z Q ε H ν key next n h h' m fine c
  refine le_trans ?_ (figures fine h' m)
  rw [chance, flat, ← mean_ind_true]
  refine lazy_le_mixed _ (fun z => ¬ LaneCell z) _ _ fun g => ?_
  refine le_trans ?_ (run_le (Q := Q) (key := key) (g := g) (Z := Z) (H := H) (ν := ν) hk hn fine (2 * (h' + m)) h' next n)
  have e := mean_lawWith_serve (onMove C C' Q key (lanes g H ν)) (noting C Z) (coordinator' X Q next n) ({ own := Z.start }, [])
    (({}, {}, {}), fun _ => none) fun r => cost C C' key (2 * (h' + m)) h' (r.1.2, r.2)
  refine le_trans ?_ e.le
  rw [mean_onMove, mean_lawWith_seq, played_eq]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨rd, ct, -⟩ := hl p X C C' Z Q key next n h h' m _ _ g c r (by rwa [played_eq])
  have hm : (r.1.1, r.1.2, r.2) ∈ _ := (mem_onMove C C' Q key (lanes g H ν)).2 hr
  have two := lawWith_leaves (ht p X C Z Q ε next n fine.ok) _ _ hm
  have a : ¬ Above (2 * (h' + m)) h' r.1.1.2.2 r.2 :=
    not_or.2 ⟨not_lt.2 (spent_le (filled_le C C' Q key c _ _ hm) two), not_lt.2 ((checks_le _).trans ct)⟩
  refine (mean_le _ fun y hy => ind_mono (hit_of_luck rd y hy)).trans ?_
  exact (le_self_add.trans le_self_add).trans (cost_below (N := r.1.1.2.1) a).ge

end RobustTables.Luck.Lane
