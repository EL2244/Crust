import Graupel.Proof.CommitVia
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game)
open Common.Hop (Caller)
open scoped ENNReal
variable {S : Setup}

theorem card_dig : Fintype.card Dig = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel
theorem card_seed : Fintype.card Seed = 2 ^ 384 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel
def unused (f : Handle S → Stage S) : ℕ := ∑ h, if f h = .new then 1 else 0
theorem unused_update (f : Handle S → Stage S) (h : Handle S) {k : Stage S} (n : k ≠ .new) :
    unused (update f h k) + (if f h = .new then 1 else 0) = unused f := by
  rw [unused, unused, ← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← Finset.add_sum_erase _ _ (Finset.mem_univ h),
    update_self, if_neg n, zero_add, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun h' m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
abbrev State.fresh (s : State S) : ℕ := unused s.stage
theorem clash_le (p : Prog (Call S) (Call.Reply S) Bool) : ∀ (s : Late S) T k, Law.Calls Call.tests p k →
    s.1.drawn.length + s.1.fresh ≤ Fintype.card (Handle S) →
    wins (Mid.dist S) (midHost S (fun _ => unif Dig) false) (fun _ s => s.1.clash) p s T ≤ indB s.1.clash +
      s.1.fresh * ((s.1.named.length + k + Fintype.card (Handle S) : ℕ) / Fintype.card Dig : ℝ≥0∞) := by
  induction p with
  | ret a => exact fun s T k _ _ => (wins_ret ..).trans_le le_self_add
  | draw q f ih => exact fun s T k u i => (wins_draw ..).trans_le ((avg_le_avg fun b m => ih b s T k (u b m) i).trans (avg_const ..).le)
  | ask x f ih =>
    rintro ⟨s, g⟩ T k u (i : s.drawn.length + s.fresh ≤ _)
    rw [wins_ask]
    rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩ <;> simp only [midHost, lateHost, after_map, after_bind]
    · exact after_le _ _ fun _ T => ih _ _ T k (u.2 _) i
    · exact after_le _ _ fun _ T => ih _ _ T k (u.2 _) i
    · by_cases ok : s.stage h = .new ∧ S.kind st = h.1
      · have e (c : Dig) : (s.sealAt h st c).fresh + 1 = s.fresh := by
          have := unused_update s.stage h (k := .sealed st c) nofun
          rwa [if_pos ok.1] at this
        simp only [lot_new ok.1 ok.2, after_bind, after_sample, after_pure]
        refine (avg_mono _ (F' := fun c => indB s.clash +
          (s.fresh - 1 : ℕ) * ((s.named.length + k + Fintype.card (Handle S) : ℕ) / Fintype.card Dig : ℝ≥0∞) +
            ind (c ∈ {c | c ∈ (s.named.map Prod.snd ++ s.drawn).toFinset})) fun c => (avg_mono _ fun b =>
          (ih _ (s.sealAt h st c, _) T k (u.2 _) (by
            have := e c; show s.drawn.length + 1 + (s.sealAt h st c).fresh ≤ _; omega)).trans ?_).trans (avg_const ..).le).trans ?_
        · rw [add_right_comm (indB s.clash), ← e c, Nat.add_sub_cancel]
          refine add_le_add ?_ le_rfl
          by_cases m : (st, c) ∈ s.named ∨ c ∈ s.drawn
          · rw [ind, if_pos (by rcases m with m | m <;> simp [m]; exact .inl ⟨st, m⟩)]
            exact le_add_left (by cases (s.sealAt h st c).clash <;> simp [indB])
          · simp [State.sealAt, m]
        · refine (mean_add ..).trans_le ?_
          rw [mean_const, ← e 0, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul, add_assoc]
          refine add_le_add le_rfl (add_le_add le_rfl (mean_unif_set _ _ ?_))
          rw [Finset.setOfPred_mem, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_append, List.length_map]; omega
      · rw [lot_no ok, after_pure]; exact ih _ _ T k (u.2 _) i
    · refine after_le _ _ fun x T => ?_
      by_cases e : ∃ st c, s.stage h = .sealed st c
      · obtain ⟨st, c, e⟩ := e
        have a (n) : (s.openAt h st (c, x) n).fresh = s.fresh := by
          have := unused_update s.stage h (k := .opened st (c, x)) nofun
          rwa [if_neg (by simp [e])] at this
        rw [opens_sealed e, after_map]
        exact after_le _ _ fun n T => a n ▸ ih _ (s.openAt h st (c, x) n, g) T k (u.2 _) (by rw [a n]; exact i)
      · rw [opens_no fun st c u => e ⟨st, c, u⟩, after_pure]; exact ih _ _ T k (u.2 _) i
    · simp only [State.test, Bool.false_eq_true, false_and, if_false, after_map]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k from u.1)
      refine after_le _ _ fun y T => (ih _ (⟨s.stage, s.shown, (st, c) :: s.named, s.drawn, _, s.clash⟩, g) T k (u.2 _) i).trans
        (le_of_eq ?_)
      simp only [List.length_cons, add_assoc, add_comm 1 k]
theorem clashed_le (B : Caller (Call.Reply S)) {n : ℕ} (u : Law.Calls Call.tests (B ()) n) : (clashed S).chance B ≤ twoSeals S n := by
  have := clash_le (B ()) (.start S, fun _ => none) (fun _ => none) n u (by simp [State.start, unused])
  rw [clashed, boxed, chance_wins]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold twoSeals; positivity) (this.trans (le_of_eq ?_))
  rw [twoSeals, mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity), card_dig,
    ← Nat.cast_add, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 : ℝ≥0∞) ^ 512 = M
  simp [State.start, unused, indB, -Fintype.card_prod]
end Graupel.Proof.Commit
