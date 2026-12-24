import MoulinMajority.Proof.KemMatch
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {n : ℕ} {h : Party G}

theorem law_len {table : Bool} {own : ℕ → Bool} {x : KemCall G} {s : KemState G} {r : x.Reply × KemState G}
    (hr : r ∈ (law k table own x s).support) : r.2.2.length ≤ s.2.length + 1 := by
  rcases x with i | ⟨i, ct⟩ <;> simp only [law] at hr
  · split_ifs at hr
    all_goals first
      | (obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp)
      | (rw [PMF.mem_support_pure_iff] at hr; subst hr; simp)
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

theorem law_enc_at {table : Bool} {own : ℕ → Bool} {i : Party G} {s : KemState G} (c : s.2.length < k.m ∧ k.host i = i)
    {r : (KemCall.enc i).Reply × KemState G} (hr : r ∈ (law k table own (.enc i) s).support) : ∃ x, r.2.2 = s.2 ++ [(i, x)] := by
  simp only [law, if_pos c] at hr
  obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨_, rfl⟩

@[simp] theorem start_asked (K : Kem) (own : Bool) (x : Dig × Coins × Coins) : (start K own x).2.2.2 = false := rfl
@[simp] theorem start_secret (K : Kem) (own : Bool) (x : Dig × Coins × Coins) : (start K own x).2.1 = (K.gen x.1).2 := rfl

variable (p : Prog (KemCall G) KemCall.Reply Bool)
theorem before (β : Bool) (d : Dig) {s : KemState G} (hlen : s.2.length ≤ n) :
    avg (unif (Coins × Coins)) (fun c => Hop.val (solving k n h) (flagged n h) p ((s, (k.K.gen d).1), (start k.K β (d, c)).2)) =
      Hop.val (law k true (ownAt n β)) (notedAs n (some h)) p (update s.1 h d, s.2) := by
  induction p generalizing s with
  | ret a => simp [flagged, notedAs, List.getElem?_eq_none hlen, indB, Shared.Gauss.Tool.Hyb.avg_const]
  | draw r f ih => simp only [Shared.Gauss.Tool.Hyb.val_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b hlen)
  | ask z f ih =>
    rcases z with i | ⟨i, ct⟩ <;> simp only [Shared.Gauss.Tool.Hyb.val_ask, solving]
    · by_cases hi : i = h
      · subst hi
        by_cases cap : s.2.length < k.m ∧ k.host i = i
        · simp only [true_and, if_pos cap]
          by_cases e : s.2.length = n
          · simp only [if_pos e, avg_pure, law, if_pos cap, Shared.Gauss.Tool.Hyb.avg_map, update_self]
            refine congrArg _ (funext fun c => ?_)
            refine (after _ β (d := d) (y := (k.K.gen d).1) rfl
              (q := ((start k.K β (d, c)).2.1, (start k.K β (d, c)).2.2.1, true)) rfl
              (s := (s.1, s.2 ++ [(i, ((start k.K β (d, c)).2.2.1.1, List.ofFn (start k.K β (d, c)).2.2.1.2))]))
              (by simp; omega) ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩).trans ?_
            simp only [start, ownAt, e, lt_irrefl, decide_false, decide_true, Bool.false_or, Bool.true_and]
          · have nl : ¬ n < s.2.length := by omega
            have o : ownAt n β s.2.length = false := by simp [ownAt]; omega
            simp only [if_neg e, Shared.Gauss.Tool.Hyb.avg_map, law, if_pos cap, update_self, nl, o, if_false, Bool.false_eq_true]
            rw [avg_comm]
            exact congrArg _ (funext fun m => ih _ (by simp; omega))
        · simp only [true_and, if_neg cap, law, PMF.pure_map, avg_pure]
          exact ih _ hlen
      · have g : ¬ (i = h ∧ s.2.length < k.m ∧ k.host i = i) := fun g => hi g.1
        simp only [if_neg g]
        rw [law_enc_seed d hi]
        by_cases cap : s.2.length < k.m ∧ k.host i = i
        · by_cases ln : s.2.length = n
          · have at_n : ∀ {own : ℕ → Bool} {r}, r ∈ (law k true own (.enc i) s).support → ∃ x, r.2.2[n]? = some (i, x) := by
              intro own r hr
              obtain ⟨x, hx⟩ := law_enc_at cap hr
              exact ⟨x, by rw [hx, ← ln]; simp⟩
            refine (show _ = (0 : ℝ≥0∞) from ?_).trans (show (0 : ℝ≥0∞) = _ from ?_)
            · refine (congrArg _ (funext fun c => ?_)).trans (Shared.Gauss.Tool.Hyb.avg_const _ 0)
              rw [Shared.Gauss.Tool.Hyb.avg_map]
              exact avg_zero fun r hr => let ⟨x, hx⟩ := at_n hr; solving_other _ hx hi
            · rw [Shared.Gauss.Tool.Hyb.avg_map]
              symm
              exact avg_zero fun r hr => let ⟨x, hx⟩ := at_n hr; noted_other _ hx hi
          · have o : ownAt n β s.2.length = decide (n < s.2.length) := by simp [ownAt]; omega
            rw [law_enc_own (own := ownAt n β) (own' := fun l => decide (n < l)) o]
            simp only [Shared.Gauss.Tool.Hyb.avg_map]
            rw [avg_comm]
            exact avg_congr fun r hr => ih r.1 (by have := law_len hr; omega)
        · simp only [law, if_neg cap, PMF.pure_map, avg_pure]
          exact ih _ hlen
    · by_cases g : i = h ∧ ∀ x ∈ s.2, ¬ (x.1 = i ∧ x.2.1 = ct)
      · simp only [if_pos g, avg_pure]
        obtain ⟨hi, g2⟩ := g
        subst hi
        have hf : s.2.find? (fun y => decide (y.1 = i ∧ y.2.1 = ct)) = none :=
          List.find?_eq_none.2 fun x hx => by simpa using g2 x hx
        simp only [law, hf, avg_pure, update_self, start_asked, start_secret, Bool.false_eq_true, false_and, if_false,
          Option.getD_some, Option.filter_none, Option.map_none, Option.getD_none, Option.isSome_none]
        exact ih _ hlen
      · have hl : i ≠ h ∨ ∃ e ∈ s.2, e.1 = i ∧ e.2.1 = ct := by
          by_cases hi : i = h
          · refine .inr ?_
            by_contra hn
            exact g ⟨hi, fun x hx e => hn ⟨x, hx, e⟩⟩
          · exact .inl hi
        simp only [if_neg g]
        rw [law_dec_seed (n := n) d hl]
        simp only [law, PMF.pure_map, avg_pure]
        exact ih _ hlen
end MoulinMajority.KemHyb
