import MoulinMajority.Proof.KemHyb
import MoulinMajority.Proof.KemRun
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {n : ℕ} {h : Party G}

theorem solving_grows {x : KemCall G} {z : Solving G} {r : x.Reply × Solving G} (hr : r ∈ (solving k n h x z).support) :
    ∃ t, r.2.1.1.2 = z.1.1.2 ++ t := by
  obtain ⟨⟨s, y⟩, q⟩ := z
  rcases x with i | ⟨i, ct⟩ <;> simp only [solving] at hr
  · split_ifs at hr
    all_goals first
      | (rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨_, rfl⟩)
      | (obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨_, rfl⟩)
      | (obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (law_grows hr').2)
  · split_ifs at hr
    all_goals first
      | (rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨[], by simp⟩)
      | (obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (law_grows hr').2)

variable (p : Prog (KemCall G) KemCall.Reply Bool)
theorem solving_other {z : Solving G} {e : Party G × Bytes × Bytes} (hz : z.1.1.2[n]? = some e) (he : e.1 ≠ h) :
    Hop.val (solving k n h) (flagged n h) p z = 0 := by
  refine val_zero (fun z : Solving G => ∃ e, z.1.1.2[n]? = some e ∧ e.1 ≠ h) (fun a z ⟨e, hz, he⟩ => ?_)
    (fun y z F ⟨e, hz, he⟩ hF => ?_) p ⟨e, hz, he⟩
  · simp [flagged, hz, he, indB]
  · refine avg_zero fun r hr => hF r ⟨e, ?_, he⟩
    obtain ⟨t, et⟩ := solving_grows hr
    rw [et, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1, hz]

theorem law_dec_seed {own : ℕ → Bool} {i : Party G} {ct : Bytes} {s : KemState G} (d : Dig)
    (hi : i ≠ h ∨ ∃ e ∈ s.2, e.1 = i ∧ e.2.1 = ct) :
    law k true own (.dec i ct) (update s.1 h d, s.2) =
      (law k true (n < ·) (.dec i ct) s).map fun r => (r.1, update r.2.1 h d, r.2.2) := by
  rcases hi with hi | ⟨e, he, h1, h2⟩
  · simp only [law, update_of_ne hi, PMF.pure_map]
  · obtain ⟨v, hv⟩ : ∃ v, s.2.find? (fun y => decide (y.1 = i ∧ y.2.1 = ct)) = some v :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨e, he, by simp [h1, h2]⟩)
    simp only [law, hv, PMF.pure_map, Option.filter_some, if_true, Option.map_some, Option.getD_some, Option.isSome_some]

theorem law_enc_seed {own : ℕ → Bool} {i : Party G} {s : KemState G} (d : Dig) (hi : i ≠ h) :
    law k true own (.enc i) (update s.1 h d, s.2) =
      (law k true own (.enc i) s).map fun r => (r.1, update r.2.1 h d, r.2.2) := by
  simp only [law, update_of_ne hi]
  split_ifs <;> simp [PMF.map_comp, Function.comp_def, PMF.pure_map]
theorem law_enc_own {own own' : ℕ → Bool} {i : Party G} {s : KemState G} (ho : own s.2.length = own' s.2.length) :
    law k true own (.enc i) s = law k true own' (.enc i) s := by
  simp only [law, ho]
theorem avg_congr {β : Type} {q : PMF β} {F F' : β → ℝ≥0∞} (e : ∀ a ∈ q.support, F a = F' a) : avg q F = avg q F' := by
  unfold avg
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ q.support
  · rw [e a ha]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

theorem after (β : Bool) {d : Dig} {y : Bytes} (hy : y = (k.K.gen d).1) {q : Held} (hsk : q.1 = (k.K.gen d).2)
    {s : KemState G} (hlen : n < s.2.length) (hm : ∃ e ∈ s.2, e.1 = h ∧ e.2.1 = q.2.1.1) :
    Hop.val (solving k n h) (flagged n h) p ((s, y), q) =
      Hop.val (law k true (ownAt n β)) (notedAs n (some h)) p (update s.1 h d, s.2) := by
  induction p generalizing s with
  | ret a => simp only [Shared.Gauss.Tool.Hyb.val_ret, flagged, notedAs]
  | draw r f ih => simp only [Shared.Gauss.Tool.Hyb.val_draw]; exact congrArg _ (funext fun b => ih b hlen hm)
  | ask z f ih =>
    have grow (t : List (Party G × Bytes × Bytes)) : n < (s.2 ++ t).length ∧ ∃ e ∈ s.2 ++ t, e.1 = h ∧ e.2.1 = q.2.1.1 :=
      ⟨by simp; omega, let ⟨e, he, h1⟩ := hm; ⟨e, List.mem_append_left _ he, h1⟩⟩
    have next {μ : PMF (z.Reply × KemState G)}
        (hμ : ∀ r ∈ μ.support, r.2.1 = s.1 ∧ ∃ t, r.2.2 = s.2 ++ t) :
        avg μ (fun r => Hop.val (solving k n h) (flagged n h) (f r.1) ((r.2, y), q)) =
          avg μ (fun r => Hop.val (law k true (ownAt n β)) (notedAs n (some h)) (f r.1) (update r.2.1 h d, r.2.2)) :=
      avg_congr fun r hr => let ⟨_, t, e⟩ := hμ r hr; ih r.1 (e ▸ (grow t).1) (e ▸ (grow t).2)
    have o : ownAt n β s.2.length = decide (n < s.2.length) := by simp [ownAt, hlen]
    rcases z with i | ⟨i, ct⟩ <;> simp only [Shared.Gauss.Tool.Hyb.val_ask, solving]
    · by_cases hi : i = h
      · subst hi
        by_cases c : s.2.length < k.m ∧ k.host i = i
        · rw [if_pos ⟨rfl, c⟩, if_neg (by omega), Shared.Gauss.Tool.Hyb.avg_map]
          simp only [law, if_pos c, Shared.Gauss.Tool.Hyb.avg_map, update_self, ← hy, o, hlen, decide_true, ite_true]
          exact congrArg _ (funext fun m => ih _ (grow _).1 (grow _).2)
        · rw [if_neg (fun g => c g.2), Shared.Gauss.Tool.Hyb.avg_map]
          simp only [law, if_neg c, avg_pure]
          exact ih _ hlen hm
      · rw [if_neg (fun g => hi g.1), law_enc_seed d hi, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map, law_enc_own (own := ownAt n β) (own' := fun l => decide (n < l)) o]
        exact next fun r hr => law_grows hr
    · by_cases g : i = h ∧ ∀ x ∈ s.2, ¬ (x.1 = i ∧ x.2.1 = ct)
      · rw [if_pos g, avg_pure]
        obtain ⟨hi, g2⟩ := g
        subst hi
        have hc : ¬ (q.2.2 = true ∧ ct = q.2.1.1) := fun e =>
          let ⟨x, hx, h1, h2⟩ := hm; g2 x hx ⟨h1, h2.trans e.2.symm⟩
        have hf : s.2.find? (fun y => decide (y.1 = i ∧ y.2.1 = ct)) = none :=
          List.find?_eq_none.2 fun x hx => by simpa using g2 x hx
        simp only [law, hf, avg_pure, update_self, if_neg hc, Option.getD_some, hsk, Option.filter_none, Option.map_none,
          Option.getD_none, Option.isSome_none]
        exact ih _ hlen hm
      · have hl : i ≠ h ∨ ∃ e ∈ s.2, e.1 = i ∧ e.2.1 = ct := by
          by_cases hi : i = h
          · refine .inr ?_
            by_contra hn
            exact g ⟨hi, fun x hx e => hn ⟨x, hx, e⟩⟩
          · exact .inl hi
        rw [if_neg g, law_dec_seed d hl, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map]
        exact next fun r hr => law_grows hr
end MoulinMajority.KemHyb
