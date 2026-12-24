import RimeCapped.Levers.Proof.Rejection.FromCoreBase
/-! # The core lies below the signer's engine -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject RimeCapped.Reject.OfCore
open scoped ENNReal
namespace OfCore
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair} {Λ : Laws ρ}

theorem step_le (fit : Fit ρ κ) (hΛ : Λ.rank = unif _) (c : Core.Call ρ) (s : Core.State ρ × (Bytes → Option Out)) (t) (M : Match A g s t) :
    Coupled (fun r r' => r'.2.1.lost ∨ r.1 = r'.1 ∧ Match A g r.2 r'.2) 1 0 (under (ro fun _ => unif Out) (Core.answer Λ A x) c s)
      (host κ A g x (signer A x Λ) c t) := by
  intro F F' h1 hF
  have K (a s' t') (m : Match A g s' t') : F (a, s') ≤ F' (a, t') := hF _ _ (.inr ⟨rfl, m⟩)
  have L (r r') (l : r'.2.1.lost) : F r ≤ F' r' := hF _ _ (.inl l)
  obtain ⟨⟨key, books, atts, aimed, flagged⟩, T⟩ := s
  obtain ⟨t, att⟩ := t
  obtain ⟨rfl, rfl, rfl, rfl, rfl, clean, same⟩ := M
  dsimp only at clean same
  rw [one_mul, add_zero, under, mean_map]
  refine le_of_le_of_eq ?_ (mean_map ..).symm
  dsimp only
  have keep {j} := same_keep same j rfl
  cases c with
  | hash y =>
    simp only [Core.answer, step, mean_lawWith_map, lawWith_call, mean_map]
    exact mean_mono _ fun r hr => K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean.read y r hr, keep⟩
  | deal rest =>
    simp only [Core.answer, step, mean_lawWith_pure, mean_pure]
    split_ifs <;> exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
  | books =>
    simp only [Core.answer, step, mean_lawWith_pure, mean_pure]
    exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
  | slot =>
    simp only [Core.answer, step, mean_lawWith_pure, mean_pure]
    split_ifs <;> exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
  | close ℓ =>
    simp only [Core.answer, step, mean_lawWith_pure, mean_pure]
    exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
  | draw ℓ base =>
    simp only [Core.answer, step]
    split_ifs
    · simp only [mean_lawWith_sample_seq, mean_lawWith_pure, mean_bind, mean_map, signer]
      exact mean_mono _ fun y _ => mean_mono _ fun ks _ => K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.drawn ..)⟩
    · simp only [mean_lawWith_pure, mean_pure]
      exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
  | refine j e =>
    have idle : F (false, ⟨t.key, t.books, atts, t.aimed, t.flagged⟩, t.table) ≤ F' (false, t, update att j (att j)) :=
      K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
    have m := same j
    simp only [touch]
    generalize hu : atts j = u at m
    generalize att j = u' at m idle
    cases m with
    | drawn ℓ b ks y r =>
      rcases b with _ | b
      · simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
      simp only [Core.answer, hu, step]
      rcases offer b.offsets (low (index (image A y)) + b.low) ks e with _ | I
      · simp only [Option.elim, mean_lawWith_pure, mean_pure]
        exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.dropped ..)⟩
      · simp only [Option.elim, mean_lawWith_map, mean_lawWith_sample, mean_map, signer]
        refine mean_mono _ fun r _ => K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ ?_⟩
        rcases r with _ | r
        exacts [.dropped .., .kept ..]
    | dropped ℓ b | kept ℓ b | aimed ℓ b | flagged ℓ b => cases b <;> simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
    | _ => simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
  | reveal j aim =>
    have idle : F (none, ⟨t.key, t.books, atts, t.aimed, t.flagged⟩, t.table) ≤ F' (none, t, update att j (att j)) :=
      K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
    have m := same j
    simp only [touch]
    generalize hu : atts j = u at m
    generalize att j = u' at m idle
    cases m with
    | drawn ℓ b ks y r =>
      simp only [Core.answer, hu, step, mean_lawWith_map, mean_lawWith_sample, signer, withRank, mean_bind, mean_map, mean_pure, hΛ]
      exact mean_mono _ fun _ _ => K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
    | dropped ℓ b ks y l I r =>
      simp only [Core.answer, hu, step, mean_lawWith_map, mean_lawWith_sample, signer, withRank, mean_bind, mean_map, mean_pure, hΛ]
      exact mean_mono _ fun _ _ => K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
    | kept ℓ b ks y l o I r =>
      simp only [Core.answer, hu, step, signer, mean_map, aimAt, mean_lawWith_sample_seq, hΛ]
      rw [mean_unif_prod, mean_comm (unif (Fin ρ.G → Out))]
      refine mean_mono _ fun n _ => ?_
      generalize ha : aim.filter _ = z
      rcases z with _ | aim'
      · simp only [Option.elim_none, mean_lawWith_pure, mean_const]
        exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
      have hmu : aim'.mu.length = 64 := by simpa using (Option.filter_eq_some_iff.1 ha).2
      simp only [Option.elim_some]
      by_cases old : ∃ m, inputs aim'.mu I (place aim' o I (index (image A y)) r) m ∈ t.met
      · simp only [if_pos old, mean_const]
        exact mean_le _ fun _ _ => L _ _ (.inl trivial)
      simp only [if_neg old, mean_lawWith_seq, mean_lawWith_pure]
      refine (mean_challenges fit hmu clean old _).le.trans (mean_mono _ fun os _ => ?_)
      have cl := clean_puts (length_inputs hmu I (place aim' o I (index (image A y)) r)) os clean
      simp only [place] at cl ⊢
      rcases picked _ _ _ _ _ _ with _ | v
      · exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, cl, same_update same _ (.done ..)⟩
      simp only [Option.elim_some]
      split_ifs
      · exact L _ _ (.inr trivial)
      · exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, cl, same_update same _ (.aimed ..)⟩
    | _ => simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
  | flag j =>
    have idle : F (false, ⟨t.key, t.books, atts, t.aimed, t.flagged⟩, t.table) ≤ F' (false, t, update att j (att j)) :=
      K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
    have m := same j
    simp only [touch]
    generalize hu : atts j = u at m
    generalize att j = u' at m idle
    cases m with
    | aimed ℓ b ks y l I z i c w r =>
      simp only [Core.answer, hu, step, mean_lawWith_sample_seq, mean_lawWith_pure]
      split_ifs
      · simp only [signer, mean_map]
        refine mean_mono _ fun b _ => ?_
        cases b
        · exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
        · exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.flagged ..)⟩
      · simp only [mean_pure, mean_pure']
        exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
    | _ => simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
  | release j =>
    have idle : F (none, ⟨t.key, t.books, atts, t.aimed, t.flagged⟩, t.table) ≤ F' (none, t, update att j (att j)) :=
      K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, keep⟩
    have m := same j
    simp only [touch]
    generalize hu : atts j = u at m
    generalize att j = u' at m idle
    cases m with
    | flagged ℓ b ks y l I z i c w r =>
      simp only [Core.answer, hu, step, mean_lawWith_pure]
      split_ifs
      · simp only [signer, mean_map, mean_pure]
        exact K _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, clean, same_update same _ (.done ..)⟩
      · simpa only [mean_pure] using idle
    | _ => simpa only [Core.answer, hu, step, mean_lawWith_pure, mean_pure] using idle
end OfCore

theorem fromCore : FromCore := by
  intro ρ κ fit a g x Λ hΛ w B
  rw [law_true, Core.run, mean_lawWith_seq, mean_lawWith_serve]
  refine below_until (Match := OfCore.Match a.2 g) (Lost := fun t : Shared ρ × _ => t.1.lost) (OfCore.host_lost (signer a.2 x Λ)) (OfCore.step_le fit hΛ) (fun r => mean_ind_le_one ..)
    (fun r l => (if_pos l).ge) (fun o s t m => ?_) B _ _ ⟨rfl, rfl, rfl, rfl, rfl, .start, fun _ => .none⟩
  dsimp only
  split_ifs
  · exact mean_ind_le_one ..
  rw [← law_true, win, m.key, m.aimed, m.flagged, m.table]
  rcases t.1.key with _ | key
  · simp [pure, law]
  · rfl
end RimeCapped.Levers.Reject
