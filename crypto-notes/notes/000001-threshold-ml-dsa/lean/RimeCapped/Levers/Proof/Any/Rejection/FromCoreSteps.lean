import RimeCapped.Levers.Proof.Any.Rejection.FromCoreBase
/-! # The core lies below the signer's engine, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject.OfCore (Clean law_true below_until)
open Reject (Deal)
open scoped ENNReal
namespace OfCore
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {Λ : Laws G.ρ}
variable {t : Shared G} {a : Name G → Pair × Vec 6 ℤ} {ys : Name G → Pair} {rs : Name G → Vec 6 ℤ}

/-- The mean of F' after a plan of the signer's engine. -/
def after (κ : Choice) (A : Mat) (g : Seed → Out) (key : Key G) (Λ : Laws G.ρ) (t : Shared G) (a : Name G → Pair × Vec 6 ℤ) {c : Core.Call G} (p : Plan G c)
    (F' : c.Reply × Shared G × (Name G → Pair × Vec 6 ℤ) → ℝ≥0∞) : ℝ≥0∞ := mean ((signer A Λ).act κ g key t a p) F'
theorem after_calm {c : Core.Call G} (r : c.Reply) (k b F') : after κ A g key Λ t a (.calm r k b) F' = F' (r, { t with key := k, books := b }, a) :=
  mean_pure ..
theorem after_draw (i slot join F') : after κ A g key Λ t a (.draw i slot join) F' = mean (Λ.nonce A) fun y => mean (unif G.ρ.Keys) fun keys =>
    F' (some (low (index (image A y)), keys), t.drawn κ i slot join (low (index (image A y))) keys, update a (t.next i) (y, 0)) :=
  (mean_bind ..).trans ((mean_map ..).trans (congrArg _ (funext fun _ => mean_map ..)))
theorem after_drop (n how u F') : after κ A g key Λ t a (.drop n how u) F' = F' (false, t.dropped n u, a) := mean_pure ..
theorem after_refine (n how u e I F') : after κ A g key Λ t a (.refine n how u e I) F' = mean (Λ.finer A (a n).1 I) fun r =>
    F' (r.isSome, t.refined κ n u e I r.isSome, update a n ((a n).1, r.getD 0)) := (mean_map ..).trans (mean_map ..)
theorem after_unkept (n aim u F') : after κ A g key Λ t a (.unkept n aim u) F' = mean (unif (Fin G.ρ.k)) fun ν =>
    F' (some (index (image A (a n).1), none, ν), t.ended n u, update a n 0) := (mean_map ..).trans ((mean_bind ..).trans ((mean_pure ..).trans (mean_map ..)))
theorem after_reveal (n aim u v F') : after κ A g key Λ t a (.reveal n aim u v) F' = mean (unif (Deal G.ρ)) fun o =>
    F' (some (index (image A (a n).1), some (steps v.I (a n).2), o.2), t.revealed g n u aim v.I (index (image A (a n).1)) (a n).2 o,
      update a n (((a n).1.1, (a n).1.2 + (a n).2), 0)) := (mean_bind ..).trans ((mean_pure ..).trans (mean_map ..))
theorem after_refuse (n u far F') : after κ A g key Λ t a (.refuse n u far) F' = F' (false, t.refused n u far, update a n 0) := mean_pure ..
theorem after_flag (n u T I y v F') : after κ A g key Λ t a (.flag n u T I y v) F' =
    mean (Λ.accept (theta v.I T.val (key.rest n.1 T.S) (a n).1)) fun b => F' (b, t.flagged κ key n u T I y b, update a n (if b then a n else 0)) :=
  (mean_map ..).trans ((mean_map ..).trans (congrArg _ (funext fun b => by cases b <;> rfl)))
theorem after_answer (n u T I F') : after κ A g key Λ t a (.answer n u T I) F' = F' (some none, t.answered n u T I, a) := mean_pure ..
theorem after_release (W : Wf key t) {n u T I} (h : (Plan.release n u T I).Valid key t) (F') : after κ A g key Λ t a (.release n u T I) F' =
    F' (some (some (response key T ((members T).map fun m => (a m).1).sum)), t.released κ key n u T I, fun m => if m ∈ members T then 0 else a m) := by
  have e := takeAll_signer (A := A) (Λ := Λ) (members T) t.view a (members_nodup T) fun m hm => by
    obtain ⟨hl, e⟩ := mem_members.1 hm
    obtain ⟨u', -, -, v, -⟩ := W.release_view h _ hl
    rw [e] at v; exact ⟨_, _, _, _, v⟩
  exact (mean_map ..).trans ((congrArg (mean · _) e).trans (mean_pure ..))
/-- One call, from states that match. K serves states that match again, and L lost ones. -/
def Below (κ : Choice) (A : Mat) (g : Seed → Out) (key : Key G) (Λ : Laws G.ρ) (c : Core.Call G) : Prop :=
  ∀ (t : Shared G) (a : Name G → Pair × Vec 6 ℤ) ys rs, Wf key t → Clean g t.table t.met → Hid t a ys rs →
  ∀ (F : c.Reply × Core.State G × (Bytes → Option Out) → ℝ≥0∞) (F' : c.Reply × Shared G × (Name G → Pair × Vec 6 ℤ) → ℝ≥0∞),
  (∀ r t' a' ys' rs', (plan A key c t).Leads key κ g t t' → Clean g t'.table t'.met → Hid t' a' ys' rs' →
    F (r, ⟨t'.key, t'.books, dress t'.log ys' rs'⟩, t'.table) ≤ F' (r, t', a')) → (∀ r r', r'.2.1.lost → F r ≤ F' r') →
  mean (lawWith (ro fun _ => unif Out) (Core.answer Λ A key c ⟨t.key, t.books, dress t.log ys rs⟩) t.table) (fun r => F (r.1.1, r.1.2, r.2)) ≤
    after κ A g key Λ t a (plan A key c t) F'
theorem below_draw (i slot join) : Below κ A g key Λ (.draw i slot join) := by
  intro t a ys rs W clean H F F' K L
  simp only [Core.answer, plan, dress_mayJoin] at K ⊢
  by_cases may : t.MayDraw i slot join
  · rw [if_pos may] at K
    rw [if_pos may, if_pos (by exact may), after_draw]
    simp only [mean_lawWith_sample_seq, mean_lawWith_pure]
    refine mean_mono _ fun y _ => mean_mono _ fun keys _ => le_trans (le_of_eq ?_) (K _ _ _ _ _ ⟨_, _, rfl⟩ clean (H.drawn i slot join _ keys y))
    rw [dress_drawn]; rfl
  · rw [if_neg may] at K
    rw [if_neg may, if_neg (by exact may), after_calm, mean_lawWith_pure]
    exact K _ _ _ _ _ rfl clean H
theorem below_refine (n how) : Below κ A g key Λ (.refine n how) := by
  intro t a ys rs W clean H F F' K L
  have idle : (plan A key (.refine n how) t).Leads key κ g t t → F (false, ⟨t.key, t.books, dress t.log ys rs⟩, t.table) ≤ F' (false, t, a) :=
    fun h => K _ _ _ _ _ h clean H
  rcases hu : t.log.attempts n with _ | u
  · have hd : (dress t.log ys rs).attempts n = none := by simp [dress, hu]
    simp only [Core.answer, plan, hd, hu, Option.filter_none, Option.elim_none, mean_lawWith_pure, after_calm] at idle ⊢
    exact idle rfl
  have hd : (dress t.log ys rs).attempts n = some (wear (ys n) (rs n) u) := by simp [dress, hu]
  by_cases st : u.stage = .drawn
  swap
  · have st' : ¬ (wear (ys n) (rs n) u).stage = .drawn := st
    simp only [Core.answer, plan, hd, hu, Option.filter_some, st, st', decide_false, Bool.false_eq_true, if_false, Option.elim_none, mean_lawWith_pure,
      after_calm] at idle ⊢
    exact idle rfl
  have st' : (wear (ys n) (rs n) u).stage = .drawn := st
  have f := (H n u hu).1 (by simp [st])
  simp only [Core.answer, plan, hd, hu, Option.filter_some, st, st', decide_true, if_true, Option.elim_some, dress_choose] at idle K ⊢
  rcases hx : t.log.choose u how with _ | _ | ⟨e, I⟩ <;> simp only [hx, Option.elim_none, Option.elim_some] at idle K ⊢
  · simp only [mean_lawWith_pure, after_calm]; exact idle rfl
  · simp only [pure_bind, mean_lawWith_pure, after_drop]
    refine le_trans (le_of_eq ?_) (K false (t.dropped n u) a ys rs rfl clean ?_)
    · exact congrArg (fun s => F (false, ⟨t.key, t.books, s⟩, t.table)) (dress_put' t.log ys rs n { u with stage := .dropped, kept := none })
    · simpa only [update_eq_self] using H.put' (t' := t.dropped n u) (h := a n) rfl rfl (by simp [Fits, f])
  · simp only [bind_map_left, mean_lawWith_sample_seq, mean_lawWith_pure, after_refine, f]
    refine mean_mono _ fun r _ => le_trans (le_of_eq ?_) (K r.isSome (t.refined κ n u e I r.isSome) (update a n (ys n, r.getD 0)) ys
      (update rs n (r.getD 0)) ⟨_, rfl⟩ clean ?_)
    · rw [Option.isSome_map]
      refine congrArg (fun s => F (r.isSome, ⟨t.key, t.books, s⟩, t.table)) ?_
      rw [Shared.refined, ← update_eq_self n ys, ← dress_put, update_eq_self]
      cases r <;> rfl
    · simpa only [update_eq_self] using H.put (t' := t.refined κ n u e I r.isSome) (h := (ys n, r.getD 0)) (y := ys n) (r := r.getD 0) rfl rfl
        (by cases r <;> simp [Fits])
end OfCore
end RimeCapped.Levers.Any.Teams
