import RimeCapped.Levers.Proof.Any.Rejection.FromCoreSteps
/-! # The core lies below the signer's engine: reveals, flags, responses and the whole run -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject.OfCore (Clean law_true below_until)
open Reject (Deal)
open scoped ENNReal
namespace OfCore
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {Λ : Laws G.ρ}

theorem below_reveal (fit : Levers.Fit G.ρ κ) (hΛ : Λ.rank = unif _) (n aim) : Below κ A g key Λ (.reveal n aim) := by
  intro t a ys rs W clean H F F' K L
  have idle : (plan A key (.reveal n aim) t).Leads key κ g t t → F (none, ⟨t.key, t.books, dress t.log ys rs⟩, t.table) ≤ F' (none, t, a) :=
    fun h => K _ _ _ _ _ h clean H
  rcases hu : t.log.attempts n with _ | u
  · have hd : (dress t.log ys rs).attempts n = none := by simp [dress, hu]
    simp only [Core.answer, plan, hd, hu, Option.filter_none, Option.elim_none, mean_lawWith_pure, after_calm] at idle ⊢
    exact idle rfl
  have hd : (dress t.log ys rs).attempts n = some (wear (ys n) (rs n) u) := by simp [dress, hu]
  by_cases st : u.stage ∈ [.drawn, .dropped, .kept]
  swap
  · have st' : ¬ (wear (ys n) (rs n) u).stage ∈ [.drawn, .dropped, .kept] := st
    simp only [Core.answer, plan, hd, hu, Option.filter_some, st, st', decide_false, Bool.false_eq_true, if_false, Option.elim_none, mean_lawWith_pure,
      after_calm] at idle ⊢
    exact idle rfl
  have st' : (wear (ys n) (rs n) u).stage ∈ [.drawn, .dropped, .kept] := st
  have f := (H n u hu).1 st
  simp only [Core.answer, plan, hd, hu, Option.filter_some, st, st', decide_true, if_true, Option.elim_some, dress_aims] at K ⊢
  rcases hv : u.kept with _ | v
  · have hv' : (wear (ys n) (rs n) u).kept = none := by simp [wear, hv]
    simp only [hv, hv', Option.elim_none, mean_lawWith_sample_seq, mean_lawWith_pure, after_unkept, f, hΛ] at K ⊢
    refine mean_mono _ fun ν _ => le_trans (le_of_eq ?_) (K _ (t.ended n u) (update a n 0) ys rs rfl clean (H.put' rfl rfl (by simp [Fits])))
    rw [Shared.ended, ← dress_put']
    simp only [wear, hv, Option.map_none]
  have hv' : (wear (ys n) (rs n) u).kept = some ⟨v.e, v.I, rs n⟩ := by simp [wear, hv]
  have kp : u.stage = .kept := by
    have := W.unkept n u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false, hv, reduceCtorEq, imp_false, not_or] at st this
    tauto
  have f' := (H n u hu).2.1 kp
  simp only [hv, hv', Option.elim_some, after_reveal, f, f', mean_lawWith_sample_seq, hΛ] at K ⊢
  rw [mean_unif_prod, mean_comm (unif (Fin G.ρ.G → Out))]
  refine mean_mono _ fun ν _ => ?_
  set k : G.ρ.Index := index (image A (ys n)) with hk
  have hid {t' : Shared G} (e : t'.log.attempts = (t.shown n u k (rs n)).log.attempts) (tk : t'.taken = t.taken) :
      Hid t' (update a n (((ys n).1, (ys n).2 + rs n), 0)) ys rs := H.put' e tk (by simp [Fits])
  have put : (dress t.log ys rs).put n ⟨u.slot, u.team, .shown, some ⟨v.e, v.I, rs n⟩, ys n⟩ = dress (t.shown n u k (rs n)).log ys rs := by
    rw [Shared.shown, ← dress_put']
    simp only [wear, hv, Option.map_some]
  rcases hz : t.log.aims n u aim with _ | ⟨m, T, x, e⟩
  · simp only [Option.elim_none, pure_bind, mean_lawWith_pure]
    refine le_mean _ fun o _ => ?_
    have e : t.revealed g n u aim v.I k (rs n) (o, ν) = t.shown n u k (rs n) := by rw [Shared.revealed, hz]; rfl
    refine le_trans (le_of_eq ?_) (K _ _ _ ys rs ⟨_, _, (o, ν), rfl⟩ (e ▸ clean) (hid (by rw [e]) (by rw [e]; rfl)))
    rw [e, ← put]; rfl
  have hmu : x.mu.length = 64 := (aims_eq.1 hz).2.2.2.2.1
  by_cases old : ∃ j, asked (m, T, x, e) v.I k (rs n) j ∈ t.met
  · refine mean_le _ fun _ _ => le_mean _ fun o _ => L _ _ (.inl ?_)
    simp only [Shared.revealed, hz, Option.elim_some, if_pos old]
  simp only [Option.elim_some, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
  refine (Reject.OfCore.mean_challenges fit hmu clean old _).trans_le (mean_mono _ fun o _ => ?_)
  have e' : t.revealed g n u aim v.I k (rs n) (o, ν) =
      (t.shown n u k (rs n)).aimed m T x.mu v.I (asked (m, T, x, e) v.I k (rs n)) o (chosen g (m, T, x, e) v.I k (rs n) (o, ν)) := by
    simp only [Shared.revealed, hz, Option.elim_some, if_neg old]
  refine le_trans (le_of_eq ?_) (K _ _ _ ys rs ⟨_, _, (o, ν), rfl⟩ (e' ▸ Reject.OfCore.clean_puts (Reject.OfCore.length_inputs hmu _ _) o clean)
    (hid (by rw [e']; rfl) (by rw [e']; rfl)))
  rw [e']
  simp only [wear, ← hk, put]
  rfl
theorem below_flag (n) : Below κ A g key Λ (.flag n) := by
  intro t a ys rs W clean H F F' K L
  have V := valid A key (.flag n) t
  simp only [Core.answer, plan, dress_member] at K V ⊢
  rcases hx : t.log.member n .shown with _ | ⟨u, T, ⟨I, y⟩, v⟩
  · simp only [hx, Option.map_none, Option.elim_none, mean_lawWith_pure, after_calm] at K ⊢
    exact K _ _ _ _ _ rfl clean H
  obtain ⟨hu, st, -, -, hv⟩ := member_eq.1 hx
  dsimp only at hu st hv
  simp only [hx, Option.map_some, Option.elim_some, mean_lawWith_map, mean_lawWith_sample] at K V ⊢
  have flag (b : Bool) (u' : Try G) (e : wear (ys n) (rs n) u' = wear (ys n) (rs n) u) :
      (dress t.log ys rs).flag n (wear (ys n) (rs n) u) T y b = dress (t.log.flag n u' T y b) ys rs := by
    have o := dress_others t.log ys rs T.S T.num n.1 (·.stage ∈ [.flagged, .answered]) (·.stage ∈ [.flagged, .answered]) fun _ _ _ => .rfl
    have p := dress_put' t.log ys rs n { u' with stage := if b then .flagged else .done }
    rw [← e]
    simp only [Record.flag, o]
    exact congrArg (fun s : Record G Pair Challenge => Record.mk s.attempts _ _ _) p
  split_ifs at K V ⊢ with ad ok far
  · have I' := (W.aimed_self V.1).2 v hv
    have f := (H n u hu).2.2 (by simp [st]) (W.not_taken hu (by simp [st]))
    rw [after_flag, I', f]
    refine mean_mono _ fun b _ => le_trans (le_of_eq ?_) (K _ (t.flagged κ key n u T I y b) _ ys rs ⟨_, rfl⟩ clean (H.put' rfl rfl ?_))
    · rw [flag b _ (show wear (ys n) (rs n) { u with val := { u.val with c := T.val, x := key.rest n.1 T.S } } = _ from rfl)]; rfl
    · cases b <;> simp [Fits, f]
  · exact mean_le _ fun _ _ => (L _ (false, t.refused n u _, update a n 0) (Or.inr (Or.inr ad))).trans_eq (after_refuse ..).symm
  · exact absurd far.1 ad
  · rw [after_refuse, mean_pure']
    refine le_trans (le_of_eq ?_) (K _ (t.refused n u _) _ ys rs rfl clean (H.put' rfl rfl (by simp [Fits])))
    rw [flag false u rfl]; simp only [Record.flag, Bool.false_eq_true, false_and, if_false]; rfl
theorem below_respond (n) : Below κ A g key Λ (.respond n) := by
  intro t a ys rs W clean H F F' K L
  have V := valid A key (.respond n) t
  simp only [Core.answer, plan, dress_member, mean_lawWith_pure] at K V ⊢
  rcases hx : t.log.member n .flagged with _ | ⟨u, T, ⟨I, y⟩, v⟩
  · simp only [hx, Option.map_none, Option.filter_none, Option.elim_none, after_calm] at K ⊢
    exact K _ _ _ _ _ rfl clean H
  obtain ⟨hu, st, -, -, hv⟩ := member_eq.1 hx
  dsimp only at hu st hv
  by_cases may : (t.books n.1).MayAnswer u.slot
  swap
  · have may' : ¬ (t.books n.1).MayAnswer (wear (ys n) (rs n) u).slot := may
    simp only [hx, Option.map_some, Option.filter_some, may, may', decide_false, Bool.false_eq_true, if_false, Option.elim_none, after_calm] at K ⊢
    exact K _ _ _ _ _ rfl clean H
  have may' : (t.books n.1).MayAnswer (wear (ys n) (rs n) u).slot := may
  have o := dress_others t.log ys rs T.S T.num n.1 (·.stage = .answered) (·.stage = .answered) fun _ _ _ => .rfl
  have p := dress_put' t.log ys rs n { u with stage := .answered }
  simp only [hx, Option.map_some, Option.filter_some, may, may', decide_true, if_true, Option.elim_some, o] at K V ⊢
  have hid : Hid (t.answered n u T I) a ys rs := by
    simpa only [update_eq_self] using H.put' (t' := t.answered n u T I) (h := a n) rfl rfl
      ⟨by simp, by simp, fun _ => (H n u hu).2.2 (by simp [st])⟩
  split_ifs at K V ⊢ with last
  · rw [after_release W V]
    refine le_trans (le_of_eq ?_) (K _ (t.released κ key n u T I) _ ys rs rfl clean fun m u' hm => ?_)
    · refine congrArg₂ (fun z s => F (some (some z), ⟨t.key, _, s⟩, t.table)) ?_ p
      rw [response, sum_add_distrib, members, List.map_map, Finset.sum_map_toList, Prod.fst_sum]
      refine congrArg (· + _) (sum_congr rfl fun l hl => ?_)
      obtain ⟨u', a', s', -, -, -, nt⟩ := W.release_view V l hl
      have := (H _ u' a').2.2 (List.mem_cons_of_mem _ s') nt
      simp only [dress, a', Option.map_some, Option.getD_some, wear, comp_apply, this]
    · by_cases c : m ∈ members T
      · have s : u'.stage ∈ [.flagged, .answered] := by
          by_cases e : m = n
          · subst e
            have hm' : update t.log.attempts m (some { u with stage := .answered }) m = some u' := hm
            rw [update_self] at hm'
            simp [← Option.some.inj hm']
          · obtain ⟨u'', a', s', -⟩ := W.release_view V _ (mem_members.1 c).1
            rw [(mem_members.1 c).2] at a'
            exact Option.some.inj (a'.symm.trans ((update_of_ne e ..).symm.trans hm)) ▸ s'
        refine ⟨fun h => ?_, fun h => ?_, fun _ h => absurd (List.mem_append_left _ c) h⟩ <;> rcases List.mem_pair.1 s with e | e <;> simp [e] at h
      · have := hid m u' hm
        simp only [if_neg c]
        exact ⟨this.1, this.2.1, fun h nt => this.2.2 h fun k => nt (List.mem_append_right _ k)⟩
  · rw [after_answer]
    exact le_trans (le_of_eq (congrArg (fun s => F (some none, ⟨t.key, _, s⟩, t.table)) p)) (K _ (t.answered n u T I) a ys rs rfl clean hid)
theorem below (fit : Levers.Fit G.ρ κ) (hΛ : Λ.rank = unif _) : ∀ c : Core.Call G, Below κ A g key Λ c
  | .hash y => fun t a ys rs _ clean H F F' K _ => by
    have e : after κ A g key Λ t a (plan A key (.hash y) t) F' = mean (ro (fun _ => unif Out) y t.table) fun r => F' (r.1, t.hashed y r.2, a) :=
      mean_map ..
    simp only [e, Core.answer, mean_lawWith_map, lawWith_call]
    exact mean_mono _ fun r hr => K _ (t.hashed y r.2) a ys rs ⟨_, rfl⟩ (clean.read y r hr) H
  | .deal rest => fun t a ys rs _ clean H F F' K _ => by
    simp only [Core.answer, plan, mean_lawWith_pure] at K ⊢
    split_ifs at K ⊢ <;> rw [after_calm] <;> exact K _ _ _ _ _ rfl clean H
  | .books i => fun t a ys rs _ clean H F F' K _ => by
    simp only [Core.answer, plan, mean_lawWith_pure, after_calm] at K ⊢
    exact K _ _ _ _ _ rfl clean H
  | .slot i => fun t a ys rs _ clean H F F' K _ => by
    simp only [Core.answer, plan, mean_lawWith_pure, after_calm] at K ⊢
    split_ifs at K ⊢ <;> exact K _ _ _ _ _ rfl clean H
  | .close i slot => fun t a ys rs _ clean H F F' K _ => by
    simp only [Core.answer, plan, mean_lawWith_pure, after_calm] at K ⊢
    exact K _ _ _ _ _ rfl clean H
  | .draw .. => below_draw _ _ _ | .refine .. => below_refine _ _ | .reveal .. => below_reveal fit hΛ _ _ | .flag _ => below_flag _ | .respond _ => below_respond _
end OfCore

theorem fromCore_of (K : Keeps) : FromCore := by
  intro G κ ℓ fit a g key Λ hΛ w B
  rw [law_true, Core.run, mean_lawWith_seq, mean_lawWith_serve]
  refine below_until (h' := (signer a.2 Λ).host κ a.2 g key) (Match := OfCore.Match a.2 g key) (Lost := fun t => t.1.lost)
    (fun c t l r hr => ?_) ?_ (fun r => mean_ind_le_one ..) (fun r l => (if_pos l).ge) ?_ B _ _
    ⟨0, 0, rfl, Wf.start, .start, fun _ _ h => nomatch h⟩
  · exact l.imp ((signer a.2 Λ).leads _ _ r hr).lost.1 ((signer a.2 Λ).leads _ _ r hr).lost.2
  · rintro c _ ⟨t, b⟩ ⟨ys, rs, rfl, W, clean, H⟩ F F' - hF
    rw [one_mul, add_zero, under, mean_map]
    exact OfCore.below fit.row.1 hΛ c t b ys rs W clean H F F' (fun r t' b' ys' rs' le cl hid =>
      hF _ _ (.inr ⟨rfl, ys', rs', rfl, K G κ g key t t' c _ W (valid ..) le, cl, hid⟩)) fun r r' l => hF _ _ (.inl l)
  · rintro o _ ⟨t, b⟩ ⟨ys, rs, rfl, -⟩
    dsimp only [final]
    split_ifs
    · exact mean_ind_le_one ..
    rw [← law_true, Shared.win]
    rcases t.key with _ | k
    · simp [pure, law]
    · rfl
end RimeCapped.Levers.Any.Teams
