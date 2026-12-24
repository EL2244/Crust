import Flurry.Proof.RebaseRel
import Common.MLDSA
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
import Common.Basic
/-! # Rebase: the tag for a restart may read base in place of the share -/
noncomputable section
open Common
namespace Flurry.Rebase
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

theorem step_rel (g : Ora G) (rho : Rho) (A : Mat) (x : Call G) (s t : Mem G × Mid G)
    (Φ Φ' : Option x.Value × Mem G × Mid G → ℝ≥0∞) (hr : Rel g s t)
    (hΦ : ∀ r s' t', Rel g s' t' → Φ (r, s') ≤ Φ' (r, t')) :
    Go g Φ Φ' (step (hiddenKeys A) rho A x) (step (based A False) rho A x) s t := by
  obtain ⟨m, K, F, b, l, F', b', l', rfl, rfl, hm, hs⟩ := hr
  have fin : ∀ {r m K F b l F' b' l'}, Fine m → Shares g m F b' → Φ (r, m, alter K F b l) ≤ Φ' (r, m, alter K F' b' l') :=
    fun h h' => hΦ _ _ _ (.mk h h' ..)
  have stay : ∀ r K, Φ (r, m, alter K F b l) ≤ Φ' (r, m, alter K F' b' l') := fun r K => hΦ _ _ _ (.mk hm hs ..)
  cases x with
  | g x =>
    change mean (Common.fixed g (_ <$> own (.g x))) Φ ≤ mean (Common.fixed (after g) (_ <$> own (.g x))) Φ'
    simp only [fx_map, own, fx_call, mean_map, mean_pure]; exact stay _ K
  | h y =>
    change mean (Common.fixed g (_ <$> call (Sum.inl y))) Φ ≤ mean (Common.fixed (after g) (_ <$> call (Sum.inl y))) Φ'
    simp only [fx_map, fx_call, mean_map, mean_pure]; exact stay _ K
  | name i p => exact go_mem (go_last (fin (by exact ⟨hm.offers, hm.keys, hm.tokens⟩) (by exact hs)))
  | peek => simpa only [Go, step, mem_run, fx_pure, mean_pure] using stay _ K
  | offer grp i =>
    refine go_mem (go_test (stay _ K) fun hi => go_blind (ablind_offer m grp i) (stay _) fun out K =>
      go_put (go_pure (fin ?_ (by exact hs))))
    refine ⟨fun o a ha => ?_, fun κ k hk => ?_, hm.tokens⟩
    · by_cases e : o = m.next
      · subst e; simp only [update_self, Option.some.injEq] at ha; subst ha
        refine ⟨Nat.lt_succ_self _, hi, ?_⟩
        cases h : m.keys m.next with
        | none => rfl
        | some k => exact absurd (hm.keys _ _ h).1 (lt_irrefl _)
      · simp only [update_of_ne e] at ha
        exact ⟨Nat.lt_succ_of_lt (hm.offers o a ha).1, (hm.offers o a ha).2⟩
    · exact ⟨Nat.lt_succ_of_lt (hm.keys κ k hk).1, (hm.keys κ k hk).2⟩
  | «open» o e sum =>
    refine go_mem (go_need (stay _ K) fun a ha => go_test (stay _ K) fun _ => go_blind (ablind_H _) (stay _) fun kid K =>
      go_blind (ablind_seed o) (stay _) fun sp K => go_put (go_pure (fin ⟨fun o' a' ha' => ?_,
        fun κ k hk => ?_, fun τ a' h1 h2 => ?_⟩ fun κ k hk hd => ?_)))
    · have e' : o' ≠ o := fun e' => by subst e'; simp at ha'
      simp only [update_of_ne e'] at ha' ⊢; exact hm.offers o' a' ha'
    · by_cases e' : κ = o
      · subst e'; simp only [update_self, Option.some.injEq] at hk; subst hk
        exact ⟨(hm.offers _ a ha).1, (hm.offers _ a ha).2.1⟩
      · simp only [update_of_ne e'] at hk; exact hm.keys κ k hk
    · obtain ⟨k, h3, h4⟩ := hm.tokens τ a' h1 h2
      have e' : a'.key ≠ o := fun e' => by rw [e', (hm.offers _ a ha).2.2] at h3; cases h3
      exact ⟨k, by simp only [update_of_ne e', h3], h4⟩
    · by_cases e' : κ = o
      · subst e'; simp only [update_self, Option.some.injEq] at hk; subst hk; exact (hd rfl).elim
      · simp only [update_of_ne e'] at hk; exact hs κ k hk hd
  | finish κ sp sum =>
    refine go_mem (go_need (stay _ K) fun k hk => ?_)
    cases hd : k.done with
    | some d => exact go_pure (stay _ K)
    | none =>
      refine go_blind (ablind_pads _ _ _ _) (stay _) fun pad K => go_one (fx_turns g k _) (fx_turns (A := A) (after g) k _)
        (go_one (fx_shareBy g m κ k _ sum K F b l) (fx_keep g m κ k (hm.keys κ k hk).2 _ rfl rfl sum K F' b' l')
          (go_put (go_pure (fin ?_ ?_))))
      · refine hm.touch hk ?_ (fun h => (h hd).elim) rfl rfl rfl fun _ _ h _ => .inl h; rfl
      · refine hs.set rfl ?_; rfl
  | agree κ j =>
    exact go_mem (go_need (stay _ K) fun k hk => go_test (stay _ K) fun _ =>
      go_blind (ablind_byPair m k.i j (.tag k.kid k.i j (.agree k.sum)) trivial) (stay _) fun tag K =>
      go_put (go_pure (fin (by exact ⟨hm.offers, hm.keys, hm.tokens⟩) (by exact hs))))
  | vouch κ =>
    exact go_mem (go_need (stay _ K) fun k _ => go_need (stay _ K) fun d _ => go_test (stay _ K) fun _ =>
      go_last (fin (by exact ⟨hm.offers, hm.keys, hm.tokens⟩) (by exact hs)))
  | check κ tag =>
    refine go_mem (go_need (stay _ K) fun k hk => go_need (stay _ K) fun d _ => go_test (stay _ K) fun _ => ?_)
    simp only [take_eq]
    exact go_blind (.each fun j => .ite _ (ablind_take m k j _ _) (.pure _)) (stay _) fun ok K => go_test (stay _ K) fun _ =>
      go_last (fin (by refine hm.touch hk ?_ ?_ rfl rfl rfl fun _ _ h _ => .inl h; exacts [rfl, id])
        (by exact hs.touch hk rfl ⟨rfl, rfl, rfl, rfl⟩))
  | commit κ =>
    refine go_mem (go_need (stay _ K) fun k _ => go_blind (ablind_commit m k) (stay _) fun out K =>
      go_put (go_pure (fin ⟨fun o a ha => ?_, fun κ k hk => ?_, fun τ a h1 h2 => ?_⟩ (by exact hs))))
    · exact ⟨Nat.lt_succ_of_lt (hm.offers o a ha).1, (hm.offers o a ha).2⟩
    · exact ⟨Nat.lt_succ_of_lt (hm.keys κ k hk).1, (hm.keys κ k hk).2⟩
    · by_cases e : τ = m.next
      · subst e; simp only [update_self, Option.some.injEq] at h1; subst h1; exact (h2 rfl).elim
      · simp only [update_of_ne e] at h1; exact hm.tokens τ a h1 h2
  | reveal κ τ salt S L sum msg =>
    refine go_mem (go_need (stay _ K) fun k hk => go_need (stay _ K) fun d hd => go_need (stay _ K) fun a ha =>
      go_test (stay _ K) fun ht => go_blind (.lift (blind_muOf A _ _)) (stay _) fun mu K =>
      go_blind (ablind_seed τ) (stay _) fun sd K => go_put (go_pure (fin ?_ (by exact hs.touch hk rfl ⟨rfl, rfl, rfl, rfl⟩))))
    refine hm.touch hk ?_ ?_ rfl rfl rfl fun τ' a' h1 _ => ?_
    · rfl
    · exact id
    by_cases e : τ' = τ
    · subst e; simp only [update_self, Option.some.injEq] at h1; subst h1
      exact .inr ⟨ht.2.2.2.2.1, by simp [hd]⟩
    · simp only [update_of_ne e] at h1; exact .inl h1
  | answer τ sd =>
    have gone : ∀ τ' a', update m.tokens τ none τ' = some a' → m.tokens τ' = some a' := fun τ' a' h => by
      have e : τ' ≠ τ := fun e => by subst e; simp at h
      rwa [update_of_ne e] at h
    have stay' : ∀ r K (an : List (Party G × Request G)),
        Φ (r, { m with tokens := update m.tokens τ none, answered := an }, alter K F b l) ≤
        Φ' (r, { m with tokens := update m.tokens τ none, answered := an }, alter K F' b' l') := fun r K an =>
      fin ⟨hm.offers, hm.keys, fun τ' a' h => hm.tokens τ' a' (gone τ' a' h)⟩ (by exact hs)
    refine go_mem (go_need (stay _ K) fun a ha => go_need (stay _ K) fun ct hct => go_need (stay _ K) fun k hk => go_put
      (go_blind (ablind_pads _ _ _ _) (stay' _ · _) fun pad K => go_blind (ablind_spins ct) (stay' _ · _) fun w K =>
      go_blind (.lift (blind_fips A _)) (stay' _ · _) fun out K => go_blind (.lift (blind_fips A _)) (stay' _ · _) fun o K =>
      go_blind (ablind_H _) (stay' _ · _) fun d K => ?_))
    obtain ⟨k', h1, h2⟩ := hm.tokens τ a ha (by simp [hct])
    rw [hk] at h1; cases h1
    have e := hs _ k hk h2
    have hb := ablind_answerOn m k τ ct w (G.clip (sampleInBall o)) d (F a.key)
    exact go_sec (Common.fixed g ((answerOn m τ k ct w (G.clip (sampleInBall o)) d (F a.key)).run K)) (·.1)
      (fun r => alter r.2 F b l) (fun r => alter r.2 F' b' l')
      ((fx_answer_left g m k τ a ct w _ d _).trans (hb g g (agree_self g) K F b l))
      ((fx_answer g m k τ a ct w _ d _).trans (e ▸ hb g _ (agree_after g) K F' b' l'))
      (fun x _ => stay' _ x.2 _) fun x z _ => go_put (go_pure (fin
        (by refine hm.touch hk ?_ ?_ rfl rfl rfl fun τ' a' h _ => .inl (gone τ' a' h); exacts [rfl, id])
        (by exact hs.touch hk rfl ⟨rfl, rfl, rfl, rfl⟩)))
  | enter grp i r ds sum v =>
    refine go_mem (go_test (stay _ K) fun ht => go_one (fx_turns g _ _) (fx_turns (A := A) (after g) _ _) ?_)
    set k : Key G := ⟨⟨grp, r.D, ds, [], r.terms⟩, i, r.kid, false, 0, 0, some (r.pk, v), true, 0, none⟩ with hk
    have e := fx_enter_left (A := A) g m m.next k r sum v K F b l
    have e' := fx_enter (A := A) g m m.next k ht.1 r rfl rfl sum v K F' b' l'
    have free : ∀ κ k', m.keys κ = some k' → κ ≠ m.next := fun κ k' h => (hm.keys κ k' h).1.ne
    by_cases hv : value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum)) = v
    · rw [if_pos hv] at e e'
      refine go_sec (unif Dig) some _ _ e e' (fun _ h => by cases h) fun nu _ h => ?_
      cases h
      refine go_put (go_pure (fin ⟨fun o a ha => ?_, fun κ k' h => ?_, fun τ a h1 h2 => ?_⟩ (by refine hs.set rfl ?_; rfl)))
      · obtain ⟨h1, h2, h3⟩ := hm.offers o a ha
        exact ⟨Nat.lt_succ_of_lt h1, h2, by simp only [update_of_ne h1.ne, h3]⟩
      · by_cases e : κ = m.next
        · subst e; simp only [update_self, Option.some.injEq] at h; subst h; exact ⟨Nat.lt_succ_self _, ht.1⟩
        · simp only [update_of_ne e] at h; exact ⟨Nat.lt_succ_of_lt (hm.keys κ k' h).1, (hm.keys κ k' h).2⟩
      · obtain ⟨k', h3, h4⟩ := hm.tokens τ a h1 h2
        exact ⟨k', by simp only [update_of_ne (free _ _ h3), h3], h4⟩
    · rw [if_neg hv] at e e'
      refine go_sec (PMF.pure ()) (fun _ => none) (fun _ => alter K (update F m.next (whole g m k sum)) b l)
        (fun _ => alter K F' b' l') (by rw [PMF.pure_map]; exact e) (by rw [PMF.pure_map]; exact e')
        (fun _ _ => fin hm fun κ k' h hd => ?_) fun _ _ h => by cases h
      rw [update_of_ne (free _ _ h)]; exact hs κ k' h hd
  | give κ j nu γ =>
    exact go_mem (go_need (stay _ K) fun k hk => go_test (stay _ K) fun _ =>
      go_blind (ablind_byPair m k.i j (.tag k.kid k.i j (.gift nu γ)) trivial) (stay _) fun tag K =>
      go_put (go_pure (fin (by refine hm.touch hk ?_ ?_ rfl rfl rfl fun _ _ h _ => .inl h; exacts [rfl, id])
        (by exact hs.touch hk rfl ⟨rfl, rfl, rfl, rfl⟩))))
  | take κ J γ tag =>
    refine go_mem (go_need (stay _ K) fun k hk => go_need (stay _ K) fun nu _ => ?_)
    simp only [take_eq]
    exact go_blind (.each fun j => .ite _ (ablind_take m k j _ _) (.pure _)) (stay _) fun ok K =>
      go_put (go_pure (fin (by refine hm.touch hk ?_ ?_ rfl rfl rfl fun _ _ h _ => .inl h; exacts [rfl, id])
        (by exact hs.touch hk rfl ⟨rfl, rfl, rfl, rfl⟩)))

theorem ends_rel (g : Ora G) (rho : Rho) (A : Mat) (E : Event G) (f : Forgery G) (s t : Mem G × Mid G) (hr : Rel g s t) :
    ends g (hiddenKeys A) A (fun f ok _ m K => K.Good ∧ E f ok m) rho f s ≤
      ends (after g) (based A False) A (fun f ok _ m K => K.Good ∧ E f ok m) rho f t := by
  obtain ⟨m, K, F, b, l, F', b', l', rfl, rfl, -, -⟩ := hr
  change mean (Common.fixed g (verify (hiddenKeys A).callH _ _ _ _ >>= fun r => recompute (hiddenKeys A).callH _ _ _ r.2 >>= _)) _ ≤
    mean (Common.fixed (after g) (verify (hiddenKeys A).callH _ _ _ _ >>= fun r => recompute (hiddenKeys A).callH _ _ _ r.2 >>= _)) _
  rw [fx_bind, fx_bind, blind_verify A _ _ _ g g (agree_self g), blind_verify A _ _ _ g _ (agree_after g), mean_bind,
    mean_bind, mean_map, mean_map]
  refine mean_mono _ fun r _ => ?_
  rw [fx_bind, fx_bind, blind_recompute A _ _ _ g g (agree_self g), blind_recompute A _ _ _ g _ (agree_after g), mean_bind,
    mean_bind, mean_map, mean_map]
  refine mean_mono _ fun x _ => ?_
  change mean (PMF.pure _) _ ≤ mean (PMF.pure _) _
  rw [mean_pure, mean_pure]; exact le_rfl
end Rebase

/-- The tag for a restart may read base in place of F_i, and Answer may read the honest dealers' streams. -/
theorem rebases : Rebases := by
  intro G E 𝒜
  refine Rebase.chance_shift Rebase.offset Rebase.offset_merge _ _ fun g => ?_
  rw [mean_game, mean_game]
  refine mean_mono _ fun A _ => ?_
  refine ((mean_pure _ _).trans_le ?_).trans_eq (mean_pure _ _).symm
  refine mean_mono _ fun rho _ => worth_le_of_rel (Rebase.Rel g) (Rebase.ends_rel g rho A E)
    (fun x s t F F' hr hF => Rebase.step_rel g rho A x s t F F' hr hF) _ _ _ ?_
  exact .mk (K := .empty 0) ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    (fun _ _ h => by cases h) 0 [] 0 []
end Flurry
