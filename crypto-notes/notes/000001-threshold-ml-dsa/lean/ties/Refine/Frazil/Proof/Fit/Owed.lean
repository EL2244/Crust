import Refine.Frazil.Proof.Fit.Debts
import Refine.Frazil.Proof.Fit.Ends
import Refine.Frazil.Proof.Coordinator.Finish
/-! # What the coordinator owes -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil.Proof Classical Holder Desk Desk.Proof
open frazil.profile (Profile)
open Common (Bytes)
variable {p : Profile} {g : key.Group} {b : Board}

/-! ## The keys of a pass -/
theorem xorAt_length {m : List Bytes} {i n : ℕ} (h : ∀ x ∈ m, i + n ≤ x.length) : (xorAt m i n).length = n := by
  suffices k : ∀ (l : List Bytes) (a : Bytes), a.length = n → (∀ x ∈ l, x.length = n) → (l.foldl xorBytes a).length = n from
    k _ _ (by simp) fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; have := h y hy; simp; omega
  intro l
  induction l with
  | nil => exact fun _ e _ => e
  | cons x l ih => exact fun a e h => ih _ (by simp [xorBytes, e, h x (by simp)]) fun y hy => h y (by simp [hy])
variable {S : ℕ} {μ : Bytes}
theorem keysOf_keyed (fit : FitBoard g.profile b) (task : b.task = some (S, μ)) {x y h terms keys} (kept : b.kept y = some h)
    (size : Sizes terms g.profile.t.val (termsBytes g.profile)) (e : Board.keysOf g S x h terms = some (some keys)) :
    keys.1.length = g.profile.t.val ∧ Keyed g.profile keys.2 := by
  obtain ⟨lt, count⟩ := fit.task _ task
  obtain ⟨s, hs, hh⟩ := Option.bind_eq_some_iff.1 kept
  have form := (fit.batches s (List.mem_of_find?_eq_some hs)).2 h (List.mem_of_getElem? (Option.join_eq_some_iff.1 hh))
  unfold Board.keysOf at e
  split at form <;> rename_i c
  · rw [form] at e
    cases e
    refine ⟨by simp [size.1], by simp [size.1], fun k hk => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    rw [keyBytes, if_pos c]
    refine xorAt_length fun t ht => ?_
    have := List.mem_range.1 hj
    rw [size.2 t ht, termsBytes, if_pos c, ← size.1]; omega
  · obtain ⟨L, hL, -⟩ := form
    rw [Option.mem_def.1 hL] at e
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨by simp [count], by simp [count], fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    unfold openKeys at er
    dsimp only at er
    cases q : sumTerms g.profile terms <;> rw [q] at er
    · cases er
    obtain ⟨_, -, er⟩ := Option.bind_eq_some_iff.1 er
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.some.inj er)
    simp [keysOf, rising_lt lt hj, keyOf, Refine.Mldsa.read, keyBytes, c]
theorem opensAll_keyed (fit : FitBoard g.profile b) (task : b.task = some (S, μ)) {answers : List Bytes} (count : answers.length = g.profile.t.val) :
    ∀ n i (f : Live) counts x, (0 < n → f.chains.length = g.profile.t.val) → (∀ a ∈ answers, i + bodyBytes g.profile * n ≤ a.length) →
    Board.opensAll g S μ answers n i f { b with counts, run := none } = some x → ∀ keys sig f', x.1 = .ok (some (keys, sig), f') → Keyed g.profile keys
  | 0, _, _, _, _, _, _, e => by cases e; rintro _ _ _ ⟨⟩
  | n + 1, i, f, counts, x, ch, room, e => by
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 e
    unfold Board.opens at hz
    dsimp only at hz
    split at hz
    · cases hz; cases e; nofun
    rename_i h kept
    obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 hz
    rcases r with _ | keys
    · cases e; nofun
    obtain ⟨k1, k2⟩ := keysOf_keyed fit task (show b.kept _ = some h from kept) ⟨by simp [cutAt, ch n.succ_pos, count], fun t ht => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have := room _ (List.getElem_mem (show j < answers.length by simp [cutAt] at hj; omega))
      simp only [cutAt, List.getElem_zipWith, List.getElem_map, wrapped, Lists.kp_under_length, List.length_take, List.length_drop, List.drop_zero]
      rw [Nat.mul_succ] at this
      unfold bodyBytes at this ⊢; omega⟩ er
    dsimp only at e
    split at e
    · rename_i q
      split at q
      · cases q
        exact opensAll_keyed fit task count n _ _ _ x (fun _ => by simp [ch n.succ_pos, k1]) (fun a ha => by
          have := room a ha; rw [Nat.mul_succ] at this; omega) e
      · cases q
    · cases e
      split
      · rintro _ _ _ ⟨⟩
      · rintro _ _ _ ⟨⟩; exact k2
theorem reads_keyed (fit : FitBoard g.profile b) (task : b.task = some (S, μ)) {f answers x} (hf : FitLive g.profile f)
    (e : Board.reads g { b with run := none } S μ f answers = some x) : ∀ keys sig f', x.1 = .ok (.inr (keys, sig), f') → Keyed g.profile keys := by
  unfold Board.reads at e
  dsimp only at e
  split at e
  · cases e; nofun
  rename_i size
  rw [not_not] at size
  split at e
  · cases e; rintro _ _ _ ⟨⟩
  rename_i shown
  split at e
  · cases e; nofun
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  have := opensAll_keyed fit task size.1 _ _ _ _ z (fun pos => by
    simp only [Board.started, List.length_mapIdx, List.length_append, List.length_map, List.length_range, hf.chains, Live.keys]
    split <;> simp [*]) (fun a ha => by rw [size.2 a ha, Live.answerBytes, if_neg shown, Live.masksFrom]; omega) hz
  split
  · nofun
  · rintro _ _ _ ⟨⟩; exact this _ _ _ rfl
  · cases maskedSums answers _ _
    · nofun
    · rintro _ _ _ ⟨⟩
/-- Respond goes to each signer behind the first part of its debt. -/
theorem asks_owing {f keys} (task : b.task = some (S, μ)) (h : Runs g.profile b.owed) (pulls : Pulls g.profile 4) :
    Runs g.profile (b.asksRests g S f keys).2.owed ∧ Led g.profile b (b.asksRests g S f keys) := by
  let E (i : ℕ) := entry 6 f.coin (le 1 (f.opened - 1) ++ keys[i]!)
  refine ⟨send_runs h S, ?_⟩
  rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  refine ⟨S, μ, fun j => E ((rising S).idxOf j), task, ⟨by simp [E, entry, le_one'], .inr ⟨pulls, fun _ => by simp [E, entry, le_one', byteAt]⟩⟩,
    List.forall₂_iff_get.2 ⟨by simp, fun i hi _ => ?_⟩⟩
  obtain ⟨n, le, r, k, z⟩ := paid_led h (.refl _) (List.getElem_mem hi)
  exact ⟨n, le, _, r, k, z, by simp [E, (rising_nodup S).idxOf_getElem]⟩
theorem round_owing {answers x} (fit : FitBoard g.profile b) (books : Books g b) (h : Owing g b) (e : b.round g answers = some x) :
    Owing g x.2 ∧ Led g.profile b x := by
  unfold Board.round at e
  split at e
  swap
  · cases e; exact ⟨h, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
  rename_i S μ f task hr
  have k := fit_cases (fit.run f hr).2
  have listed : Listed' { b with run := none } f := Books.listed books f hr
  have ht : ∀ t ∈ b.task, (rising t.1).length = g.profile.t.val := fun t ht => (fit.task t ht).2
  have same (counts) (f' : Live) (a : f'.coin = f.coin) (c : f'.positions = f.positions) : Owing g { b with counts, run := some f' } :=
    ⟨fun y hy => h.1 y (by simpa only [Board.unspent, hr, Option.elim, a, c] using hy), h.2⟩
  have shut (counts) : Owing g (Board.close g { b with counts, run := none } f) := close_owing (same _ f rfl rfl) rfl ht fun z => (k.2.2.1 z).due
  have steps (counts) (f' : Live) (reply) (a : f'.coin = f.coin) (c : f'.positions = f.positions) (d : f'.due = [])
      (e : Board.steps g { b with counts, run := none } S μ f' reply = some x) : Owing g x.2 ∧ Led g.profile b x := by
    obtain ⟨found, -, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e <;> cases e
    · refine And.imp resume_owing (fun o => resume_led o (close_grows (b := { b with counts, run := none }) _) fun z => fit.index.1 (by rwa [close_index] at z))
        (and_self_iff.2 ?_)
      exact close_owing (same counts _ a c) rfl ht fun z => absurd d z
    · refine ⟨⟨(same counts _ a c).1, send_runs h.2 _⟩, ?_⟩
      rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exact ⟨S, μ, fun _ => _, task, ⟨by simp [entry, le_one'], .inl ⟨fun _ => rfl, .inl (by simp [entry, le_one', byteAt])⟩⟩,
        send_led (b := { b with counts, run := none }) h.2 (.refl _) _⟩
  split at e
  · rename_i cut
    unfold Board.roundCut at e
    split at e
    · cases e; exact ⟨shut _, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
    split at e
    · obtain ⟨⟨r, b'⟩, hz, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨q1, -, q3⟩ := readsHeads_quiet listed (k.2.1 ‹_›) hz
      dsimp only at q1 q3
      rw [q1] at e
      rcases r with _ | ⟨_ | keys, f'⟩ <;> dsimp only at e
      · cases e; exact ⟨shut _, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
      · exact steps _ f' _ (q3 _ _ rfl).1 (q3 _ _ rfl).2.1 ((q3 _ _ rfl).2.2.trans ‹_›) e
      · cases e
        have := asks_owing (b := { b with counts := b'.counts, run := none }) (f := f') (keys := keys) task h.2 (fit.index.2 f hr cut.1)
        exact ⟨⟨(same b'.counts { f' with due := keys } (q3 _ _ rfl).1 (q3 _ _ rfl).2.1).1, this.1⟩, this.2⟩
    · obtain ⟨y, ey⟩ := readsRests_ok (S := S) (μ := μ) (answers := answers) listed (k.2.2.1 ‹_›)
      have o := ends_owing (b := { b with run := none }) f.opened (same _ f rfl rfl) rfl
      rw [ey] at e
      cases y <;> cases e
      · exact ⟨resume_owing o, resume_led o (ends_grows (b := { b with run := none }) _ _) fun z => fit.index.1 (by rwa [ends_index] at z)⟩
      · exact ⟨o, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
  · have due := k.2.2.2 ‹_›
    obtain ⟨⟨r, b'⟩, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q1, -, q3⟩ := reads_quiet listed (k.2.1 due) hz
    have keyed := reads_keyed fit task (k.2.1 due) hz
    dsimp only at q1 q3 keyed
    rw [q1] at e
    rcases r with _ | ⟨_ | ⟨keys, sig⟩, f'⟩
    · cases e; exact ⟨shut _, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
    · exact steps _ f' _ (q3 _ _ rfl).1 (q3 _ _ rfl).2.1 ((q3 _ _ rfl).2.2.trans due) e
    · have o := show_owing (b := { b with counts := b'.counts, run := none }) (same _ f' (q3 _ _ rfl).1 (q3 _ _ rfl).2.1) rfl ht (keyed _ _ _ rfl)
      cases sig <;> cases e
      · exact ⟨resume_owing o, resume_led o (show_grows (b := { b with counts := b'.counts, run := none }) _ _)
          fun z => fit.index.1 (by rwa [Board.show, ends_index] at z)⟩
      · exact ⟨o, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩

theorem owes_holds : Owes := fun g hp => by
  refine ⟨fun _ le _ => paid_short le, fun s => ⟨by simp [Board.unspent, fresh], fun o ho => ⟨0, List.eq_of_mem_replicate ho ▸ run_nil⟩⟩, fun b fit books h =>
    ⟨fun _ _ _ => ⟨h, ⟨h.1, fun o ho => let ⟨y, hy, e⟩ := List.mem_map.1 ho; e ▸ (paid_run (h.2 y hy)).2⟩, fun o ho => (paid_run (h.2 o ho)).1⟩,
      ⟨by simp [Board.unspent, fresh], fun o ho => ⟨0, List.eq_of_mem_replicate ho ▸ run_nil⟩⟩, fun γ o m len admits => ?_,
      abandon_owing fit h, ?_⟩⟩
  · have drop : Owing g (b.dropped γ) := by
      unfold Board.dropped; split
      · exact ⟨h.1, Runs.all h.2 ⟨(γ, 0), ⟨len, Nat.two_pow_pos _⟩, .inr (.inr ⟨3, le_rfl, rfl⟩)⟩⟩
      · exact h
    refine ⟨?_, drop⟩
    unfold Board.committed
    split
    swap
    · exact drop
    rename_i x e
    split at e
    swap
    · cases e
    unfold Board.add at e
    dsimp only at e
    split at e
    swap
    · cases e
    obtain ⟨all, -, e⟩ := then_ok.1 e
    cases e
    refine ⟨fun y hy => ?_, h.2⟩
    have new : ∀ n ≤ 512, ∀ z ∈ namesOf γ n, Whole z := fun n hn z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact ⟨len, by have := List.mem_range.1 hi; show i < 65536; omega⟩
    simp only [Board.unspent, List.map_append, List.mem_append, List.mem_map] at hy
    rcases hy with (((hy | ⟨z, hz, rfl⟩) | hy | ⟨z, hz, rfl⟩) | hy | ⟨z, hz, rfl⟩) | hy
    · exact h.1 y (by simp only [Board.unspent, List.mem_append, List.mem_map]; exact .inl (.inl (.inl hy)))
    · exact new _ (by have := admits.1; omega) z hz
    · exact h.1 y (by simp only [Board.unspent, List.mem_append, List.mem_map]; exact .inl (.inl (.inr hy)))
    · exact new _ admits.2.1 z hz
    · exact h.1 y (by simp only [Board.unspent, List.mem_append, List.mem_map]; exact .inl (.inr hy))
    · exact new _ (by have := admits.2.2.1; omega) z hz
    · exact h.1 y (by simp only [Board.unspent, List.mem_append, List.mem_map]; exact .inr hy)
  · rintro x (rfl | ⟨S, ctx, M, rfl⟩ | ⟨answers, e⟩)
    · exact ⟨resume_owing h, resume_led h (.refl _) fit.index.1⟩
    · unfold Board.begin
      split_ifs
      · exact ⟨h, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
      · have k := abandon_owing fit h
        refine ⟨resume_owing (b := { b.abandon g with task := _ }) k, resume_led (c := { b.abandon g with task := _ }) k abandon_grows ?_⟩
        refine fun z => fit.index.1 (Eq.trans (Eq.symm ?_) z)
        rw [Board.abandon]
        cases b.run
        exacts [rfl, close_index _]
      · exact ⟨h, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩
    · exact round_owing fit books h e

end Refine.Frazil.Fit
