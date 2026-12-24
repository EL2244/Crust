import Refine.Yedoma.Proof.Coordinator.Round
import Refine.Yedoma.Proof.Coordinator.Returns
/-! # The claims on the coordinator, from those on batches -/
noncomputable section
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma Classical _root_.Refine.Yedoma.Proof.Coordinator

theorem plansFit : PlansFit := Coordinator.plansFit

theorem coordinatorFollows_of (W : WatchFollows) : CoordinatorFollows := fun hw _ => ⟨fun _ _ t setup U a b hg => new_follows hw t setup U a b hg, fun x c h ht =>
  have ⟨hp, hs, hsm⟩ := ht.books
  ⟨spec_of_eq rfl (by rw [← h.books]; exact ⟨rfl, rfl⟩), choose_follows hw h hsm, ask_follows hw h,
    fail_follows hw h hs.ended (loose_of_small hsm), discard_follows h,
    close_follows hw h true (loose_of_small hsm) fun l hl => ⟨(ht.live l hl).1, (ht.live l hl).2.1, (ht.live l hl).2.2.1⟩,
    start_follows hw h hp hs (loose_of_small hsm) false, begin_follows hw h ht,
    fun m => ⟨fun n => request_follows W hw h ht n m, batch_follows W hw h ht m, round_follows hw h ht m⟩⟩⟩

theorem coordinatorReturns_of (W : WatchReturns) : CoordinatorReturns := by
  refine fun E L => ⟨fun G t setup U a b c e => ?_, fun c h => ?_⟩
  · unfold Yedoma.Coordinator.new at e
    simp only at e
    split_ifs at e with k
    cases e
    exact ⟨⟨k.1, k.2.1⟩, empty_sound k.2.2, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hb := h.books.1
  have of {α k} {x : Coordinator.Acts α} (e : Keeps E c k x) (hk : k ≤ 256) : ∃ c' ∈ (x c).map (·.2), c'.Good E ∧ c.books.Adds c'.books 256 :=
    have ⟨_, c', e, g, n⟩ := e
    ⟨c', by rw [e]; rfl, g, adds_trans n (adds_refl _ 0) hk⟩
  refine ⟨fun hs => ⟨⟨h.key.1, hb, hs⟩, fun w hw => (h.work w hw).1, fun l hl => ?_⟩, fun a fair => ?_⟩
  · obtain ⟨⟨k1, k2, k3, _, _, ⟨_, -, S, -⟩, -⟩, -⟩ := h.live l hl
    exact ⟨k1, k2, k3 ▸ S.plain.1.2.2.2.1, S.plain.1⟩
  cases a with
  | choose a b =>
    refine ⟨_, rfl, ?_⟩
    unfold Yedoma.Coordinator.choose
    simp only
    split_ifs with k
    · exact ⟨⟨h.key, ⟨⟨⟨hb.sets.1, hb.sets.2.1, k.1⟩, hb.numbers, hb.parts, hb.ready, hb.ended⟩, h.books.2⟩, h.work, h.live⟩, adds_refl ..⟩
    · exact ⟨h, adds_refl ..⟩
  | ask => exact ⟨_, rfl, ⟨h.key, ask_keeps hb h.books.2, h.work, h.live⟩, adds_refl ..⟩
  | request n m => exact of (request_keeps W L h _ _) le_rfl
  | batch m => exact of (batch_keeps W L h m) le_rfl
  | fail => exact ⟨_, rfl, fail_good h, fail_adds hb⟩
  | discard => exact ⟨_, rfl, ⟨h.key, discard_keeps hb, fun _ h => (by cases h), fun _ h => (by cases h)⟩, Nat.zero_le _, Nat.le_add_right ..⟩
  | abandon => exact ⟨_, rfl, (close_good h.key h.books h.work true).1,
      adds_trans (close_small (fun l hl => (h.live l hl).1) true) (adds_refl _ 0) (by omega)⟩
  | begin ctx message => exact of (begin_keeps L h _ _) (by omega)
  | resume => exact of (start_keeps L h false) (by omega)
  | round m => exact of (round_keeps L h m) (by omega)
  | fields n ahead counts => exact ⟨_, rfl, ⟨h.key, ⟨⟨hb.sets, hb.numbers, hb.parts, hb.ready, hb.ended⟩, h.books.2⟩, h.work, h.live⟩,
      Nat.le_add_right .., le_trans fair (Nat.le_add_right ..)⟩

theorem call_follows (F : CoordinatorFollows) (hw : SeedEngine.Words64) [Engine] {x c c'} (h : IsCoordinator x c) (ht : c.Tidy) (a : Call)
    (e : a.move c = some c') : a.call x ⦃ x' => IsCoordinator x' c' ⦄ := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (F hw).2 x c h ht
  have of {α β} {call : Result (α × coordinator.Coordinator)} {y : Option (β × Yedoma.Coordinator)} {rel}
      (f : Follows call y rel IsCoordinator) (e : y.map (·.2) = some c') : ((·.2) <$> call) ⦃ x' => IsCoordinator x' c' ⦄ := by
    obtain ⟨⟨b, t⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨⟨a, s⟩, k, -, hs⟩ := spec_imp_exists (f b t e')
    rw [k]; exact spec_of_eq (map_pure ..) hs
  cases a with
  | choose a b => exact of (h1 a b) e
  | ask => exact of h2 e
  | request n m => exact of ((h8 m).1 n) e
  | batch m => exact of (h8 m).2.1 e
  | fail => cases e; exact h3
  | discard => cases e; exact h4
  | abandon => cases e; exact h5
  | begin ctx message => exact of (h7 ctx message) e
  | resume => exact of h6 e
  | round m => exact of (h8 m).2.2 e
  | fields n ahead counts => cases e; exact spec_of_eq rfl ⟨h.key, h.fixed, by rw [← h.books]; rfl, h.work, h.live⟩

theorem coordinatorRuns_of (F : CoordinatorFollows) (R : CoordinatorReturns) : CoordinatorRuns := by
  intro hw _ E L
  suffices ∀ k x c, Served k x c → k ≤ 2 ^ 40 → IsCoordinator x c ∧ c.Good E ∧ c.books.size ≤ 256 * k ∧ c.books.counts.top ≤ 256 * k by
    intro k x c s hk
    obtain ⟨h, g, n1, n2⟩ := this k x c s hk.le
    have ht := ((R E L).2 c g).1 (small_of (by omega) (by omega))
    exact ⟨h, ht, fun a fair => have ⟨c', e, _⟩ := ((R E L).2 c g).2 a fair; ⟨c', e, call_follows F hw h ht a e⟩⟩
  intro k x c s
  induction s with
  | @new _ _ t setup U a b _ _ hg e1 e2 =>
    intro _
    have := (F hw).1 _ _ t setup U a b hg
    rw [e1, e2] at this
    refine ⟨by simpa [SeedEngine.Matches] using this, (R E L).1 _ _ _ _ _ _ _ e2, ?_⟩
    unfold Yedoma.Coordinator.new at e2
    simp only at e2
    split_ifs at e2
    cases e2
    exact ⟨le_rfl, le_rfl⟩
  | call _ fair e1 e2 ih =>
    intro hk
    obtain ⟨h, g, n1, n2⟩ := ih (by omega)
    obtain ⟨c', e, g', m1, m2⟩ := ((R E L).2 _ g).2 _ fair
    cases e2.symm.trans e
    have := call_follows F hw h (((R E L).2 _ g).1 (small_of (by omega) (by omega))) _ e2
    rw [e1] at this
    exact ⟨by simpa using this, g', by omega, by omega⟩

theorem start_unsigned [Engine] {c c' : Yedoma.Coordinator} {closes σ} : Coordinator.start closes c ≠ some (.ok (.signed σ), c') := by
  intro e
  by_cases k : c.books.message = none ∨ c.live ≠ none
  · rw [start_idle k] at e; cases e
  simp only [not_or, not_not] at k
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 k.1
  rw [start_on hm k.2] at e
  split_ifs at e
  · cases e
  · simp only [Coordinator.launch, get_bind, reply_bind] at e
    obtain ⟨_ | ⟨s, P⟩, -, e⟩ := e
    · cases e
    · obtain ⟨_, -, e⟩ := reply_bind.1 e
      cases e

theorem signsValid : SignsValid := by
  intro _ c c' m σ e
  simp only [Coordinator.round, run_bind] at e
  obtain ⟨r, t, e, e'⟩ := e
  obtain rfl : r = .ok (.signed σ) := by cases r <;> cases e'; rfl
  simp only [Coordinator.take, get_bind] at e
  cases hl : c.live with
  | none => rw [hl] at e; cases e
  | some l =>
  rw [hl] at e
  refine ⟨l, rfl, fun ctx message d hd => ?_⟩
  dsimp only at e
  split_ifs at e
  · generalize macSums l.request (owned m.val) = o at e
    cases o <;> cases e
  obtain ⟨⟨_ | replies, relay⟩, -, e⟩ := reply_bind.1 e
  · cases e
  obtain ⟨⟨_ | P | _ | _, s⟩, -, e⟩ := reply_bind.1 e
  · cases e
  · obtain ⟨⟨_ | _, _⟩, -, e⟩ := reply_bind.1 e
    · cases e
    · cases (need_bind.1 e).2
  · exact (start_unsigned e).elim
  · simp only [Coordinator.finish, get_bind, reply_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_ | σ', hσ, ⟨⟩, -⟩ := e
    simp only [Coordinator.signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.filter_eq_some_iff, decide_eq_true_eq] at hσ
    obtain ⟨_, -, _, -, _, -, -, hv⟩ := hσ
    simp only [digests] at hd
    split_ifs at hd with k
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    rw [← hd.1, show ∀ b : Common.Bytes, bytes (tagOf (Fips204.real.h b 64)).val = Fips204.real.h b 64 from fun b =>
      (bytes_arr 64#usize _).trans (ofFn_fix 64 _ (Fips204.h_length ..))] at hv
    simp only [Fips204.verify, if_neg (not_lt.2 k), Fips204.verifyInternal]
    exact congrArg (some <$> ·) hv

end Refine.Yedoma.Proof
