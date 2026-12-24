import Refine.StatelessKeygen.Proof.ReadWire
/-! # The longer fields of requests and of the reply Marks -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

variable (r : bytes.Reader) (i : Inside r)
include i

theorem read_list_request_took : keygen.wire.read_list_request r ⦃ y r' => Took r listFields
    (fun a b => ∃ L d f w, a = .List L d f w ∧ (toList L, toDeals d.val, f.val.map toForward, w.val.map toWindow) = b ∧
      GoodStep a) y r' ⦄ := by
  unfold keygen.wire.read_list_request listFields both
  simp only [reads_assoc, reads_pure]
  refine took_try (read_list_took r i) fun L _ r₁ ⟨e, hL⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_deals_took r₁ i₁) fun d _ r₂ ⟨e, hd⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_forwards_took r₂ i₂) fun f _ r₃ ⟨e, hf⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_windows_took r₃ _ (by rw [windows_cap_eq]; rfl) i₃) fun w _ r₄ ⟨e, hw⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨L, d, f, w, rfl, rfl, hL, hd, hf, hw⟩ i₄
theorem read_repair_took : keygen.wire.read_repair r ⦃ y r' => Took r (do
      let (L, d, f, w) ← listFields; must (w = [])
      let r ← replies; let s ← Sigs.read; let c ← Sigs.read; pure (Step.repair L d f r s c))
    (fun a b => toStep a = b ∧ GoodStep a) y r' ⦄ := by
  unfold keygen.wire.read_repair
  refine took_try (read_list_request_took r i) fun a _ r₁ ⟨L, d, f, w, e, e', g⟩ i₁ => ?_
  subst e e'; obtain ⟨hL, hd, hf, hw⟩ := g; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  by_cases c : w.val = []
  · rw [must_yes (by simp [c]), replies, reads_assoc]
    refine took_try (byte_took r₁ i₁) fun v _ r₂ e i₂ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, reads_assoc]
    have := size8 v
    step as ⟨b, eb⟩
    rw [if_pos (by simp [eb, c])]
    split
    · rw [must_no (by scalar_tac)]; exact took_err i₂
    rw [must_yes (by scalar_tac)]
    refine took_try (read_replies_took r₂ i₂) fun x _ r₃ ⟨e, hx⟩ i₃ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine took_try (read_sigs_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine took_try (read_sigs_took r₄ i₄) fun t _ r₅ ⟨e, ht⟩ i₅ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact took_ok ⟨rfl, hL, hd, hf, hx, hs, ht⟩ i₅
  · rw [must_no (by simpa using c)]
    refine spec_bind (byte_took r₁ i₁) ?_
    rintro ⟨y, r₂⟩ ⟨g1, g2, ⟨v, _, rfl, -⟩ | ⟨rfl, -⟩⟩
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨b, eb⟩
      rw [if_neg (by simp [eb, c])]
      exact (spec_ok _).2 ⟨g1, g2, .inr ⟨rfl, rfl⟩⟩
    · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 ⟨g1, g2, .inr ⟨rfl, rfl⟩⟩
theorem read_shown_took : keygen.wire.read_shown r ⦃ y r' =>
    Took r (both party (both Proof.read (both (take 32) (maybe signature))))
      (fun a b => toShown a = b ∧ a.1.val < 4 ∧ GoodProof a.2.1 ∧ ∀ s ∈ a.2.2.2, s.val.length = 3309) y r' ⦄ := by
  unfold keygen.wire.read_shown both
  simp only [reads_assoc, reads_pure]
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, hp⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (proof_read_took r₁ _ (by rw [levels_cap_eq]; rfl) i₁) fun x _ r₂ ⟨e, hx⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (key_took r₂ i₂) fun t _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_optional_sig_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, hp, hx, hs⟩ i₄
theorem decode_ends_took : keygen.wire.decode_ends r ⦃ y r' =>
    Took r (upTo 4 (both party (both Proof.read (both (take 32) (maybe signature)))))
      (fun a b => toStep a = .ends b ∧ GoodStep a) y r' ⦄ := by
  unfold keygen.wire.decode_ends upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ .Ends r₁ _ i₁ rfl read_shown_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.decode_ends_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_ends_took : keygen.wire.read_ends r ⦃ y r' => Took r (both party (both values (take 32)))
    (fun a b => toEnds a = b ∧ a.1.val < 4 ∧ GoodVector a.2.1) y r' ⦄ := by
  unfold keygen.wire.read_ends both
  simp only [reads_assoc, reads_pure]
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, hp⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, values_cap_eq]
  refine took_try (read_vector_took r₁ i₁) fun x _ r₂ ⟨e, hx⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (key_took r₂ i₂) fun t _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, hp, hx⟩ i₃
theorem read_cubes_took : keygen.wire.read_cubes r ⦃ y r' => Took r
    (do let c ← Sigs.read; let e ← upTo 4 (both party (both values (take 32))); pure (Step.cubes c e))
    (fun a b => toStep a = b ∧ GoodStep a) y r' ⦄ := by
  unfold keygen.wire.read_cubes upTo
  refine took_try (read_sigs_took r i) fun g _ r₀ ⟨e, hg⟩ i₀ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, reads_assoc]
  refine took_try (byte_took r₀ i₀) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, parties_eq, ← reads_assoc]
  refine took_map (counted_took 4 v (by simp) _ _ (.Cubes g) r₁ _ i₁ rfl read_ends_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_cubes_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, hg, h1, h3⟩
theorem decode_opening_took : keygen.wire.decode_opening r ⦃ y r' => Took r (both (both party values) macs)
    (fun a b => ((a.1.1.val, vals a.1.2.val), strings a.2.val) = b ∧ a.1.1.val < 4 ∧ GoodVector a.1.2) y r' ⦄ := by
  unfold keygen.wire.decode_opening both
  simp only [reads_assoc, reads_pure]
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, hp⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, values_cap_eq]
  refine took_try (read_vector_took r₁ i₁) fun x _ r₂ ⟨e, hx⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_tags_took r₂ i₂) fun t _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, hp, hx⟩ i₃
theorem read_mark_took : keygen.wire.read_mark r ⦃ y r' => Took r (maybe (both Listed.read Certificate.read))
    (fun a b => a.map (fun x => (toList x.1, toCertificate x.2)) = b ∧
      ∀ x ∈ a, (toList x.1).Fits ∧ (toCertificate x.2).Fits) y r' ⦄ := by
  unfold keygen.wire.read_mark maybe both
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact took_ok ⟨rfl, nofun⟩ i₁
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, reads_map, reads_assoc, reads_pure]
  refine took_try (read_list_took r₁ i₁) fun L _ r₂ ⟨e, hL⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (certificate_read_took r₂ i₂) fun s _ r₃ ⟨e, hs⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, by rintro _ ⟨⟩; exact ⟨hL, hs⟩⟩ i₃
theorem read_shown_list_took : keygen.wire.read_shown_list r ⦃ y r' => Took r (maybe (both Listed.read Sigs.read))
    (fun a b => a.map (fun x => (toList x.1, toSigs x.2)) = b ∧ ∀ x ∈ a, (toList x.1).Fits ∧ (toSigs x.2).Fits) y r' ⦄ := by
  unfold keygen.wire.read_shown_list maybe both
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact took_ok ⟨rfl, nofun⟩ i₁
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, reads_map, reads_assoc, reads_pure]
  refine took_try (read_list_took r₁ i₁) fun L _ r₂ ⟨e, hL⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sigs_took r₂ i₂) fun s _ r₃ ⟨e, hs⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, by rintro _ ⟨⟩; exact ⟨hL, hs⟩⟩ i₃
theorem read_last_took : keygen.wire.read_last r ⦃ y r' => Took r (maybe (both Listed.read (both replies Sigs.read)))
    (fun a b => a.map (fun x => (toList x.1, vectors x.2.1.val, toSigs x.2.2)) = b ∧
      ∀ x ∈ a, (toList x.1).Fits ∧ GoodReplies x.2.1.val ∧ (toSigs x.2.2).Fits) y r' ⦄ := by
  unfold keygen.wire.read_last maybe both replies
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, Bool.false_eq_true, if_false]
    exact took_ok ⟨rfl, nofun⟩ i₁
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, if_true, reads_map, reads_assoc, reads_pure]
  refine took_try (read_list_took r₁ i₁) fun L _ r₂ ⟨e, hL⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (byte_took r₂ i₂) fun v _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have := size8 v
  split
  · rw [must_no (by scalar_tac)]; exact took_err i₃
  rw [must_yes (by scalar_tac)]
  refine took_try (read_replies_took r₃ i₃) fun x _ r₄ ⟨e, hx⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sigs_took r₄ i₄) fun s _ r₅ ⟨e, hs⟩ i₅ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, by rintro _ ⟨⟩; exact ⟨hL, hx, hs⟩⟩ i₅

end Refine.StatelessKeygen
