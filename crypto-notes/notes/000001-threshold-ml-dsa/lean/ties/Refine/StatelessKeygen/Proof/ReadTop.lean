import Rust.NunatakStatelessKeygen.Funs.KeygenPublished
import Refine.StatelessKeygen.Proof.ReadRequest
/-! # Replies, the delivery and the published key, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

theorem reply_decode_spec (x : Slice U8) : keygen.wire.Reply.decode x ⦃ y =>
    Ended ⟨x, 0#usize⟩ Reply.read (fun a b => toReply a = b ∧ GoodReply a) y ⦄ := by
  unfold keygen.wire.Reply.decode Reply.read
  rw [new_eq, bind_tc_ok]
  refine ended_try (byte_took _ (inside_new x)) fun v _ r₁ e i₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · simp only [reads_map]
    refine ended_try (hello_read_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · refine ended_as (both_bind _ _ fun y => pure (Reply.deal y.1 y.2))
      (ended_try (dealing_read_took r₁ i₁) fun a _ s ⟨e, h⟩ j => ?_)
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j
  · simp only [reads_map]
    refine ended_try (read_sig_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_points_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · simp only [reads_map]
    refine ended_try (complaint_read_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [reads_map]
    refine ended_try (read_missing_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [reads_map]
    refine ended_try (forward_read_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [reads_map]
    refine ended_try (read_optional_sig_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_points_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · simp only [reads_map]
    refine ended_try (proof_read_took r₁ _ (by rw [levels_cap_eq]; rfl) i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_tags_took s0 j0) fun b _ s1 e j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j1
  · simp only [reads_map]
    refine ended_try (read_provers_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [reads_map]
    refine ended_try (read_sig_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [bind_tc_ok, reads_map, values_cap_eq]
    refine ended_try (read_vector_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_tags_took s0 j0) fun b _ s1 e j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j1
  · simp only [bind_tc_ok, reads_map, values_cap_eq]
    refine ended_try (read_vector_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_tags_took s0 j0) fun b _ s1 e j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j1
  · simp only [reads_map]
    refine ended_try (read_sig_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_given_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g⟩ j1
  · simp only [reads_map]
    refine ended_try (given_read_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h⟩ j0
  · simp only [reads_map]
    refine ended_try (read_mark_took r₁ i₁) fun a _ s0 ⟨e, h⟩ j0 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_shown_list_took s0 j0) fun b _ s1 ⟨e, g⟩ j1 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine ended_try (read_last_took s1 j1) fun c _ s2 ⟨e, f⟩ j2 => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact ended_done ⟨rfl, h, g, f⟩ j2
  · obtain ⟨n, hn⟩ := over_fourteen v fun n hn e => by interval_cases n <;> contradiction
    rw [hn]
    exact ended_err
theorem reply_decode_named_spec (x : Slice U8) : keygen.wire.Reply.decode_named x ⦃ r =>
    Gives r (orRefused ((both (take 64) Reply.read).all (bytes x.val))) fun a b =>
      (bytes a.1.val, toReply a.2) = b ∧ GoodReply a.2 ⦄ := by
  unfold keygen.wire.Reply.decode_named
  rw [all_both]
  dsimp only
  split
  · rw [if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  have c : 64 ≤ x.val.length := by scalar_tac
  rw [if_pos (by simpa using c)]
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, e1⟩
  have l1 : s1.val.length = 64 := by rw [e1]; simp; omega
  step as ⟨s2, e2⟩
  step as ⟨s3, e3⟩
  refine spec_bind (reply_decode_spec s3) fun y g => ?_
  rw [Ended, rest_new, e3, bytes_drop] at g
  have ea : bytes (back s2).val = (bytes x.val).take 64 := by
    rw [hback, Array.from_slice_val _ _ (by rw [e2]; simpa using l1), e2, e1, ← bytes_take]; simp [List.slice]
  have := gives_map (rel' := fun a b => (bytes a.1.val, toReply a.2) = b ∧ GoodReply a.2) (back s2, ·)
    ((bytes x.val).take 64, ·) g fun _ _ h => ⟨by rw [← h.1, ← ea], h.2⟩
  cases y <;> simpa only [branch_ok, branch_err, try_err, bind_tc_ok, spec_ok] using this
theorem delivery_decode_spec (x : Slice U8) : keygen.wire.Delivery.decode x ⦃ r =>
    Gives r (orRefused (Delivery.read.all (unstamped (bytes x.val)))) fun a b =>
      toDelivery a = b ∧ (toSigs a.finals).Fits ∧ GoodGiven a.given.val ⦄ := by
  unfold keygen.wire.Delivery.decode Delivery.read
  refine spec_bind (unstamped_spec x) fun s e => ?_
  rw [← e]
  clear e x
  rename' s => x
  rw [new_eq, bind_tc_ok]
  refine ended_try (read_sigs_took _ (inside_new x)) fun s _ r₁ ⟨e, hs⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine ended_try (read_given_took r₁ i₁) fun g _ r₂ ⟨e, hg⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, flag_bind]
  refine ended_try (byte_took r₂ i₂) fun v _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · rw [must_yes (by decide)]; exact ended_done ⟨rfl, hs, hg⟩ i₃
  · rw [must_yes (by decide)]; exact ended_done ⟨rfl, hs, hg⟩ i₃
  · rename_i h0 h1
    have h0 : v ≠ 0#u8 := h0
    have h1 : v ≠ 1#u8 := h1
    rw [must_no (by scalar_tac)]; exact ended_err
theorem published_decode_spec (x : Slice U8) : keygen.published.Published.decode x ⦃ r =>
    Gives r (orRefused (Published.read.all (bytes x.val))) fun a b =>
      toPublished a = b ∧ GoodVector a.t ∧ b.finals.Fits ⦄ := by
  have c : params.COMMIT_LEN = 1536#usize := by unfold params.COMMIT_LEN; rfl
  unfold keygen.published.Published.decode Published.read
  rw [new_eq, bind_tc_ok]
  refine ended_try (view_took _ (inside_new x)) fun a _ r₁ e i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine ended_try (key_took r₁ i₁) fun b _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, c]
  refine ended_try (read_values_took r₂ i₂ 1536#usize (by decide)) fun t _ r₃ ⟨e, ht⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine ended_try (read_sigs_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact ended_done ⟨rfl, ht, hs⟩ i₄

end Refine.StatelessKeygen
