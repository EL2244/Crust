import Rust.NunatakStatelessKeygen.Funs.KeygenWire
import Refine.StatelessKeygen.Proof.ReadFields
import Refine.StatelessKeygen.Proof.ReadSeeds
import Refine.StatelessKeygen.Proof.Constants
/-! # The fields of requests and replies, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)
open Refine.Nunatak (slice_read)

theorem twelve : 3#usize * 4#usize = ok 12#usize := ok_of _ (by step*)
theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
variable (r : bytes.Reader) (i : Inside r)
include i

theorem read_values_took (cap : Usize) (hc : cap.val ≤ 2 ^ 14) : keygen.wire.read_values r cap ⦃ y r' =>
    Took r (values cap.val) (fun a b => vals a.val = b ∧ GoodVector a) y r' ⦄ := by
  have big := usize_big
  unfold keygen.wire.read_values values
  refine took_try (number_took r i) fun v n r₁ h i₁ => ?_
  subst h
  have hv := size32 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  generalize UScalar.cast .Usize v = n at hv ⊢
  rw [← hv]
  split
  · rw [must_no (by scalar_tac)]; exact took_err i₁
  have hn : n.val ≤ 2 ^ 14 := by scalar_tac
  rw [must_yes (by scalar_tac), residues_eq]
  step as ⟨k, ek⟩
  rw [← ek]
  refine took_try (take_took r₁ k i₁) fun s x r₂ ⟨hx, hl⟩ i₂ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have key : keygen.wire.read_values_loop ⟨0#usize, n⟩ r₂ s (.with_capacity _ n) true ⦃ b a c f =>
      b = r₂.bytes ∧ a = r₂.at ∧ nats c.val = triples x n.val ∧ (f = true ↔ ∀ a ∈ triples x n.val, a < q) ⦄ := by
    unfold keygen.wire.read_values_loop
    refine index_loop _ (fun k z => nats z.1.val = triples x k ∧ (z.2 = true ↔ ∀ a ∈ triples x k, a < q)) _ _ _ _
      (by simp) (by simp [triples, nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro j it it' ⟨c, f⟩ hj en ⟨h1, h2⟩
      dsimp only at h1 h2
      have cl : c.val.length = j.val := by simpa [triples] using congrArg List.length h1
      simp only [keygen.wire.read_values_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨i1, e1⟩
      step with slice_read as ⟨x0, ex0⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step with slice_read as ⟨x1, ex1⟩
      step as ⟨i8, e8⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      step with slice_read as ⟨x2, ex2⟩
      step as ⟨i14, e14⟩
      have v : ((UScalar.cast .U32 x0 ||| i8) ||| i14).val = number ((x.drop (3 * j.val)).take 3) := by
        rw [or_three e8 e14, ← hx, three_at s.val _ (by omega), ex0, ex1, ex2, e1, e5, e4, e11, e10]
      generalize (UScalar.cast .U32 x0 ||| i8) ||| i14 = w at v
      have Q := ring_Q
      have e : (if f = true then ok (decide (w < mldsa.ring.Q)) else ok false : Result Bool) =
          ok (f && decide (w.val < q)) := by cases f <;> simp [Q]
      rw [e, bind_tc_ok]
      step as ⟨o, eo⟩
      refine ⟨_, rfl, by rw [triples_succ, ← h1, ← v, eo]; simp [nats], ?_⟩
      simp only [triples_succ, List.forall_mem_append, ← h2, List.forall_mem_singleton, ← v, Bool.and_eq_true,
        decide_eq_true_eq]
    · rintro it it' ⟨c, f⟩ en ⟨h1, h2⟩
      simp only [keygen.wire.read_values_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h1, h2⟩
  refine spec_bind key ?_
  rintro ⟨b, a, c, f⟩ ⟨rfl, rfl, h1, h2⟩
  simp only [uncurry_apply_pair]
  cases f
  · rw [must_no (by simpa using h2)]; exact took_err i₂
  · rw [must_yes (h2.1 rfl)]
    have cl : c.val.length = n.val := by simpa [triples] using congrArg List.length h1
    exact took_ok ⟨vals_eq h1, (low_iff h1).2 (h2.1 rfl), by omega⟩ i₂
theorem read_vector_took : keygen.wire.read_values r 16384#usize ⦃ y r' =>
    Took r values (fun a b => vals a.val = b ∧ GoodVector a) y r' ⦄ := read_values_took r i 16384#usize (by decide)
theorem read_replies_took : keygen.wire.read_replies r ⦃ y r' =>
    Took r (times values 4) (fun a b => vectors a.val = b ∧ GoodReplies a.val) y r' ⦄ := by
  have big := usize_big
  unfold keygen.wire.read_replies keygen.wire.read_replies_loop
  rw [times_eq]
  refine loop.spec_decr_nat (fun x => (4 - x.1.start.val).toNat) (fun x => x.1.end = 4#i32 ∧ x.1.start.val ≤ 4 ∧
    x.1.start.val = x.2.2.val.length ∧ x.2.1.bytes = r.bytes ∧ Inside x.2.1 ∧ (∀ v ∈ x.2.2.val, GoodVector v) ∧
    (List.range x.2.2.val.length).mapM (fun _ => values) (rest r) = some (vectors x.2.2.val, rest x.2.1)) _ _ _ ?_
    ⟨rfl, (by decide : (0 : ℤ) ≤ 4), rfl, rfl, i, by simp [alloc.vec.Vec.with_capacity], rfl⟩
  rintro ⟨it, r₁, o⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only at *
  unfold keygen.wire.read_replies_loop.body
  refine spec_bind (next_i32 it) ?_
  rintro ⟨n, it'⟩ ⟨g1, g2⟩
  rw [h1] at g1 g2
  split_ifs at g1 with c
  · obtain ⟨rfl, g1⟩ := g1
    have c : it.start.val < 4 := c
    simp only [uncurry_apply_pair, bind_tc_ok, values_cap_eq]
    refine spec_bind (read_vector_took r₁ h5) ?_
    rintro ⟨y, r₂⟩ ⟨k1, k2, ⟨v, w, rfl, e, rfl, h⟩ | ⟨rfl, e⟩⟩
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o', eo⟩
      refine ⟨g2, by omega, by simp [eo]; omega, k1.trans h4, k2, ?_, ?_, by omega⟩
      · rw [eo, List.forall_mem_append, List.forall_mem_singleton]; exact ⟨h6, h⟩
      · rw [eo, List.length_append, List.length_singleton, range_succ_mapM, bind_some h7, bind_some e]; simp [vectors]; rfl
    · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok, spec_ok]
      refine ⟨k1.trans h4, k2, .inr ⟨rfl, mapM_none _ (k := o.val.length + 1) (by omega) ?_⟩⟩
      rw [range_succ_mapM, bind_some h7, bind_none e]
  · subst g1
    have c : ¬ it.start.val < 4 := c
    have l : o.val.length = 4 := by omega
    simp only [uncurry_apply_pair, spec_ok]
    exact ⟨h4, h5, .inl ⟨o, _, rfl, l ▸ h7, rfl, l, h6⟩⟩
theorem read_tags_took : keygen.wire.read_tags r ⦃ y r' => Took r macs (fun a b => strings a.val = b) y r' ⦄ := by
  have e : macs = places (4#usize).val 32 (zeros 32) := by rw [macs, times_eq]; rfl
  unfold keygen.wire.read_tags keygen.wire.read_tags_loop
  rw [parties_eq, e]
  refine took_imp (places_loop r (fun x : Std.Array U8 32#usize => bytes x.val) 32 (zeros 32) 4#usize _ bytes.Reader.key _ i
    (by simp [zeros, bytes]; rfl) (fun r i => took_imp (key_took r i) fun _ _ h => ⟨h, by rw [← h]; simp⟩) ?_ ?_) fun _ _ h => h.1
  · intro k it it' r a hk en
    simp only [keygen.wire.read_tags_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [if_pos (by scalar_tac)]
    congr 1; funext ⟨y, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    simp [Array.update, hk]; rfl
  · intros; simp only [keygen.wire.read_tags_loop.body, *, bind_tc_ok, uncurry_apply_pair]
theorem read_points_took : keygen.wire.read_points r ⦃ y r' =>
    Took r (upTo 64 values) (fun a b => vectors a.val = b ∧ GoodPoints a.val) y r' ⦄ := by
  unfold keygen.wire.read_points upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, windows_cap_eq]
  refine took_imp (counted_took 64 v (by simp) _ _ id r₁ _ i₁ rfl read_vector_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_points_loop.body, values_cap_eq, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem given_read_took : keygen.wire.Given.read r ⦃ y r' =>
    Took r Given.read (fun a b => toGiven a = b ∧ (toGiven a).Fits) y r' ⦄ := by
  unfold keygen.wire.Given.read Given.read
  refine took_try (read_party_took r i) fun g _ r₁ ⟨e, hg⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_party_took r₁ i₁) fun p _ r₂ ⟨e, hp⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_party_took r₂ i₂) fun w _ r₃ ⟨e, hw⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine flag_try i₃ (fun r₄ i₄ => ?_) fun r₄ i₄ => ?_
  all_goals
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, given_cap_eq]
    refine took_try (string_took r₄ 131072#usize i₄) fun s _ r₅ ⟨e, hs⟩ i₅ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
    exact took_ok ⟨rfl, hg, hp, hw, by simpa [toGiven] using hs⟩ i₅
theorem read_given_took : keygen.wire.read_given r ⦃ y r' =>
    Took r (upTo 12 Given.read) (fun a b => a.val.map toGiven = b ∧ GoodGiven a.val) y r' ⦄ := by
  unfold keygen.wire.read_given upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq, twelve]
  refine took_imp (counted_took 12 v (by simp) _ _ id r₁ _ i₁ rfl given_read_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_given_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_optional_sig_took : keygen.wire.read_optional_sig r ⦃ y r' =>
    Took r (maybe signature) (fun a b => a.map (bytes ·.val) = b ∧ ∀ s ∈ a, s.val.length = 3309) y r' ⦄ := by
  unfold keygen.wire.read_optional_sig maybe
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact took_ok ⟨rfl, nofun⟩ i₁
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, reads_map]
  refine took_try (read_sig_took r₁ i₁) fun s _ r₂ ⟨e, hs⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, by simpa using hs⟩ i₂
theorem read_certificate_took : keygen.wire.read_certificate r ⦃ y r' =>
    Took r (maybe Certificate.read) (fun a b => a.map toCertificate = b ∧ ∀ s ∈ a, (toCertificate s).Fits) y r' ⦄ := by
  unfold keygen.wire.read_certificate maybe
  refine flag_try i (fun r₁ i₁ => ?_) fun r₁ i₁ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact took_ok ⟨rfl, nofun⟩ i₁
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_true, reads_map]
  refine took_try (certificate_read_took r₁ i₁) fun s _ r₂ ⟨e, hs⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, by simpa using hs⟩ i₂
theorem read_deal_took : keygen.wire.read_deal r ⦃ y r' => Took r (both Header.read Item.read)
    (fun a b => (toHeader a.1, toItem a.2) = b ∧ (toHeader a.1).Fits ∧ (toItem a.2).Fits) y r' ⦄ := by
  unfold keygen.wire.read_deal both
  refine took_try (header_read_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (item_read_took r₁ i₁) fun s _ r₂ ⟨e, h'⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, h'⟩ i₂
theorem read_pair_took : keygen.wire.read_pair r ⦃ y r' => Took r (both party party)
    (fun a b => (a.1.val, a.2.val) = b ∧ a.1.val < 4 ∧ a.2.val < 4) y r' ⦄ := by
  unfold keygen.wire.read_pair both
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_party_took r₁ i₁) fun s _ r₂ ⟨e, h'⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, h'⟩ i₂
theorem read_deals_took : keygen.wire.read_deals r ⦃ y r' =>
    Took r (upTo 6 (both Header.read Item.read)) (fun a b => toDeals a.val = b ∧ GoodDeals a.val) y r' ⦄ := by
  unfold keygen.wire.read_deals upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, deals_cap_eq]
  refine took_imp (counted_took 6 v (by simp) _ _ id r₁ _ i₁ rfl read_deal_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_deals_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_forwards_took : keygen.wire.read_forwards r ⦃ y r' =>
    Took r (upTo 4 Forward.read) (fun a b => a.val.map toForward = b ∧ GoodForwards a.val) y r' ⦄ := by
  unfold keygen.wire.read_forwards upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ id r₁ _ i₁ rfl forward_read_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_forwards_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_hellos_took : keygen.wire.read_hellos r ⦃ y r' =>
    Took r (upTo 4 Hello.read) (fun a b => a.val.map toHello = b ∧ GoodStep (.Hellos a)) y r' ⦄ := by
  unfold keygen.wire.read_hellos upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ id r₁ _ i₁ rfl hello_read_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_hellos_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_missing_took : keygen.wire.read_missing r ⦃ y r' =>
    Took r (upTo 12 (both party party)) (fun a b => toPairs a.val = b ∧ GoodReply (.Missing a)) y r' ⦄ := by
  unfold keygen.wire.read_missing upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq, twelve]
  refine took_imp (counted_took 12 v (by simp) _ _ id r₁ _ i₁ rfl read_pair_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_missing_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩
theorem read_provers_took : keygen.wire.read_provers r ⦃ y r' =>
    Took r (upTo 4 party) (fun a b => nats a.val = b ∧ GoodReply (.Complain a)) y r' ⦄ := by
  unfold keygen.wire.read_provers upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ id r₁ _ i₁ rfl read_party_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_provers_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, h1, h3⟩

end Refine.StatelessKeygen
