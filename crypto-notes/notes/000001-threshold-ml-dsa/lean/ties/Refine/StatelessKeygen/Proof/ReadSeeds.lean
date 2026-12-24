import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Refine.StatelessKeygen.Proof.Read
import Refine.StatelessKeygen.Proof.Copies
/-! # The messages of part A, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

theorem make_val' {α : Type} (n : Usize) (l : List α) (h) : (Array.make n l h).val = l := by simp [Array.make]
variable (r : bytes.Reader) (i : Inside r)
include i

theorem read_sig_took : keygen.seeds.read_sig r ⦃ y r' =>
    Took r signature (fun a b => bytes a.val = b ∧ a.val.length = 3309) y r' ⦄ := by
  unfold keygen.seeds.read_sig signature
  rw [id_sig_len, ← bind_pure (take 3309)]
  refine took_try (take_took r 3309#usize i) fun s x r₁ h i₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
  exact took_ok h i₁
theorem read_ek_took : keygen.seeds.read_ek r ⦃ y r' =>
    Took r (take 1568) (fun a b => bytes a.val = b ∧ a.val.length = 1568) y r' ⦄ := by
  unfold keygen.seeds.read_ek
  rw [ek_len, ← bind_pure (take 1568)]
  refine took_try (take_took r 1568#usize i) fun s x r₁ h i₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
  exact took_ok h i₁
theorem read_party_took : keygen.seeds.read_party r ⦃ y r' => Took r party (fun a b => a.val = b ∧ a.val < 4) y r' ⦄ := by
  unfold keygen.seeds.read_party party
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  have := size8 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  split
  · rw [must_no (by scalar_tac)]; exact took_err i₁
  · rw [must_yes (by scalar_tac)]; exact took_ok ⟨this, by scalar_tac⟩ i₁
theorem read_signed_took : keygen.wire.read_signed r ⦃ y r' => Took r (both party signature)
    (fun a b => (a.1.val, bytes a.2.val) = b ∧ a.1.val < 4 ∧ a.2.val.length = 3309) y r' ⦄ := by
  unfold keygen.wire.read_signed both
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sig_took r₁ i₁) fun s _ r₂ ⟨e', h'⟩ i₂ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨by rw [← e, ← e'], h, h'⟩ i₂
theorem read_sigs_took : keygen.wire.read_sigs r ⦃ y r' =>
    Took r Sigs.read (fun a b => toSigs a = b ∧ (toSigs a).Fits) y r' ⦄ := by
  unfold keygen.wire.read_sigs Sigs.read upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ id r₁ _ i₁ rfl read_signed_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.wire.read_sigs_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, by simpa [toSigs] using h1, fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    simpa using h3 z hz⟩

omit i in
/-- A loop that fills the places of an array of four, but that of skip. -/
theorem places_loop {α : Type} (abs : α → Bytes) (n : ℕ) (filler : Bytes) (skip : Usize)
    (body : Span × bytes.Reader × Std.Array α 4#usize →
      Result (ControlFlow (Span × bytes.Reader × Std.Array α 4#usize) (Res (Std.Array α 4#usize) × bytes.Reader)))
    (f : bytes.Reader → Result (Res α × bytes.Reader)) (a : Std.Array α 4#usize) (i0 : Inside r)
    (ha : ∀ x ∈ a.val, abs x = filler)
    (hf : ∀ r, Inside r → f r ⦃ y r' => Took r (take n) (fun a b => abs a = b ∧ b.length = n) y r' ⦄)
    (hs : ∀ (i : Usize) it it' r a, i.val < 4 → nextOf it = ok (some i, it') → body (it, r, a) =
      if i != skip then (do
        let y ← f r
        match y.1 with
        | .Ok v => ok (cont (it', y.2, a.set i v))
        | .Err e => ok (done (core.result.Result.Err e, y.2))) else ok (cont (it', r, a)))
    (hd : ∀ it it' r a, nextOf it = ok (none, it') → body (it, r, a) = ok (done (.Ok a, r))) :
    loop body (⟨0#usize, 4#usize⟩, r, a) ⦃ y r' => Took r (places skip.val n filler)
      (fun a l => a.val.map abs = l ∧ ∀ k < 4, l[k]!.length = if k = skip.val then filler.length else n) y r' ⦄ := by
  refine read_loop body (·.1) _ (fun t l => t.2.val.map abs = l ++ List.replicate (4 - l.length) filler ∧
    ∀ k < l.length, l[k]!.length = if k = skip.val then filler.length else n) id _ 4#usize (r, a) i0 ⟨?_, by simp⟩ ?_ ?_
  · rw [List.nil_append, List.eq_replicate_iff]
    exact ⟨by simp, by simpa using ha⟩
  · rintro j it it' ⟨r, a⟩ l hj en i₁ hl ⟨h1, h2⟩
    have hj : j.val < 4 := hj
    have more (w : Bytes) (hw : w.length = if j.val = skip.val then filler.length else n) :
        ∀ k < (l ++ [w]).length, (l ++ [w])[k]!.length = if k = skip.val then filler.length else n := by
      intro k hk
      rcases Nat.lt_or_ge k l.length with c | c
      · simpa [List.getElem?_append_left c] using h2 k c
      · obtain rfl : k = j.val := by simp at hk; omega
        simpa [← hl] using hw
    have rep : List.replicate (4 - l.length) filler = filler :: List.replicate (4 - (l.length + 1)) filler := by
      rw [show 4 - l.length = 4 - (l.length + 1) + 1 by omega, List.replicate_succ]
    rw [hs _ _ _ _ _ hj en]
    split <;> rename_i c
    · have c : j.val ≠ skip.val := by simpa using c
      rw [if_neg c]
      refine spec_bind (hf r i₁) ?_
      rintro ⟨y, r'⟩ ⟨g1, g2, ⟨v, w, rfl, e, h, hw⟩ | ⟨rfl, e⟩⟩
      · refine (spec_ok _).2 (.inl ⟨(r', a.set j v), w, rfl, g1, g2, e, ?_, more w (by rw [if_neg c, hw])⟩)
        dsimp only at h1 ⊢
        rw [Array.set_val_eq, List.map_set, h1, rep, h, ← hl]; simp
      · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, g1, g2, e⟩)
    · have c : j.val = skip.val := by simpa using c
      rw [if_pos c]
      refine (spec_ok _).2 (.inl ⟨(r, a), filler, rfl, rfl, i₁, rfl, ?_, more _ (by rw [if_pos c])⟩)
      rw [h1, rep]; simp
  · rintro it it' ⟨r, a⟩ l en hl ⟨h1, h2⟩
    have hl : l.length = 4 := hl
    rw [hd _ _ _ _ en]
    exact (spec_ok _).2 ⟨_, _, rfl, rfl, by simpa [hl] using h1, hl ▸ h2⟩

theorem read_keys_took (j : Usize) : keygen.seeds.Hello.read_keys r j ⦃ y r' => Took r (places j.val 1568 [])
    (fun a l => owned a.val = l ∧ ∀ k < 4, l[k]!.length = if k = j.val then 0 else 1568) y r' ⦄ := by
  unfold keygen.seeds.Hello.read_keys keygen.seeds.Hello.read_keys_loop
  rw [parties_eq]
  refine places_loop r (bytes ·.val) 1568 [] j _ keygen.seeds.read_ek _ i (by
      intro x hx; rw [make_val'] at hx
      rw [List.eq_of_mem_replicate (n := 4) (a := alloc.vec.Vec.new U8) hx]; rfl)
    (fun r i => took_imp (read_ek_took r i) fun _ _ h => ⟨h.1, by rw [← h.1]; simpa using h.2⟩) ?_ ?_
  · intro k it it' r a hk en
    simp only [keygen.seeds.Hello.read_keys_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    split
    · congr 1; funext ⟨y, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
      simp [Array.index_mut_usize, Array.index_usize, Array.update, hk, massert]; rfl
    · rfl
  · intros; simp only [keygen.seeds.Hello.read_keys_loop.body, *, bind_tc_ok, uncurry_apply_pair]
theorem hello_read_took : keygen.seeds.Hello.read r ⦃ y r' =>
    Took r Hello.read (fun a b => toHello a = b ∧ (toHello a).Fits) y r' ⦄ := by
  unfold keygen.seeds.Hello.read Hello.read
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (byte_took r₁ i₁) fun d _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_keys_took r₂ i₂ p) fun k _ r₃ ⟨e, hk⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sig_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, hk, by simpa [toHello] using hs⟩ i₄
theorem item_read_took : keygen.seeds.Item.read r ⦃ y r' =>
    Took r Item.read (fun a b => toItem a = b ∧ (toItem a).Fits) y r' ⦄ := by
  unfold keygen.seeds.Item.read Item.read
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (view_took r₁ i₁) fun d _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ct_len]
  refine took_try (take_took r₂ 1568#usize i₂) fun k _ r₃ ⟨e, hk⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq, masked_cap]
  refine took_try (string_took r₃ 256#usize i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, by simpa [toItem] using hk, by simpa [toItem] using hs⟩ i₄
theorem read_table_took (j : Usize) : keygen.seeds.Header.read_table r j ⦃ y r' =>
    Took r (places j.val 64 (zeros 64)) (fun a l => strings a.val = l) y r' ⦄ := by
  unfold keygen.seeds.Header.read_table keygen.seeds.Header.read_table_loop
  rw [parties_eq]
  refine took_imp (places_loop r (fun x : Std.Array U8 64#usize => bytes x.val) 64 (zeros 64) j _ bytes.Reader.view _ i
    (by simp [zeros, bytes]; rfl) (fun r i => took_imp (view_took r i) fun _ _ h => ⟨h, by rw [← h]; simp⟩) ?_ ?_) fun _ _ h => h.1
  · intro k it it' r a hk en
    simp only [keygen.seeds.Header.read_table_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    split
    · congr 1; funext ⟨y, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
      simp [Array.update, hk]; rfl
    · rfl
  · intros; simp only [keygen.seeds.Header.read_table_loop.body, *, bind_tc_ok, uncurry_apply_pair]
theorem read_hashes_took : keygen.seeds.Header.read_hashes r ⦃ y r' =>
    Took r (upTo 3 (take 64)) (fun a b => strings a.val = b ∧ a.val.length ≤ 3) y r' ⦄ := by
  unfold keygen.seeds.Header.read_hashes upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 3 v (by simp; omega) _ _ id r₁ _ i₁ rfl
    (fun r i => took_imp (view_took r i) fun _ _ h => And.intro h trivial) ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.seeds.Header.read_hashes_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  exact ⟨(forall₂_abs h2).1, h1⟩
theorem header_read_took : keygen.seeds.Header.read r ⦃ y r' =>
    Took r Header.read (fun a b => toHeader a = b ∧ (toHeader a).Fits) y r' ⦄ := by
  unfold keygen.seeds.Header.read Header.read
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (byte_took r₁ i₁) fun d _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_table_took r₂ i₂ p) fun k _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_hashes_took r₃ i₃) fun l _ r₄ ⟨e, hl⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sig_took r₄ i₄) fun s _ r₅ ⟨e, hs⟩ i₅ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, by simpa [toHeader, strings] using hl, by simpa [toHeader] using hs⟩ i₅
theorem read_list_took : keygen.seeds.read_list r ⦃ y r' =>
    Took r Listed.read (fun a b => toList a = b ∧ (toList a).Fits) y r' ⦄ := by
  unfold keygen.seeds.read_list Listed.read upTo
  refine took_try (byte_took r i) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, parties_eq]
  refine took_imp (counted_took 4 v (by simp) _ _ id r₁ _ i₁ rfl header_read_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.seeds.read_list_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, by simpa [toList] using h1, by simpa [toList] using h3⟩
theorem dealing_read_took : keygen.seeds.Dealing.read r ⦃ y r' => Took r (both Header.read (upTo 3 Item.read))
    (fun a b => (toHeader a.header, a.items.val.map toItem) = b ∧ GoodReply (.Deal a)) y r' ⦄ := by
  unfold keygen.seeds.Dealing.read both upTo
  refine took_try (header_read_took r i) fun g _ r₀ ⟨e, hg⟩ i₀ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, reads_assoc]
  refine took_try (byte_took r₀ i₀) fun v n r₁ h i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, parties_eq, ← reads_assoc]
  refine took_map (counted_took 3 v (by simp; omega) _ _ (fun l => (⟨g, l⟩ : keygen.seeds.Dealing)) r₁ _ i₁ rfl
    item_read_took ?_ ?_) ?_
  iterate 2 focus
    intros
    simp only [keygen.seeds.Dealing.read_loop.body, pushing, *, bind_tc_ok, uncurry_apply_pair]
    all_goals first | rfl | (congr 1; funext ⟨y, _⟩; cases y <;>
      simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok])
  rintro _ l ⟨x, rfl, h1, h2⟩
  obtain ⟨rfl, h3⟩ := forall₂_abs h2
  exact ⟨rfl, hg, h1, h3⟩
theorem forward_read_took : keygen.seeds.Forward.read r ⦃ y r' =>
    Took r Forward.read (fun a b => toForward a = b ∧ (toForward a).Fits) y r' ⦄ := by
  unfold keygen.seeds.Forward.read Forward.read
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (view_took r₁ i₁) fun d _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (item_read_took r₂ i₂) fun k _ r₃ ⟨e, hk⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sig_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, hk, by simpa [toForward] using hs⟩ i₄
theorem certificate_read_took : keygen.seeds.Certificate.read r ⦃ y r' =>
    Took r Certificate.read (fun a b => toCertificate a = b ∧ (toCertificate a).Fits) y r' ⦄ := by
  unfold keygen.seeds.Certificate.read Certificate.read
  refine took_try (read_sigs_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, id_pk_len]
  refine took_try (take_took r₁ 1952#usize i₁) fun k _ r₃ ⟨e, hk⟩ i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
  refine took_try (read_sig_took r₃ i₃) fun s _ r₄ ⟨e, hs⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact took_ok ⟨rfl, h, by simpa [toCertificate] using hk, by simpa [toCertificate] using hs⟩ i₄
theorem complaint_read_took : keygen.seeds.Complaint.read r ⦃ y r' =>
    Took r Complaint.read (fun a b => toComplaint a = b ∧ GoodComplaint a) y r' ⦄ := by
  unfold keygen.seeds.Complaint.read Complaint.read
  refine took_try (read_party_took r i) fun p _ r₁ ⟨e, h⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine took_try (read_party_took r₁ i₁) fun a _ r₂ ⟨e, ha⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, reads_assoc]
  refine flag_try i₂ (fun r₃ i₃ => ?_) fun r₃ i₃ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    simp only [Bool.false_eq_true, if_false, reads_map, reads_assoc, reads_pure]
    refine took_try (header_read_took r₃ i₃) fun g _ r₄ ⟨e, hg⟩ i₄ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine took_try (item_read_took r₄ i₄) fun x _ r₅ ⟨e, hx⟩ i₅ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Array.to_slice_mut]
    refine took_try (take_took r₅ 64#usize i₅) fun s _ r₆ ⟨e, hs⟩ i₆ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨t, ht⟩
    refine Took.done ⟨?_, h, ha, hx, hg⟩ i₆
    simp only [toComplaint, Option.elim, Function.comp]
    rw [Array.from_slice_val _ _ (by rw [ht]; simpa using hs), ht]
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    simp only [if_true, reads_map, reads_assoc, reads_pure]
    refine took_try (read_sig_took r₃ i₃) fun g _ r₄ ⟨e, hg⟩ i₄ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine took_try (item_read_took r₄ i₄) fun x _ r₅ ⟨e, hx⟩ i₅ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Array.to_slice_mut]
    refine took_try (take_took r₅ 64#usize i₅) fun s _ r₆ ⟨e, hs⟩ i₆ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨t, ht⟩
    refine Took.done ⟨?_, h, ha, hx, hg⟩ i₆
    simp only [toComplaint, Option.elim]
    rw [Array.from_slice_val _ _ (by rw [ht]; simpa using hs), ht]

end Refine.StatelessKeygen
