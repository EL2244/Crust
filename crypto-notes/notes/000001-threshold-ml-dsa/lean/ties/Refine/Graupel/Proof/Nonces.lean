import Refine.Graupel.Proof.Block
/-! # B3: the blocks of a batch, and the batch's identifier -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)

/-- Block j of the coin, as the model evaluates it. -/
def Setting.blockOf (coin : Digest) (j : ℕ) : C.E.Block :=
  C.E.eval C.p.table (C.O (.streams (C.O (.blockId coin (.ofNat 8 j)))))

theorem loop0_spec (coin : Str 64#usize) (n : Usize) (hn : n.val ≤ 8) :
    @party.CoinOpened.commit_nonces_loop0 C.X _ _ _ C.I ⟨0#usize, n⟩ C.table coin
      (alloc.vec.Vec.with_capacity C.Blk n) ⦃ r => r.1 = C.table ∧ r.2.val.length = n.val ∧
        ∀ j < n.val, ∃ b ∈ r.2.val[j]?, C.law.Holds b (C.blockOf (dig coin) j) 0 ⦄ := by
  have hbig := usize_big
  unfold party.CoinOpened.commit_nonces_loop0
  refine index_loop _ (fun k (bl : alloc.vec.Vec C.Blk) => bl.val.length = k ∧
      ∀ j < k, ∃ b ∈ bl.val[j]?, C.law.Holds b (C.blockOf (dig coin) j) 0) _ _ _ _ (by simp)
    ⟨by simp, fun j h => absurd h (by simp)⟩ ?_ ?_
  · rintro k it it' bl hk hnx ⟨hl, hh⟩
    simp only [party.CoinOpened.commit_nonces_loop0.body, hnx, bind_tc_ok]
    step with hash_block_id_spec C coin k (.ofNat 8 k.val) (by simp only [Fin.val_ofNat]; omega) as ⟨id, hid⟩
    step with public_vectors_spec C id as ⟨v, hv⟩
    step with C.law.evaluate (alloc.vec.Vec.deref v) (C.O (.streams (fixed 48 id.val))) (by rw [Rust.deref_val]; exact hv)
      as ⟨b, hb⟩
    apply spec_bind (alloc.vec.Vec.push_spec bl b (by show bl.val.length < Usize.max; omega))
    intro bl1 hbl1
    refine ⟨bl1, rfl, by rw [hbl1]; simp [hl], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨x, hx, hx'⟩ := hh j hj
      exact ⟨x, by rw [hbl1, List.getElem?_append_left (by omega)]; exact hx, hx'⟩
    · refine ⟨b, by rw [hbl1, ← hl, List.getElem?_concat_length]; rfl, ?_⟩
      have : Rust.fixed 48 id.val = C.O (.blockId (dig coin) (.ofNat 8 k.val)) := by
        rw [Rust.fixed, hid, fix_ofFn]
      rw [Setting.blockOf, ← this]; exact hb
  · rintro it it' bl hnx ⟨hl, hh⟩
    simp only [party.CoinOpened.commit_nonces_loop0.body, hnx, bind_tc_ok]
    exact ⟨_, rfl, rfl, hl, hh⟩

theorem batch_id_spec (sg : party.Signer) (session : Str 64#usize) (bl : Slice C.Blk) (coin : Digest) (n : ℕ)
    (hn : n ≤ 8) (hl : bl.val.length = n) (hh : ∀ j < n, ∃ b ∈ bl.val[j]?, C.law.Holds b (C.blockOf coin j) 0) :
    @party.Signer.batch_id C.X _ _ _ C.I sg C.table.engine session bl ⦃ out =>
      if ∀ j < n, C.E.passes (C.blockOf coin j) then ∃ d, out = .Ok d ∧
        dig d = C.F.hash (.blocks (dig session) ((List.range n).map fun j => C.F.hash (.block (C.blockOf coin j))))
      else out = .Err .NoiseTooLarge ⦄ := by
  have hbig := usize_big
  unfold party.Signer.batch_id party.Signer.batch_id_loop
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Str 64#usize) × Bool) => s.1.val.length = k ∧
      s.1.val.map dig = (List.range k).map (fun j => C.F.hash (.block (C.blockOf coin j))) ∧
      (s.2 = true ↔ ∀ j < k, C.E.passes (C.blockOf coin j)))
    (fun (s : alloc.vec.Vec (Str 64#usize) × Bool) => s.1.val.length = n ∧
      s.1.val.map dig = (List.range n).map (fun j => C.F.hash (.block (C.blockOf coin j))) ∧
      (s.2 = true ↔ ∀ j < n, C.E.passes (C.blockOf coin j))) _ _ _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_)
  · rintro ⟨ds, ps⟩ ⟨hdl, hdm, hps⟩
    simp only at hdl hdm hps
    simp only [Std.uncurry_apply_pair]
    by_cases hp : ∀ j < n, C.E.passes (C.blockOf coin j)
    · simp only [if_pos hp, hps.2 hp, if_true]
      step with hash_batch_spec C session (alloc.vec.Vec.deref ds) (by simp only [Slice.length, Rust.deref_val]; omega)
        as ⟨d, hd⟩
      exact ⟨d, rfl, by rw [hd, Rust.deref_val, hdm]⟩
    · have : ps = false := by
        cases ps
        · rfl
        · exact absurd (hps.1 rfl) hp
      simp only [if_neg hp, this]
      simp
  · rintro k it it' ⟨ds, ps⟩ hk hnx ⟨hdl, hdm, hps⟩
    simp only [Slice.len_val, hl] at hk
    simp only [party.Signer.batch_id_loop.body, hnx, bind_tc_ok]
    obtain ⟨b, hb, hbh⟩ := hh k hk
    have hbk : bl.val[k.val]'(by omega) = b := by rw [List.getElem?_eq_getElem (by omega)] at hb; simpa using hb
    have hix : Slice.index_usize bl k = .ok b := by
      obtain ⟨y, e, hy⟩ := spec_imp_exists (Slice.index_usize_spec bl k (by scalar_tac))
      rw [e, hy, hbk]
    dsimp only at hdl hdm hps
    simp only [Std.uncurry_apply_pair, hix, bind_tc_ok]
    have hpass : (if ps = true then (do
        let v ← C.I.bounds C.table.engine b
        gate.bounds_pass (alloc.vec.Vec.deref v)) else Result.ok false) ⦃ p =>
        (p = true ↔ ∀ j < k.val + 1, C.E.passes (C.blockOf coin j)) ⦄ := by
      split
      · rename_i h
        apply spec_bind (C.law.bounds b _ hbh); intro v hv
        refine spec_mono (bounds_pass_spec _) fun p hp => ?_
        rw [hp, Rust.deref_val, hv]
        exact ⟨fun a j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hps.1 h j) fun e => e ▸ a, fun a => a _ (by omega)⟩
      · rename_i h
        simp only [spec_ok, Bool.false_eq_true, false_iff]
        exact fun a => h (hps.2 fun j hj => a j (by omega))
    apply spec_bind hpass; intro p hp
    apply spec_bind (C.law.digest b _ hbh); intro d hd
    apply spec_bind (alloc.vec.Vec.push_spec ds d (by show ds.val.length < Usize.max; omega)); intro ds1 hds1
    simp only [spec_ok]
    refine ⟨(ds1, p), rfl, by simp [hds1, hdl], ?_, hp⟩
    show ds1.val.map dig = _
    rw [hds1, List.map_append, hdm, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hd]
  · rintro it it' s hnx hI
    simp only [party.Signer.batch_id_loop.body, hnx, bind_tc_ok]
    simp only [Slice.len_val, hl] at hI
    exact ⟨_, rfl, hI⟩

/-- The block of attempt a. -/
abbrev Setting.made (string : Seed) (S : Finset Party) (rid coin : Digest) (a : ℕ) : Kept C.E × Digest × Rounded :=
  C.commit string S rid (.ofNat 56 a) (C.blockOf coin (a / 7))

theorem range_seven {α : Type} (f : ℕ → List α) (j : ℕ) :
    (List.range (7 * (j + 1))).flatMap f = (List.range (7 * j)).flatMap f ++ (List.range 7).flatMap fun k => f (7 * j + k) := by
  rw [Nat.mul_succ, List.range_add, List.flatMap_append, List.flatMap_map]

theorem loop1_spec (sg : party.Signer) (t : Task) (string : Seed) (batch : Str 64#usize) (coin : Digest)
    (bl : alloc.vec.Vec C.Blk) (n m : Usize) (hsg : C.HoldsSigner sg t string) (hn : n.val ≤ 8) (hl : bl.val.length = n.val)
    (hh : ∀ j < n.val, ∃ b ∈ bl.val[j]?, C.law.Holds b (C.blockOf coin j) 0) :
    @party.CoinOpened.commit_nonces_loop1 C.X _ _ _ C.I ⟨0#usize, n⟩ C.table.engine sg.task.id sg.task.blocks
      sg.task.signers sg.key_id sg.place sg.party sg.key sg.table sg.share sg.pads sg.coin_key sg.fresh sg.key_file bl batch
      (alloc.vec.Vec.with_capacity _ m) ⟨alloc.vec.Vec.new U8, alloc.vec.Vec.new U8⟩ ⦃ r =>
      r.1.val.length = 7 * n.val ∧
      (∀ a < 7 * n.val, C.HoldsOwn r.1.val string (.ofNat 56 a) (C.made string t.signers (dig batch) coin a).1) ∧
      bytes r.2.commitments.val =
        (List.range (7 * n.val)).flatMap (fun a => List.ofFn (C.made string t.signers (dig batch) coin a).2.1) ∧
      bytes r.2.hidden.val = (List.range (7 * n.val)).flatMap
        (fun a => pack (2 ^ 14) (vals (C.made string t.signers (dig batch) coin a).2.2)) ⦄ := by
  unfold party.CoinOpened.commit_nonces_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec C.Blk × alloc.vec.Vec (party.Own C.Eng C.Blk C.Att) × party.Entries) =>
      s.1.val.length = n.val ∧ (∀ i, j ≤ i → s.1.val[i]? = bl.val[i]?) ∧ s.2.1.val.length = 7 * j ∧
      s.2.2.commitments.val.length = 64 * 7 * j ∧ s.2.2.hidden.val.length = 2688 * 7 * j ∧
      (∀ a < 7 * j, C.HoldsOwn s.2.1.val string (.ofNat 56 a) (C.made string t.signers (dig batch) coin a).1) ∧
      bytes s.2.2.commitments.val =
        (List.range (7 * j)).flatMap (fun a => List.ofFn (C.made string t.signers (dig batch) coin a).2.1) ∧
      bytes s.2.2.hidden.val = (List.range (7 * j)).flatMap
        (fun a => pack (2 ^ 14) (vals (C.made string t.signers (dig batch) coin a).2.2))) _ _ _ _ (by simp)
    ⟨hl, fun _ _ => rfl, rfl, rfl, rfl, fun a h => absurd h (by simp), rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨bs, o, e⟩ hj hnx ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨b, hb, hbh⟩ := hh j hj
    rw [← h2 j le_rfl, List.getElem?_eq_getElem (by omega)] at hb
    simp only [party.CoinOpened.commit_nonces_loop1.body, hnx, bind_tc_ok, Std.uncurry_apply_pair,
      alloc.vec.Vec.index_mut_slice_index]
    apply spec_bind (alloc.vec.Vec.index_mut_usize_spec bs j (by show j.val < bs.val.length; omega))
    rintro ⟨b', back⟩ ⟨hb', hback⟩
    obtain rfl : b' = b := hb'.trans (by simpa using hb)
    simp only [Std.uncurry_apply_pair]
    apply spec_bind (convert_block_spec C sg t string batch b' _ o e j.val hsg hbh (by omega) h3 h4.le h5.le)
    rintro ⟨b2, o1, e1⟩ ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [Std.uncurry_apply_pair, spec_ok]
    have hk : ∀ k < 7, C.made string t.signers (dig batch) coin (7 * j.val + k) =
        C.commit string t.signers (dig batch) (attemptOf j.val k) (C.blockOf coin j.val) := fun k hk => by
      rw [Setting.made, show (7 * j.val + k) / 7 = j.val by omega]
    refine ⟨(back b2, o1, e1), rfl, by simp [hback, h1], fun i hi => ?_, g1, ?_, ?_, fun a ha => ?_, ?_, ?_⟩
    · show (back b2).val[i]? = _
      rw [hback, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]; exact h2 i (by omega)
    · show e1.commitments.val.length = _
      rw [← bytes_length, g4, List.length_append, bytes_length, commitsOf_length, h4]; ring
    · show e1.hidden.val.length = _
      rw [← bytes_length, g5, List.length_append, bytes_length, hiddenOf_length, h5]; ring
    · by_cases hlt : a < 7 * j.val
      · obtain ⟨y, hy, hy'⟩ := h6 a hlt
        refine ⟨y, ?_, hy'⟩
        have ha' : (Fin.ofNat 56 a).val = a := Nat.mod_eq_of_lt (by omega)
        show y ∈ o1.val[(Fin.ofNat 56 a).val]?
        rw [ha', g2 a hlt, ← ha']; exact hy
      · obtain ⟨k, rfl⟩ : ∃ k, a = 7 * j.val + k := ⟨a - 7 * j.val, by omega⟩
        rw [hk k (by omega)]; exact g3 k (by omega)
    · show bytes e1.commitments.val = _
      rw [g4, h7, range_seven, Setting.commitsOf]
      exact congrArg _ (List.flatMap_congr fun k h => by rw [hk k (List.mem_range.1 h)])
    · show bytes e1.hidden.val = _
      rw [g5, h8, range_seven, Setting.hiddenOf]
      exact congrArg _ (List.flatMap_congr fun k h => by rw [hk k (List.mem_range.1 h)])
  · rintro it it' ⟨bs, o, e⟩ hnx ⟨-, -, h3, -, -, h6, h7, h8⟩
    simp only [party.CoinOpened.commit_nonces_loop1.body, hnx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h3, h6, h7, h8⟩
end Refine.Graupel
