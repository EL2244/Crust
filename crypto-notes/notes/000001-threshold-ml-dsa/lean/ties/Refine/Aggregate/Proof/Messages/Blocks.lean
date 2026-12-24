import Refine.Aggregate.Proof.Messages.Listed
import Refine.Aggregate.Proof.Messages.Row
open Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math aggregate_verify.messages

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Finset
open Aggregate.Iop.Fields (E4)

def KnownOk (k : Array (Option (field.E 4#usize)) 208#usize) (r : ℕ → E4) : Prop :=
  ∀ len < 208, ∀ e ∈ k.val[len]!, toE4 e = padAt (rowWords r) (rowBits r) len

def TablesOk (ts : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) (r : ℕ → E4) : Prop :=
  ts.val.length = 26 ∧ ∀ i < 26, ∀ t ∈ ts.val[i]!, TableOk t r i

structure PartOk (sp : ℕ) (l : MessageList) (low high : List (field.E 4#usize)) : Prop where
  listed : MessageListOk l
  varied : l.starts.val ≠ []
  low : low.length = 64
  spare : sp ≤ 64
  high : blkCount sp l.count.val ≤ high.length

theorem vderef {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem shl_low : (1#usize <<< messages.LOW : Result Usize) ⦃ n => n.val = 64 ⦄ := by
  unfold messages.LOW
  have hn : 6 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, h⟩
  rw [h]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem shl_of (b : Usize) (hb : b.val < 2 ^ 20) : (b <<< messages.LOW : Result Usize) ⦃ n => n.val = 64 * b.val ⦄ := by
  unfold messages.LOW
  have hn : 6 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, h⟩
  rw [h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [Nat.mul_comm]

theorem first_block_spec (spare : Usize) : messages.first_block spare ⦃ n => n.val = spare.val / 64 ⦄ := by
  unfold messages.first_block messages.LOW
  have hn : 6 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, h⟩
  rw [h, Nat.shiftRight_eq_div_pow]

theorem PartOk.starts {sp : ℕ} {l : MessageList} {low high : List (field.E 4#usize)} (h : PartOk sp l low high) :
    l.starts.val.length = l.count.val ∧ 0 < l.count.val ∧ l.count.val < 2 ^ 16 := by
  have h1 := h.listed.fits.1
  rw [listOf_length] at h1
  rcases h.listed.starts with c | c
  · exact absurd (List.map_eq_nil_iff.1 c) h.varied
  · have c' : l.starts.val.length = l.count.val := by simpa [packedOf] using c
    exact ⟨c', c' ▸ List.length_pos_iff.2 h.varied, h1⟩

theorem blocks_spec (spare : Usize) (l : MessageList) (low : List (field.E 4#usize))
    (high : Slice (field.E 4#usize)) (hl : PartOk spare.val l low high.val) :
    messages.blocks spare l high ⦃ n => n.val = blkCount spare.val l.count.val ⦄ := by
  obtain ⟨h1, h2, h3⟩ := hl.starts
  have h4 := hl.high
  have h5 := hl.spare
  have e1 : (alloc.vec.Vec.len l.starts).val = l.count.val := by rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length, h1]
  unfold messages.blocks
  step as ⟨a, ha⟩
  step with shl_low as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [ha, hc, e1] at hd
  step with Field.min_usize_spec as ⟨f, hf⟩
  unfold blkCount at h4 ⊢
  scalar_tac

def Runs (l : MessageList) (block : List Usize) (a : ℕ) : Prop :=
  ∀ r, (h : r < block.length) → RunAt (packedOf l).code block[r].val ((messagesOf l).getD (a + r) []) ∧
    ((messagesOf l).getD (a + r) []).length ≤ 207

theorem block_of_spec (spare : Usize) (l : MessageList) (low high : List (field.E 4#usize)) (b : Usize)
    (hl : PartOk spare.val l low high) (hb : b.val < blkCount spare.val l.count.val) : messages.block_of spare l b
    ⦃ (s, f) => f.val = blkFrom spare.val b.val ∧ s.length = blkLen spare.val l.count.val b.val ∧
      Runs l s.val (blkStart spare.val b.val) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := hl.starts
  have h5 := hl.spare
  unfold blkCount at hb
  have hb' : b.val < 2 ^ 20 := by omega
  unfold messages.block_of
  step with shl_of b hb' as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  generalize hfr : core.num.Usize.saturating_sub spare i = fr
  have efr : fr.val = spare.val - 64 * b.val := by rw [← hfr, Table.saturating_sub_val, hi]
  step with shl_of b hb' as ⟨i1, hi1⟩
  have c1 : i1.val + fr.val ≤ Usize.max := by rw [hi1, efr]; scalar_tac
  step as ⟨i2, hi2⟩
  have c2 : spare.val ≤ i2.val := by rw [hi2, hi1, efr]; omega
  step as ⟨first, hf⟩
  have ef : first.val = blkStart spare.val b.val := by unfold blkStart blkFrom; omega
  step with shl_low as ⟨i3, hi3⟩
  have k : blkStart spare.val b.val ≤ l.count.val ∧ blkFrom spare.val b.val ≤ 64 ∧
      min (blkStart spare.val b.val + 64 - blkFrom spare.val b.val) l.count.val =
        blkStart spare.val b.val + blkLen spare.val l.count.val b.val := by
    unfold blkLen blkStart blkFrom
    omega
  obtain ⟨k1, k2, k3⟩ := k
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with Field.min_usize_spec as ⟨i7, hi7⟩
  have e7 : i7.val = blkStart spare.val b.val + blkLen spare.val l.count.val b.val := by
    rw [hi7, hi5, hi4, ef, efr, hi3, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h1, ← k3]
    rfl
  step as ⟨s, hs, hs'⟩
  have hlen : s.length = blkLen spare.val l.count.val b.val := by omega
  refine ⟨efr, hlen, fun r hr => ?_⟩
  have hr' : r < blkLen spare.val l.count.val b.val := hlen ▸ hr
  have := hl.listed.at (i := blkStart spare.val b.val + r) (by omega)
  have e : (packedOf l).starts.getD (blkStart spare.val b.val + r) 0 = s.val[r].val := by
    have : blkStart spare.val b.val + r < l.starts.val.length := by omega
    simp only [packedOf, nats, hs, List.slice, ef, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map]
  rwa [e] at this

theorem run_zero_of {sp : ℕ} {l : MessageList} {low high : List (field.E 4#usize)} (h : PartOk sp l low high) :
    RunAt (packedOf l).code (0#usize).val ((messagesOf l).getD 0 []) ∧ ((messagesOf l).getD 0 []).length ≤ 207 :=
  ⟨PackedList.Ok.run_zero h.listed (by rw [listOf_length]; exact h.starts.2.1), (h.listed.at h.starts.2.1).2⟩

theorem dot_block (a low s : List (field.E 4#usize)) (f n : ℕ) (col : ℕ → E4) (ha : a.length = n)
    (hc : ∀ r < n, pt4 a r = col r) (hs : s = List.slice f (f + n) low) (hn : f + n ≤ low.length) :
    Field.dotL (a.map toE4) (s.map toE4) = ∑ r ∈ range n, col r * pt4 low (f + r) := by
  have : s.length = n := by rw [hs]; simp [List.slice, show n ≤ low.length - f by omega]
  rw [Field.dotL_eq, List.length_map, List.length_map, ha, this, min_self]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  show pt4 a r * pt4 s r = _
  rw [hc r hr, hs, List.slice, pt4_take _ _ _ (by omega), pt4_drop]

theorem pt_snoc {α : Type} (f : α → E4) (l : List α) (e : α) (j : ℕ) :
    pt ((l ++ [e]).map f) j = if j = l.length then f e else pt (l.map f) j := by
  rcases lt_trichotomy j l.length with c | c | c
  · simp [pt, List.getElem?_append_left, c, c.ne]
  · simp [pt, c]
  · rw [if_neg c.ne', pt, pt, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem pad_at_spec (x : messages.Row) (k : Array (Option (field.E 4#usize)) 208#usize)
    (l : MessageList) (s : Usize) (r : ℕ → E4) (M : List (Fin 256)) (h : RowOk x r) (hk : KnownOk k r)
    (hs : RunAt (packedOf l).code s.val M) (hM : M.length ≤ 207) : messages.pad_at x k l s
    ⦃ (e, k') => toE4 e = padAt (rowWords r) (rowBits r) M.length ∧ KnownOk k' r ⦄ := by
  unfold messages.pad_at
  step with run_spec l s M hs hM as ⟨len, body, h1, h2⟩
  step as ⟨o, ho⟩
  have hl : len.val < 208 := by omega
  split
  · simp only [lift, bind_tc_ok]
    step with padded_spec len (Std.Array.empty U64).to_slice (by omega) (by simp [Std.Array.empty]) as ⟨a, ha⟩
    step with row_at_spec x a r h as ⟨y, hy⟩
    have hy' : toE4 y = padAt (rowWords r) (rowBits r) len.val := by
      rw [hy]
      refine rowAt_congr (fun _ _ => rfl) (fun _ _ => rfl) fun i hi => ?_
      rw [ha i hi]
      simp [Std.Array.empty, bvs]
    step as ⟨k1, hk1⟩
    refine ⟨h1 ▸ hy', fun j hj e he => ?_⟩
    by_cases c : j = len.val
    · subst c
      have : k1.val[len.val]! = some y := by rw [hk1]; simp_lists
      rw [this] at he
      cases he
      exact hy'
    · have : k1.val[j]! = k.val[j]! := by rw [hk1]; simp_lists
      exact hk j hj e (this ▸ he)
  · rename_i y
    refine (spec_ok _).2 ⟨h1 ▸ hk len.val hl y ?_, hk⟩
    rw [getElem!_pos k.val len.val (by simpa using hl), ← ho]
    rfl

theorem pad_columns_spec (x : messages.Row) (k : Array (Option (field.E 4#usize)) 208#usize)
    (l : MessageList) (block : Slice Usize) (first : field.E 4#usize) (r : ℕ → E4) (a : ℕ)
    (h : RowOk x r) (hk : KnownOk k r) (hb : Runs l block.val a)
    (hf : toE4 first = padAt (rowWords r) (rowBits r) ((messagesOf l).getD 0 []).length) :
    messages.pad_columns x k l block first ⦃ (c, k') => c.val.length = block.length ∧
      (∀ j < block.length, pt4 c.val j = padCol (rowWords r) (rowBits r) (messagesOf l) (a + j)) ∧ KnownOk k' r ⦄ := by
  unfold messages.pad_columns messages.pad_columns_loop
  refine Field.range_loop _ block.length
    (fun n (y : Array (Option (field.E 4#usize)) 208#usize × alloc.vec.Vec (field.E 4#usize)) => y.2.val.length = n ∧
      (∀ j < n, pt4 y.2.val j = padCol (rowWords r) (rowBits r) (messagesOf l) (a + j)) ∧ KnownOk y.1 r) _ _ _
    rfl (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp, hk⟩ ?_ ?_
  · rintro i it it' ⟨k1, c⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold messages.pad_columns_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with pad_at_spec x k1 l s r _ h h3 (hs ▸ (hb _ hi).1) (hb _ hi).2 as ⟨y, k2, hy, hk2⟩
    step as ⟨z, hz⟩
    step as ⟨c1, hc1⟩
    refine ⟨_, rfl, by simp [hc1, h1], fun j hj => ?_, hk2⟩
    rw [hc1, pt4, pt_snoc, h1]
    split_ifs with d
    · rw [hz, hy, hf, d, padCol]
    · exact h2 j (by omega)
  · rintro it ⟨k1, c⟩ e h1
    unfold messages.pad_columns_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

@[step] theorem pads_of_spec (x : messages.Row) (low : Slice (field.E 4#usize)) (l : MessageList)
    (part : messages.Part) (k : Array (Option (field.E 4#usize)) 208#usize) (sum : field.Wide 4#usize)
    (r : ℕ → E4) (h : RowOk x r) (hl : PartOk part.spare.val l low.val part.high.val) (hk : KnownOk k r) (hs : WOk sum) :
    messages.pads_of x low l part k sum ⦃ (k', sum') => KnownOk k' r ∧ WOk sum' ∧ toW sum' = toW sum +
      blocksSum part.spare.val (pt4 part.high.val) (pt4 low.val) (padCol (rowWords r) (rowBits r) (messagesOf l))
        l.count.val ⦄ := by
  unfold messages.pads_of
  step with pad_at_spec x k l 0#usize r _ h hk (run_zero_of hl).1 (run_zero_of hl).2 as ⟨first, k0, hf, hk0⟩
  step with first_block_spec part.spare as ⟨fb, hfb⟩
  step with blocks_spec part.spare l low.val part.high.deref (by rwa [vderef]) as ⟨n, hn⟩
  unfold messages.pads_of_loop
  refine Field.range_loop _ (blkCount part.spare.val l.count.val)
    (fun n (y : Array (Option (field.E 4#usize)) 208#usize × field.Wide 4#usize) => KnownOk y.1 r ∧ WOk y.2 ∧
      toW y.2 = toW sum + ∑ b ∈ range n, blkTerm part.spare.val (pt4 part.high.val) (pt4 low.val)
        (padCol (rowWords r) (rowBits r) (messagesOf l)) l.count.val b) _ _ _ hn
    (by show fb.val ≤ _; rw [hfb]; unfold blkCount; omega) ⟨hk0, hs, by dsimp only; rw [hfb, sum_below, add_zero]⟩ ?_ ?_
  · rintro b it it' ⟨k1, s⟩ hb e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold messages.pads_of_loop.body
    simp only [e, bind_tc_ok]
    step with block_of_spec part.spare l low.val part.high.val b hl hb as ⟨block, fr, b1, b2, b3⟩
    step with pad_columns_spec x k1 l block first r _ h h1 b3 hf as ⟨c, k2, c1, c2, c3⟩
    have := hl.high
    have := hl.low
    have := (blk_bounds part.spare.val l.count.val b.val hl.spare).1
    step as ⟨w, hw⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1, _⟩
    step as ⟨d, hd⟩
    step as ⟨s2, w1, w2⟩
    refine ⟨_, rfl, c3, w1, ?_⟩
    rw [show c.deref.val = c.val by simp [alloc.vec.Vec.deref]] at hd
    rw [sum_range_succ, ← add_assoc, ← h3, w2, hd, hw, ← pt4_lt, blkTerm, ← b1, ← b2]
    exact congrArg _ (congrArg _ (dot_block c.val low.val s1.val fr.val block.length _ c1 c2 (by rw [hs1, hi1]; rfl)
      (by scalar_tac)))
  · rintro it ⟨k1, s⟩ e h1
    unfold messages.pads_of_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

def BodyOk (code : List U64) (p : Usize × Usize) (M : List (Fin 256)) : Prop :=
  ∃ s, p.1.val = s + 1 ∧ p.2.val = nw M.length ∧ RunAt (bvs code) s M

theorem body_spec (l : MessageList) (s : Usize) (M : List (Fin 256))
    (hs : RunAt (packedOf l).code s.val M) (hM : M.length ≤ 207) :
    messages.body l s ⦃ p => BodyOk l.code.val p M ⦄ := by
  have h1 := hs.fits
  simp only [packedOf, bvs_length] at h1
  unfold messages.body
  step as ⟨i, hi⟩
  step with run_spec l s M hs hM as ⟨len, body, h2, h3⟩
  refine ⟨s.val, hi, ?_, hs⟩
  have := congrArg List.length h3
  rwa [bvs_length, chunks8_length] at this

theorem word_spec (code : Slice U64) (p : Usize × Usize) (i : Usize) (M : List (Fin 256))
    (h : BodyOk code.val p M) : messages.word code p i ⦃ w => w.bv = bodyW M i.val ⦄ := by
  obtain ⟨a, n⟩ := p
  obtain ⟨s, h1, h2, h3⟩ := h
  dsimp only at h1 h2
  have h4 := h3.fits
  rw [bvs_length] at h4
  show (if i < n then (do let i3 ← a + i; Slice.index_usize code i3) else ok 0#u64 : Result U64) ⦃ _ ⦄
  split
  · have hi : i.val < nw M.length := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    rw [← h3.body _ hi, hw, ← h1, ← hj, bvs_getD]
  · rw [spec_ok, bodyW_of_le _ _ (by scalar_tac)]
    rfl

def Bodies (l : MessageList) (bodies : List (Usize × Usize)) (a : ℕ) : Prop :=
  ∀ r, (h : r < bodies.length) → BodyOk l.code.val bodies[r] ((messagesOf l).getD (a + r) [])

theorem bodies_spec (l : MessageList) (block : Slice Usize) (a : ℕ) (hb : Runs l block.val a) :
    messages.bodies l block ⦃ v => v.val.length = block.length ∧ Bodies l v.val a ⦄ := by
  unfold messages.bodies messages.bodies_loop
  refine Field.range_loop _ block.length (fun n (v : alloc.vec.Vec (Usize × Usize)) => v.val.length = n ∧ Bodies l v.val a)
    _ _ _ rfl (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], fun r h => ?_⟩ ?_ ?_
  · simp [alloc.vec.Vec.with_capacity] at h
  · rintro i it it' v hi e ⟨h1, h2⟩
    unfold messages.bodies_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with body_spec l s _ (hs ▸ (hb _ hi).1) (hb _ hi).2 as ⟨p, hp⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, h1], fun r hr => ?_⟩
    simp only [hv1] at hr ⊢
    by_cases c : r < v.val.length
    · rw [List.getElem_append_left c]
      exact h2 r c
    · have : r = i.val := by simp at hr; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simpa using hp
  · intro it v e h1
    unfold messages.bodies_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

theorem common_spec (l : MessageList) (code : Slice U64) (bodies : Slice (Usize × Usize)) (i : Usize)
    (first : U64) (a : ℕ) (hc : code.val = l.code.val) (hb : Bodies l bodies.val a) :
    messages.common code bodies i first
    ⦃ b => b = true → ∀ r < bodies.length, bodyW ((messagesOf l).getD (a + r) []) i.val = first.bv ⦄ := by
  unfold messages.common messages.common_loop
  refine loop.spec_decr_nat (fun x => bodies.length - x.start.val)
    (fun x => x.end.val = bodies.length ∧ ∀ r < x.start.val, bodyW ((messagesOf l).getD (a + r) []) i.val = first.bv)
    _ _ _ ?_ ⟨rfl, fun i hi => absurd hi (by simp)⟩
  rintro ⟨u, b⟩ ⟨hb', hI⟩
  dsimp only at hI hb' ⊢
  unfold messages.common_loop.body
  by_cases c : u.val < b.val
  · refine spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec ⟨u, b⟩ c) ?_
    rintro ⟨o, ⟨a', b'⟩⟩ ⟨rfl, e1, e2⟩
    dsimp only at e1 e2 ⊢
    step as ⟨p, hp⟩
    step with word_spec code p i _ (by rw [hc, hp]; exact hb _ _) as ⟨w, hw⟩
    split
    · exact (spec_ok _).2 fun h => absurd h (by simp)
    · rename_i h
      have hxy : w = first := UScalar.eq_of_val_eq (by simpa using h)
      refine (spec_ok _).2 ⟨by rw [e2]; exact hb', fun j hj => ?_, by dsimp only; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (e1 ▸ hj) with hj | rfl
      · exact hI j hj
      · rw [← hw, hxy]
  · refine spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec ⟨u, b⟩ (by simpa using c)) ?_
    rintro ⟨o, it⟩ ⟨rfl, -⟩
    exact (spec_ok _).2 fun _ j hj => hI j (by omega)

theorem add_word_spec (l : MessageList) (c : Array (field.E 4#usize) 64#usize)
    (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (code : Slice U64) (bodies : Slice (Usize × Usize))
    (i : Usize) (first : U64) (a : ℕ) (r : ℕ → E4) (hc : code.val = l.code.val) (hb : Bodies l bodies.val a)
    (hn : bodies.length ≤ 64) (ht : TableOk t r i.val) (hf : first.bv = bodyW ((messagesOf l).getD 0 []) i.val) :
    messages.add_word c t code bodies i first ⦃ c' => ∀ j < bodies.length,
      pt4 c'.val j = pt4 c.val j + restTerm (rowWords r) (rowBits r) (messagesOf l) (a + j) i.val ⦄ := by
  unfold messages.add_word
  step with shl_low as ⟨m, hm⟩
  step with Field.min_usize_spec as ⟨n, hn'⟩
  unfold messages.add_word_loop
  refine Field.range_loop _ bodies.length (fun n (y : Array (field.E 4#usize) 64#usize) => ∀ j < bodies.length,
    pt4 y.val j = pt4 c.val j + if j < n then restTerm (rowWords r) (rowBits r) (messagesOf l) (a + j) i.val else 0)
    _ _ _ (by scalar_tac) (by simp) (by simp) ?_ ?_
  · intro u it it' y hu e h1
    unfold messages.add_word_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    step with word_spec code p i _ (by rw [hc, hp]; exact hb _ _) as ⟨w, hw⟩
    step as ⟨d, _, hd⟩
    step as ⟨x, hx⟩
    step with weighed_spec t d x r i.val ht as ⟨z, hz⟩
    step as ⟨y1, hy1⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hy1, Array.set_val_eq, pt4_set _ _ _ _ (by scalar_tac)]
    by_cases k : j = u.val
    · rw [if_pos k, if_pos (by omega), hz, hx, ← pt4_lt, k, h1 _ hu, if_neg (by omega), add_zero, restTerm, ← hw, ← hf]
      exact congrArg (fun w => pt4 c.val u.val + rowWords r i.val * setSum (rowBits r) w) hd
    · rw [if_neg k, h1 j hj]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · intro it y e h1
    unfold messages.add_word_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun j hj => by rw [h1 j hj, if_pos hj]⟩

theorem TablesOk.get {ts : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))} {r : ℕ → E4}
    (h : TablesOk ts r) {i : ℕ} (hi : i < ts.val.length) {t} (e : ts.val[i] = some t) : TableOk t r i :=
  h.2 i (h.1 ▸ hi) t (by rw [getElem!_pos ts.val i hi, e]; rfl)

theorem columns_spec (x : messages.Row)
    (ts : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) (l : MessageList)
    (block : Slice Usize) (r : ℕ → E4) (a : ℕ) (h : RowOk x r) (ht : TablesOk ts r) (hb : Runs l block.val a)
    (hn : block.length ≤ 64) (hm : l.most.val ≤ 26)
    (h0 : RunAt (packedOf l).code (0#usize).val ((messagesOf l).getD 0 []) ∧ ((messagesOf l).getD 0 []).length ≤ 207) :
    messages.columns x ts l block ⦃ (c, ts') => TablesOk ts' r ∧
      ∀ j < block.length, pt4 c.val j = restCol (rowWords r) (rowBits r) l.most.val (messagesOf l) (a + j) ⦄ := by
  unfold messages.columns
  step with bodies_spec l block a hb as ⟨bs, b1, b2⟩
  step as ⟨z, hz, _⟩
  step with Field.min_usize_spec as ⟨n, hn'⟩
  have := ht.1
  unfold messages.columns_loop
  refine Field.range_loop _ l.most.val
    (fun n (y : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize)) ×
      Array (field.E 4#usize) 64#usize) => TablesOk y.1 r ∧
      ∀ j < block.length, pt4 y.2.val j = restCol (rowWords r) (rowBits r) n (messagesOf l) (a + j)) _ _ _
    (by scalar_tac) (by simp) ?_ ?_ ?_
  · refine ⟨ht, fun j hj => ?_⟩
    dsimp only
    rw [Array.repeat_val, pt4_replicate _ _ _ (by simp; omega), hz]
    rfl
  · rintro i it it' ⟨t1, c⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold messages.columns_loop.body
    simp only [e, bind_tc_ok]
    have d1 : l.code.deref.val = l.code.val := by simp [alloc.vec.Vec.deref]
    have d2 : bs.deref.val = bs.val := by simp [alloc.vec.Vec.deref]
    have d3 : bs.deref.length = block.length := by rw [← b1, ← d2]
    step with body_spec l 0#usize _ h0.1 h0.2 as ⟨p, hp⟩
    step with word_spec l.code.deref p i _ (d1 ▸ hp) as ⟨first, hf⟩
    step with common_spec l l.code.deref bs.deref i first a d1 (d2 ▸ b2) as ⟨b, hb'⟩
    split
    · rename_i k
      refine ⟨_, rfl, h1, fun j hj => ?_⟩
      rw [restCol, sum_range_succ, restTerm_skip _ _ _ _ _ ((hb' k j (d3 ▸ hj)).trans hf), add_zero]
      exact h2 j hj
    · have hl := h1.1
      step as ⟨o, ho⟩
      have p1 : (if o.isNone = true then do
          let a ← messages.table x i
          let (_, back) ← t1.index_mut_usize i
          ok (back (some a))
        else ok t1 : Result _) ⦃ t2 => TablesOk t2 r ∧ t2.val[i.val]! ≠ none ⦄ := by
        split
        · step with table_spec x i r h (by omega) as ⟨t, ht'⟩
          step as ⟨_, back, _, hback⟩
          rw [hback]
          have e1 : (t1.set i (some t)).val[i.val]! = some t := by simp_lists
          refine ⟨⟨by simpa using hl, fun j hj u hu => ?_⟩, by rw [e1]; simp⟩
          by_cases k : j = i.val
          · subst k
            rw [e1] at hu
            cases hu
            exact ht'
          · have : (t1.set i (some t)).val[j]! = t1.val[j]! := by simp_lists
            exact h1.2 j hj u (this ▸ hu)
        · rename_i k
          refine (spec_ok _).2 ⟨h1, fun k' => k ?_⟩
          rw [getElem!_pos t1.val i.val (by omega), ← ho] at k'
          rw [k']
          rfl
      step with p1 as ⟨t2, k1, k2⟩
      have hl2 := k1.1
      step as ⟨o2, ho2⟩
      split
      · exact absurd (by rw [getElem!_pos t2.val i.val (by omega), ← ho2]) k2
      · rename_i t
        step with add_word_spec l c t l.code.deref bs.deref i first a r d1 (d2 ▸ b2) (d3 ▸ hn)
          (k1.get (by omega) ho2.symm) hf as ⟨c1, hc1⟩
        refine ⟨_, rfl, k1, fun j hj => ?_⟩
        rw [hc1 j (d3 ▸ hj), h2 j hj, restCol, restCol, sum_range_succ]
  · rintro it ⟨t1, c⟩ e h1
    unfold messages.columns_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

@[step] theorem rest_of_spec (x : messages.Row) (low : Slice (field.E 4#usize)) (l : MessageList)
    (part : messages.Part) (ts : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize)))
    (sum : field.Wide 4#usize) (r : ℕ → E4) (h : RowOk x r) (hl : PartOk part.spare.val l low.val part.high.val)
    (ht : TablesOk ts r) (hs : WOk sum) : messages.rest_of x low l part ts sum ⦃ (ts', sum') =>
      TablesOk ts' r ∧ WOk sum' ∧ toW sum' = toW sum + blocksSum part.spare.val (pt4 part.high.val) (pt4 low.val)
        (restCol (rowWords r) (rowBits r) l.most.val (messagesOf l)) l.count.val ⦄ := by
  unfold messages.rest_of
  step with first_block_spec part.spare as ⟨fb, hfb⟩
  step with blocks_spec part.spare l low.val part.high.deref (by rwa [vderef]) as ⟨n, hn⟩
  unfold messages.rest_of_loop
  refine Field.range_loop _ (blkCount part.spare.val l.count.val)
    (fun n (y : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize)) × field.Wide 4#usize) =>
      TablesOk y.1 r ∧ WOk y.2 ∧ toW y.2 = toW sum + ∑ b ∈ range n, blkTerm part.spare.val (pt4 part.high.val)
        (pt4 low.val) (restCol (rowWords r) (rowBits r) l.most.val (messagesOf l)) l.count.val b) _ _ _ hn
    (by show fb.val ≤ _; rw [hfb]; unfold blkCount; omega) ⟨ht, hs, by dsimp only; rw [hfb, sum_below, add_zero]⟩ ?_ ?_
  · rintro b it it' ⟨t1, s⟩ hb e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold messages.rest_of_loop.body
    simp only [e, bind_tc_ok]
    step with block_of_spec part.spare l low.val part.high.val b hl hb as ⟨block, fr, b1, b2, b3⟩
    have := hl.high
    have := hl.low
    have := (blk_bounds part.spare.val l.count.val b.val hl.spare).1
    step with columns_spec x t1 l block r _ h h1 b3 (by omega) hl.listed.most_le (run_zero_of hl) as ⟨c, t2, c1, c2⟩
    step as ⟨w, hw⟩
    step as ⟨s0, hs0, hs0'⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1, _⟩
    step as ⟨d, hd⟩
    step as ⟨s2, w1, w2⟩
    refine ⟨_, rfl, c1, w1, ?_⟩
    rw [sum_range_succ, ← add_assoc, ← h3, w2, hd, hw, ← pt4_lt, blkTerm, ← b1, ← b2]
    refine congrArg _ (congrArg _ (dot_block s0.val low.val s1.val fr.val block.length _ hs0' (fun j hj => ?_)
      (by rw [hs1, hi1]; rfl) (by scalar_tac)))
    rw [← c2 j hj, hs0, List.slice, pt4_take _ _ _ (by simpa using hj), List.drop_zero, Array.val_to_slice]
  · rintro it ⟨t1, s⟩ e h1
    unfold messages.rest_of_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h1⟩

end Refine.Aggregate.Messages
