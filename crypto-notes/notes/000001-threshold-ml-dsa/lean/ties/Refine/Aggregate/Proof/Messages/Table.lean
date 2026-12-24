import Refine.Aggregate.Proof.Messages.Blocks
import Refine.Aggregate.Proof.Messages.Point
open Aggregate.Iop.MessageClaim Aggregate.Reader Refine.Aggregate.Field aggregate_verify.messages

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify Finset
open Aggregate.Iop.Fields (E4)

def Lends {T : Type} (inst : core.borrow.Borrow T MessageList) (lists : List T) (sp ln : ℕ)
    (picks : ℕ → MsgList) : Prop :=
  ∀ q, (h : q < lists.length) → ∃ l, inst.borrow lists[q] = ok l ∧ MessageListOk l ∧ messagesOf l = picks q ∧
    0 < l.count.val ∧ l.count.val + sp ≤ 2 ^ ln

theorem saturating_add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  have e : min (UScalar.max .Usize) (x.val + y.val) = x.val + y.val := min_eq_right (by scalar_tac)
  have : x.val + y.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  rw [e]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt this)

theorem known_none (r : ℕ → E4) : KnownOk (Array.repeat 208#usize none) r := fun len hl e he => by
  rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hl), List.getElem_replicate] at he
  cases he

theorem Lends.choose {T : Type} {inst : core.borrow.Borrow T MessageList} {lists : List T} {sp ln : ℕ}
    {picks : ℕ → MsgList} (h : Lends inst lists sp ln picks) : ∃ L : ℕ → MessageList,
      ∀ q, (h : q < lists.length) → inst.borrow lists[q] = ok (L q) ∧ MessageListOk (L q) ∧ messagesOf (L q) = picks q ∧
        0 < (L q).count.val ∧ (L q).count.val + sp ≤ 2 ^ ln := by
  choose f hf using h
  exact ⟨fun q => if c : q < lists.length then f q c else ⟨0#usize, .new _, .new _, 0#usize, false⟩,
    fun q c => by simpa only [dif_pos c] using hf q c⟩

def leafOf (w : E4) (l : MessageList) : LeafM E4 :=
  ⟨w, messagesOf l, l.most.val, !l.starts.val.isEmpty, l.mixed⟩

theorem leafOf_ok (w : E4) {l : MessageList} {sp ln : ℕ} (h : MessageListOk l) (h0 : 0 < l.count.val)
    (h1 : l.count.val + sp ≤ 2 ^ ln) (hsp : sp ≤ 64) : (leafOf w l).Ok sp ln where
  spare := hsp
  pos := by simpa [leafOf] using h0
  fits := by simpa [leafOf] using h1
  short := h.fits.2
  most_le := h.most_le
  le_most := h.most_ge
  same := fun c => h.all_eq (by
    have : l.starts.val = [] := by simpa [leafOf] using c
    simp [packedOf, nats, this])
  even := h.mixed

theorem blocksSum_congr {sp : ℕ} {high high' low low' : ℕ → E4} (col : ℕ → E4) (n : ℕ) (hsp : sp ≤ 64)
    (h1 : ∀ b < blkCount sp n, high b = high' b) (h2 : ∀ j < 64, low j = low' j) :
    blocksSum sp high low col n = blocksSum sp high' low' col n :=
  sum_congr rfl fun b hb => by
    rw [blkTerm, blkTerm, h1 b (mem_range.1 hb)]
    refine congrArg _ (sum_congr rfl fun l hl => ?_)
    have := (blk_bounds sp n b hsp).1
    have := mem_range.1 hl
    rw [h2 _ (by omega)]

noncomputable def padV (sp : ℕ) (low r : ℕ → E4) (L : ℕ → MessageList) (p : messages.Part) : E4 :=
  if (L p.list.val).mixed then blocksSum sp (pt4 p.high.val) low (padCol (rowWords r) (rowBits r) (messagesOf (L p.list.val)))
    (L p.list.val).count.val else 0
noncomputable def restV (sp : ℕ) (low r : ℕ → E4) (L : ℕ → MessageList) (p : messages.Part) : E4 :=
  blocksSum sp (pt4 p.high.val) low (restCol (rowWords r) (rowBits r) (L p.list.val).most.val (messagesOf (L p.list.val)))
    (L p.list.val).count.val

def PartsOk {T : Type} (inst : core.borrow.Borrow T MessageList) (lists : List T)
    (L : ℕ → MessageList) (sp : ℕ) (parts : List messages.Part) : Prop :=
  ∀ p ∈ parts, ∃ h : p.list.val < lists.length, inst.borrow lists[p.list.val] = ok (L p.list.val) ∧
    MessageListOk (L p.list.val) ∧ (L p.list.val).starts.val ≠ [] ∧ p.spare.val = sp ∧ sp ≤ 64 ∧
      blkCount sp (L p.list.val).count.val ≤ p.high.val.length

theorem sum_take_succ {α : Type} (f : α → E4) (l : List α) (i : ℕ) (h : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem pads_spec {T : Type} (inst : core.borrow.Borrow T MessageList) (x : messages.Row)
    (low : Slice (field.E 4#usize)) (lists : Slice T) (parts : Slice messages.Part) (lo r : ℕ → E4)
    (L : ℕ → MessageList) (sp : ℕ) (hx : RowOk x r) (ll : low.val.length = 2 ^ 6)
    (hl : ∀ j < 64, pt4 low.val j = lo j) (hp : PartsOk inst lists.val L sp parts.val) :
    messages.pads inst x low lists parts ⦃ e => toE4 e = (parts.val.map (padV sp lo r L)).sum ⦄ := by
  unfold messages.pads
  step as ⟨z, z1, _, z2⟩
  have : messages.pads_loop inst { start := 0#usize, «end» := parts.len } x low lists parts
      (Array.repeat 208#usize none) z ⦃ s => WOk s ∧ toW s = (parts.val.map (padV sp lo r L)).sum ⦄ := by
    unfold messages.pads_loop
    refine Field.range_loop _ parts.length
      (fun k (s : Array (Option (field.E 4#usize)) 208#usize × field.Wide 4#usize) => KnownOk s.1 r ∧ WOk s.2 ∧
        toW s.2 = ((parts.val.take k).map (padV sp lo r L)).sum) _ _ _ (by simp) (by simp) ⟨known_none r, z1, by simp [z2]⟩ ?_ ?_
    · rintro i it it' ⟨k, s⟩ hi e ⟨h1, h2, h3⟩
      unfold messages.pads_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨p, hp'⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hp p (hp' ▸ List.getElem_mem _)
      step as ⟨t, ht⟩
      rw [ht, a2]
      simp only [bind_tc_ok]
      split
      · rename_i c
        step as ⟨p1, hp1⟩
        have : p1 = p := by rw [hp1, hp']
        subst this
        step with pads_of_spec x low (L p1.list.val) p1 k s r hx ⟨a3, a4, ll, by rw [a5]; exact a6, by rw [a5]; exact a7⟩
          h1 h2 as ⟨k', s', b1, b2, b3⟩
        refine ⟨_, rfl, b1, b2, ?_⟩
        dsimp only at h3 ⊢
        rw [b3, h3, sum_take_succ _ _ _ hi, ← hp1, padV, if_pos c, a5]
        exact congrArg _ (blocksSum_congr _ _ a6 (fun _ _ => rfl) hl)
      · rename_i c
        refine ⟨_, rfl, h1, h2, ?_⟩
        dsimp only at h3 ⊢
        rw [h3, sum_take_succ _ _ _ hi, ← hp', padV, if_neg c, add_zero]
    · rintro it ⟨k, s⟩ e ⟨h1, h2, h3⟩
      unfold messages.pads_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, h2, h3.trans (by rw [List.take_length])⟩
  step with this as ⟨s, h1, h2⟩
  step as ⟨e, he⟩
  rw [he, h2]

theorem rest_portable_spec {T : Type} (inst : core.borrow.Borrow T MessageList)
    (x : messages.Row) (low : Slice (field.E 4#usize)) (lists : Slice T) (parts : Slice messages.Part)
    (lo r : ℕ → E4) (L : ℕ → MessageList) (sp : ℕ) (hx : RowOk x r) (ll : low.val.length = 2 ^ 6)
    (hl : ∀ j < 64, pt4 low.val j = lo j) (hp : PartsOk inst lists.val L sp parts.val) :
    messages.rest_portable inst x low lists parts ⦃ e => toE4 e = (parts.val.map (restV sp lo r L)).sum ⦄ := by
  unfold messages.rest_portable
  step as ⟨z, z1, _, z2⟩
  have : messages.rest_portable_loop0 { start := 0#usize, «end» := messages.LONG }
      (alloc.vec.Vec.with_capacity _ messages.LONG) ⦃ ts => TablesOk ts r ⦄ := by
    unfold messages.rest_portable_loop0
    refine Field.range_loop _ 26 (fun k (ts : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) =>
      ts.val = List.replicate k none) _ _ _ (by simp [messages.LONG]) (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' ts hi e h1
      unfold messages.rest_portable_loop0.body
      simp only [e, bind_tc_ok]
      have : ts.val.length = i.val := by rw [h1, List.length_replicate]
      step as ⟨ts', h2⟩
      exact ⟨_, rfl, by rw [h2, h1, List.replicate_succ']⟩
    · intro it ts e h1
      unfold messages.rest_portable_loop0.body
      simp only [e, bind_tc_ok]
      refine ⟨_, rfl, by rw [h1, List.length_replicate], fun i hi t ht => ?_⟩
      rw [h1, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate] at ht
      cases ht
  step with this as ⟨ts, hts⟩
  have : messages.rest_portable_loop1 inst { start := 0#usize, «end» := parts.len } x low lists parts ts z
      ⦃ s => WOk s ∧ toW s = (parts.val.map (restV sp lo r L)).sum ⦄ := by
    unfold messages.rest_portable_loop1
    refine Field.range_loop _ parts.length
      (fun k (s : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize)) × field.Wide 4#usize) =>
        TablesOk s.1 r ∧ WOk s.2 ∧ toW s.2 = ((parts.val.take k).map (restV sp lo r L)).sum) _ _ _ (by simp) (by simp)
      ⟨hts, z1, by simp [z2]⟩ ?_ ?_
    · rintro i it it' ⟨k, s⟩ hi e ⟨h1, h2, h3⟩
      unfold messages.rest_portable_loop1.body
      simp only [e, bind_tc_ok]
      step as ⟨p, hp'⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hp p (hp' ▸ List.getElem_mem _)
      step as ⟨t, ht⟩
      rw [ht, a2]
      simp only [bind_tc_ok]
      step as ⟨p1, hp1⟩
      have : p1 = p := by rw [hp1, hp']
      subst this
      step with rest_of_spec x low (L p1.list.val) p1 k s r hx ⟨a3, a4, ll, by rw [a5]; exact a6, by rw [a5]; exact a7⟩
        h1 h2 as ⟨k', s', b1, b2, b3⟩
      refine ⟨_, rfl, b1, b2, ?_⟩
      dsimp only at h3 ⊢
      rw [b3, h3, sum_take_succ _ _ _ hi, ← hp1, restV, a5]
      exact congrArg _ (blocksSum_congr _ _ a6 (fun _ _ => rfl) hl)
    · rintro it ⟨k, s⟩ e ⟨h1, h2, h3⟩
      unfold messages.rest_portable_loop1.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, h2, h3.trans (by rw [List.take_length])⟩
  step with this as ⟨s, h1, h2⟩
  step as ⟨e, he⟩
  rw [he, h2]

theorem value_loop {T : Type} (inst : core.borrow.Borrow T MessageList) (spare : Usize)
    (weights : Slice (field.E 4#usize)) (lists : Slice T) (slot : alloc.vec.Vec (field.E 4#usize))
    (x : messages.Row) (z : field.E 4#usize) (n : Usize) (r : ℕ → E4) (picks : ℕ → MsgList)
    (L : ℕ → MessageList) (hx : RowOk x r) (hsp : spare.val ≤ 64)
    (hL : ∀ q, (h : q < lists.val.length) → inst.borrow lists.val[q] = ok (L q) ∧ MessageListOk (L q) ∧
      messagesOf (L q) = picks q ∧ 0 < (L q).count.val ∧ (L q).count.val + spare.val ≤ 2 ^ slot.val.length)
    (hw : lists.length ≤ weights.length) (h6 : 6 ≤ slot.val.length) (h31 : slot.val.length ≤ 31)
    (hn : n.val = lists.length) (hz : toE4 z = 0) :
    messages.value_by_loop inst { start := 0#usize, «end» := n } spare weights lists slot x z
      (alloc.vec.Vec.new _)
    ⦃ (s, parts) => PartsOk inst lists.val L spare.val parts.val ∧
      toE4 s + (parts.val.map (padV spare.val (lowTab (pt4 slot.val)) r L)).sum +
        (parts.val.map (restV spare.val (lowTab (pt4 slot.val)) r L)).sum = ∑ q ∈ range lists.length,
          pt4 weights.val q * MM slot.val.length (wordAt spare.val (picks q)) (pt4 slot.val) r ⦄ := by
  unfold messages.value_by_loop
  refine Field.range_loop _ lists.length (fun k (s : field.E 4#usize × alloc.vec.Vec messages.Part) =>
    s.2.val.length ≤ k ∧ PartsOk inst lists.val L spare.val s.2.val ∧
      toE4 s.1 + (s.2.val.map (padV spare.val (lowTab (pt4 slot.val)) r L)).sum +
        (s.2.val.map (restV spare.val (lowTab (pt4 slot.val)) r L)).sum = ∑ q ∈ range k,
          pt4 weights.val q * MM slot.val.length (wordAt spare.val (picks q)) (pt4 slot.val) r) _ _ _ hn (by simp)
    ⟨by simp, by simp [PartsOk], by simp [hz]⟩ ?_ ?_
  · rintro c it it' ⟨s, parts⟩ hc e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold messages.value_by_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨a1, a2, a3, a4, a5⟩ := hL c.val hc
    step as ⟨t, ht⟩
    rw [ht, a1]
    simp only [bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    have ok := leafOf_ok (pt4 weights.val c.val) a2 a4 a5 hsp
    have hM : ((messagesOf (L c.val)).getD 0 []).length ≤ 207 := ok.short _ (getD_mem _ 0 ok.pos)
    step with run_spec (L c.val) 0#usize _ (PackedList.Ok.run_zero a2 ok.pos) hM as ⟨len, body, hlen, hbody⟩
    step as ⟨w, hw'⟩
    simp only [lift, bind_tc_ok]
    generalize hi : core.num.Usize.saturating_add (L c.val).count spare = i
    have h16 : (L c.val).count.val < 2 ^ 16 := by rw [← listOf_length]; exact a2.fits.1
    have hi' : i.val = (messagesOf (L c.val)).length + spare.val := by
      rw [← hi, listOf_length]
      exact saturating_add_val _ _ (by scalar_tac)
    step with below_spec slot.deref i (by rwa [Slice.length, vderef]) as ⟨e1, he1⟩
    rw [Slice.length, vderef] at he1
    step as ⟨e2, he2⟩
    have lb : body.length ≤ 26 := by
      have := congrArg List.length hbody
      rw [bvs_length, Codes.chunks8_length, nw] at this
      unfold Slice.length
      omega
    step with padded_spec len body (by omega) lb as ⟨a, ha⟩
    step with row_at_spec x a r hx as ⟨e3, he3⟩
    step as ⟨e4, he4⟩
    step as ⟨s1, hs1⟩
    have first : toE4 e4 = (leafOf (pt4 weights.val c.val) (L c.val)).first spare.val slot.val.length (pt4 slot.val) r := by
      rw [he4, he2, he1, he3, hw', ← pt4_lt, hi', LeafM.first]
      refine congrArg _ (rowAt_congr (fun _ _ => rfl) (fun _ _ => rfl) fun j hj => ?_)
      rw [ha j hj, hbody, hlen]
      exact (sw_eq _ hM j hj).symm
    have key := leaf_eq h6 (pt4 slot.val) r ok
    rw [← first] at key
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    split
    · rename_i b
      refine ⟨_, rfl, by dsimp only; omega, h2, ?_⟩
      simp only [leafOf, b, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, add_zero] at key
      dsimp only
      rw [sum_range_succ, ← h3, ← a3, ← key, hs1]
      ring
    · rename_i b
      unfold messages.LOW
      step as ⟨sh, hsh, lsh⟩
      step as ⟨w5, hw5⟩
      have l6 : sh.length = slot.val.length - 6 := lsh
      step as ⟨v, hv⟩
      obtain ⟨vl, vv⟩ := pt4_eqTab hv
      rw [l6] at vl vv
      have hle := blkCount_le spare.val slot.val.length (L c.val).count.val h6 a5
      have hh : ∀ j < blkCount spare.val (L c.val).count.val,
          pt4 v.val j = highTab slot.val.length (pt4 slot.val) (pt4 weights.val c.val) j := fun j hj => by
        rw [vv j (by omega), hw5, ← pt4_lt, highTab]
        refine congrArg _ (eqN_congr (fun b _ => ?_) _)
        rw [hsh, pt4_drop]
      have : lists.length ≤ Usize.max := lists.property
      step as ⟨p1, hp1⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hp1]
      · rw [List.length_append, List.length_singleton]
        omega
      · intro p hp
        rcases List.mem_append.1 hp with m | m
        · exact h2 p m
        · rw [List.mem_singleton.1 m]
          exact ⟨hc, a1, a2, fun d => b (List.isEmpty_iff.2 d), rfl, hsp, vl ▸ hle⟩
      · have b' : (L c.val).starts.val.isEmpty = false := Bool.eq_false_iff.2 b
        simp only [leafOf, b', Bool.not_false, Bool.true_and, if_true, LeafM.pads, LeafM.rest, listOf_length] at key
        rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
          List.sum_singleton, List.sum_singleton, sum_range_succ, ← h3, ← a3, ← key, hs1, padV, restV]
        dsimp only
        rw [blocksSum_congr _ _ hsp hh fun _ _ => rfl, blocksSum_congr (restCol _ _ _ _) _ hsp hh fun _ _ => rfl]
        ring
  · rintro it ⟨s, parts⟩ e ⟨h1, h2, h3⟩
    unfold messages.value_by_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h2, h3⟩

theorem value_by_spec {T : Type} (inst : core.borrow.Borrow T MessageList) (spare : Usize)
    (weights : Slice (field.E 4#usize)) (lists : Slice T) (slot row : Slice (field.E 4#usize)) (portable : Bool)
    (picks : ℕ → MsgList) (hsp : spare.val ≤ 64) (h : Lends inst lists.val spare.val slot.length picks)
    (hw : lists.length ≤ weights.length) (h6 : 6 ≤ slot.length) (h31 : slot.length ≤ 31) :
    messages.value_by inst spare weights lists slot row portable
    ⦃ e => toE4 e = ∑ q ∈ range lists.length,
      pt4 weights.val q * MM slot.length (wordAt spare.val (picks q)) (pt4 slot.val) (pt4 row.val) ⦄ := by
  obtain ⟨L, hL⟩ := h.choose
  unfold messages.value_by
  step as ⟨sl, hsl⟩
  step as ⟨x, hx⟩
  step as ⟨z, hz⟩
  step with Field.min_usize_spec as ⟨n, hn⟩
  have hn' : n.val = lists.length := by scalar_tac
  have ls : sl.val.length = slot.length := by rw [hsl]
  step with value_loop inst spare weights lists sl x z n (pt4 row.val) picks L hx hsp (ls ▸ hL) hw (by omega) (by omega) hn' hz
    as ⟨s, parts, hp, hs⟩
  rw [hsl] at hs
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i c
    rw [List.isEmpty_iff.1 c] at hs
    simpa using hs
  · unfold messages.LOW
    step as ⟨s0, hs0, ls0⟩
    step as ⟨o, ho⟩
    step as ⟨low, hlow⟩
    have l6 : s0.length = 6 := ls0
    obtain ⟨vl, vv⟩ := pt4_eqTab hlow
    rw [l6] at vl vv
    have hl : ∀ j < 64, pt4 low.val j = lowTab (pt4 slot.val) j := fun j hj => by
      rw [vv j hj, ho, one_mul, lowTab]
      refine eqN_congr (fun b hb => ?_) _
      rw [hs0, List.slice, pt4_take _ _ _ (by simpa using hb), List.drop_zero, hsl]
    rw [← vderef] at vl hl hp hs
    step with pads_spec inst x low.deref lists parts.deref _ _ L spare.val hx vl hl hp as ⟨pd, hpd⟩
    step as ⟨e1, he1⟩
    have : (if portable = true then messages.rest_portable inst x low.deref lists parts.deref
        else messages.rest inst x low.deref lists parts.deref)
        ⦃ e => toE4 e = (parts.deref.val.map (restV spare.val (lowTab (pt4 slot.val)) (pt4 row.val) L)).sum ⦄ := by
      unfold messages.rest
      rw [ite_self]
      exact rest_portable_spec inst x low.deref lists parts.deref _ _ L spare.val hx vl hl hp
    step with this as ⟨e2, he2⟩
    step as ⟨e, he⟩
    rw [he, he1, he2, hpd]
    exact hs

theorem MM_congr {ln : ℕ} (tab : ℕ → ℕ → W) {zo zo' zc zc' : ℕ → E4} (h1 : ∀ i < ln, zo i = zo' i)
    (h2 : ∀ i < 20, zc i = zc' i) : MM ln tab zo zc = MM ln tab zo' zc' := by
  unfold MM MessageClaim.ext msgAt
  refine sum_congr rfl fun j _ => ?_
  rw [eqN_congr h1]
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_)
  rw [eqN_congr h2]

theorem table_with_spec {T : Type} (inst : core.borrow.Borrow T MessageList) (spare : Usize) (st : layout.Stack)
    (ln : Usize) (lists : Slice T) (of : Slice Usize) (p : Slice (field.E 4#usize)) (picks : ℕ → MsgList)
    (hsp : spare.val ≤ 64) (h : Lends inst lists.val spare.val ln.val picks) (hn : lists.length ≤ 4) (hk : of.length ≤ 4)
    (hof : ∀ c ∈ nats of.val, c < lists.length) (h6 : 6 ≤ ln.val) (h31 : ln.val ≤ 31)
    (hMU : ln.val + 2 ≤ st.mu_max.val) (hM : 18 ≤ st.m_max.val) (hp : p.length = st.mu_max.val + st.m_max.val + 6) :
    messages.table_with inst spare st ln lists of p ⦃ r => ∃ v, r = some v ∧
      toE4 v = ClaimFold.entrySum st.mu_max.val st.m_max.val
        (mtEntries ln.val of.length fun c => wordAt spare.val (picks (pt (nats of.val) c))) fun k => pt4 p.val k.val ⦄ := by
  unfold messages.table_with messages.LEAF
  step with one_shl 2#usize (by simp) as ⟨i1, hi1⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨b, hb⟩
  rw [if_pos (hb.2 hof)]
  obtain ⟨_, e, w, slot, row, rfl, hw, ls, hs, hr⟩ := spec_imp_exists
    (table_by_spec st ln of p hk (fun c hc => lt_of_lt_of_le (hof c hc) hn) hMU hM hp)
  simp only [e, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨s, hs'⟩
  unfold messages.value_with
  have l4 : s.length = 4 := by rw [hs']; simp
  step with value_by_spec inst spare s lists slot row.deref false picks hsp (ls ▸ h) (by omega) (by omega) (by omega)
    as ⟨v, hv⟩
  refine ⟨v, rfl, ?_⟩
  rw [hv, ← table_eq _ _ _ _ lists.length _ (pt (nats of.val)) (fun q => wordAt spare.val (picks q)) hk hMU hM fun c hc => hof _ (by
    rw [pt, List.getD_eq_getElem _ _ (by rwa [nats_length])]
    exact List.getElem_mem _)]
  refine sum_congr rfl fun q hq => ?_
  have := mem_range.1 hq
  rw [hs', Array.val_to_slice, hw q (by omega), ls, vderef, MM_congr _ hs hr]

end Refine.Aggregate.Messages
