import Refine.Aggregate.Proof.Messages.Formed
import Refine.Aggregate.Proof.Table.Lib
import Rust.AggregateVerify.Funs.PairList
open Aggregate.Iop.MessageClaim aggregate_verify.api.message aggregate_verify.messages

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Codes aggregate_verify

theorem nats_getD (l : List Usize) (i : ℕ) (h : i < l.length) : (nats l).getD i 0 = l[i].val := by
  simp [nats, List.getD_eq_getElem?_getD, h]

theorem cast64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by decide) ?_))
  show System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with e | e <;> omega
theorem castUsize_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) ?_))
  show 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with e | e <;> omega

@[step] theorem most_spec : messages.MOST ⦃ r => r = 65535#u64 ⦄ := by
  unfold messages.MOST
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  scalar_tac

@[step] theorem open_spec (room : Usize) : MessageList.«open» room ⦃ l => packedOf l = emptyM ⦄ := by
  unfold MessageList.«open»
  simp [packedOf, emptyM, bvs, nats, alloc.vec.Vec.with_capacity]

@[step] theorem ended_spec (l : MessageList) :
    MessageList.ended l ⦃ r => packedOf r = endedM (packedOf l) ⦄ := by
  unfold MessageList.ended
  dsimp only
  split
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hl : (nats l.starts.val).getLast? = some b.val := by
      rw [List.getLast?_eq_getElem?, hb]
      have : (nats l.starts.val).length - 1 = a.val := by simp; scalar_tac
      rw [this]; simp [nats, List.getElem?_eq_getElem (show a.val < l.starts.val.length by scalar_tac)]
    split
    · rename_i h
      have h0 : b.val = 0 := by scalar_tac
      simp only [spec_ok, packedOf, endedM, hl, h0, if_true]
      simp [nats]
    · rename_i h
      have : b.val ≠ 0 := by scalar_tac
      simp [packedOf, endedM, hl, this]
  · have : l.starts.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [packedOf, endedM, this, nats]

@[step] theorem start_spec (l : MessageList) (i : Usize) : MessageList.start l i
    ⦃ r => r.map (·.val) = if i.val < l.count.val then some ((packedOf l).starts.getD i.val 0) else none ⦄ := by
  unfold MessageList.start
  split
  · rw [if_neg (by scalar_tac)]; simp
  · rw [if_pos (show i.val < l.count.val by scalar_tac)]
    dsimp only
    split
    · step as ⟨a, ha⟩
      simp only [packedOf]
      rw [nats_getD _ _ (by scalar_tac), ha]; rfl
    · have : (nats l.starts.val).length ≤ i.val := by simp; scalar_tac
      simp [packedOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

@[step] theorem run_spec (l : MessageList) (s : Usize) (M : List (Fin 256))
    (h : RunAt (packedOf l).code s.val M) (hM : M.length ≤ 207) : MessageList.run l s
    ⦃ (len, body) => len.val = M.length ∧ bvs body.val = chunks8 M ⦄ := by
  have h1 := h.fits
  have h2 := h.len
  have h3 := h.slice
  simp only [packedOf, bvs_length] at h1 h2 h3
  unfold MessageList.run
  step as ⟨a, ha⟩
  step as ⟨b, hb, hb'⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he, he'⟩
  step as ⟨f, hf⟩
  rw [bvs_getD _ _ (by omega), ← ha, ← hb'] at h2
  have hc' : c.val = M.length := by
    have : b.val = M.length := h2
    rw [hc, castUsize_val _ (by omega), this]
  have hf' : f.val = nw M.length := by rw [hf, hc', nw]; omega
  have hfe : f.val ≤ e.length := by rw [he', hf', hd]; simp only [alloc.vec.Vec.length]; omega
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨f⟩ e hfe) fun g ⟨hg, _⟩ => (spec_ok _).2 ?_
  refine ⟨hc', ?_⟩
  rw [← h3, hg, he, hf', hd]
  simp [bvs, List.slice, List.map_take, List.map_drop]

theorem same_loop_spec (old new : Slice U64) (n : Usize) (h1 : n.val ≤ old.length) (h2 : n.val ≤ new.length) :
    MessageList.same_loop ⟨0#usize, n⟩ old new
    ⦃ r => r = true ↔ ∀ i < n.val, (bvs old.val).getD i 0 = (bvs new.val).getD i 0 ⦄ := by
  unfold MessageList.same_loop
  refine loop.spec_decr_nat (fun x => n.val - x.start.val)
    (fun x => x.end = n ∧ ∀ i < x.start.val, (bvs old.val).getD i 0 = (bvs new.val).getD i 0) _ _ _ ?_
    ⟨rfl, fun i hi => absurd hi (by simp)⟩
  rintro ⟨a, b⟩ ⟨rfl, hI⟩
  dsimp only at hI h1 h2 ⊢
  unfold MessageList.same_loop.body
  by_cases c : a.val < b.val
  · refine spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ c) ?_
    rintro ⟨o, ⟨a', b'⟩⟩ ⟨rfl, e1, e2⟩
    dsimp only at e1 e2 ⊢
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex := bvs_getD old.val a.val (by scalar_tac)
    have ey := bvs_getD new.val a.val (by scalar_tac)
    rw [← hx] at ex; rw [← hy] at ey
    split
    · rename_i h
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro hh
      have := hh _ c
      rw [ex, ey] at this
      exact absurd (U64.bv_eq_imp_eq _ _ this) (by intro e; simp [e] at h)
    · rename_i h
      have hxy : x = y := UScalar.eq_of_val_eq (by simpa using h)
      refine (spec_ok _).2 ⟨e2, fun i hi => ?_, by dsimp only; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (e1 ▸ hi) with hi | rfl
      · exact hI i hi
      · rw [ex, ey, hxy]
  · refine spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec ⟨a, b⟩ (by simpa using c)) ?_
    rintro ⟨o, it⟩ ⟨rfl, -⟩
    refine (spec_ok _).2 ⟨fun _ => ?_, fun _ => rfl⟩
    exact fun i hi => hI i (by omega)

theorem same_spec (l : MessageList) (s p len : Usize) (h1 : s.val < p.val) (h2 : p.val < l.code.length) :
    MessageList.same l s p len ⦃ r => r = true ↔ sameM (bvs l.code.val) s.val p.val len.val ⦄ := by
  unfold MessageList.same sameM
  step as ⟨a, ha⟩
  step as ⟨b, hb, hb'⟩
  step as ⟨c, hc⟩
  have ea := bvs_getD l.code.val s.val (by scalar_tac)
  rw [← ha] at ea
  rw [ea, ← hb']
  have hc' : c.val = len.val := by rw [hc, cast64_val]
  split
  · rename_i h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hh, -⟩
    have : b.val = len.val := hh
    scalar_tac
  · rename_i h
    have hbl : b.bv.toNat = len.val := by
      show b.val = len.val
      scalar_tac
    step as ⟨a', ha'⟩
    step as ⟨m, hm⟩
    step as ⟨d, hd, hd'⟩
    step as ⟨m', hm'⟩
    have ed : a.bv &&& 65535#64 = d.bv := by
      have : a' = a := ha'.trans ha.symm
      subst this hm; exact hd'.symm
    rw [ed]
    split
    · rename_i h
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨-, hh, -⟩
      have : d.val < 65535 := hh
      scalar_tac
    · rename_i h
      have hdl : d.bv.toNat < 65535 := by
        show d.val < 65535
        scalar_tac
      step as ⟨e, he⟩
      step as ⟨old, ho, ho'⟩
      step as ⟨f, hf⟩
      step as ⟨new, hn, hn'⟩
      step as ⟨k, hk⟩
      have hk' : k.val = min old.length new.length := by rw [hk]; scalar_tac
      refine spec_mono (same_loop_spec old new k (by omega) (by omega)) fun r hr => ?_
      have eo : ∀ i < k.val, (bvs old.val).getD i 0 = (bvs l.code.val).getD (s.val + 1 + i) 0 := fun i hi => by
        rw [ho, ← he]
        have : i < p.val - e.val := by omega
        simp [bvs, List.slice, List.getD_eq_getElem?_getD, this]
      have en : ∀ i, (bvs new.val).getD i 0 = (bvs l.code.val).getD (p.val + 1 + i) 0 := fun i => by
        rw [hn, ← hf]
        simp [bvs, List.getD_eq_getElem?_getD]
      rw [hr]
      simp only [bvs_length]
      constructor
      · intro hh
        refine ⟨hbl, hdl, fun i _ i2 i3 => ?_⟩
        have hi : i < k.val := by scalar_tac
        rw [← eo i hi, ← en, hh i hi]
      · rintro ⟨-, -, hh⟩ i hi
        rw [eo i hi, en]
        exact hh i (by scalar_tac) (by scalar_tac) (by scalar_tac)

theorem bvs_append (a b : List U64) : bvs (a ++ b) = bvs a ++ bvs b := List.map_append
theorem bvs_take (a : List U64) (n : ℕ) : bvs (a.take n) = (bvs a).take n := List.map_take
theorem nats_snoc (a : List Usize) (x : Usize) : nats (a ++ [x]) = nats a ++ [x.val] := by simp [nats]

@[step] theorem push_spec (l : MessageList) (len : Usize) (words : Slice U64) (room : Usize)
    (R : MsgList) (h : Building (packedOf l) R) (hR : R.length + 1 < 2 ^ 16) (hl : len.val ≤ 207)
    (hw : nw len.val ≤ words.length) (hr : room.val < 2 ^ 16) :
    MessageList.push l len words room ⦃ r => packedOf r = pushM (packedOf l) len.val (bvs words.val) ⦄ := by
  have hc : l.code.val.length ≤ 27 * R.length := by simpa [packedOf] using h.code_le
  have hs : l.starts.val.length = R.length := by simpa [packedOf] using h.starts
  have hW : messages.WORDS.val = 27 := by simp [messages.WORDS]
  have hL : messages.LONG.val = 26 := by simp [messages.LONG]
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold MessageList.push
  step as ⟨n, hn⟩
  have hn' : n.val = nw len.val := by rw [hn, nw]; omega
  have hn26 : n.val ≤ 26 := by omega
  refine spec_bind (Pₘ := fun v => v = l.code) ?_ ?_
  · split
    · step as ⟨a, ha⟩
      have : room.val * a.val ≤ 2 ^ 16 * 27 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨v, hv⟩
      exact hv
    · simp
  rintro _ rfl
  step as ⟨a, ha⟩
  have ha' : a.val = len.val := by rw [ha, cast64_val]
  step as ⟨b, hb, hb'⟩
  have hbv : b.val = len.val * 65536 := by
    rw [hb, ha', Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨c, hc1⟩
  have hcb : c.bv = headW 1 len.val := by
    apply BitVec.eq_of_toNat_eq
    rw [headW_toNat _ _ (by omega) hl]
    show c.val = _
    omega
  step as ⟨v1, hv1⟩
  have hv1l : v1.val.length = l.code.val.length + 1 := by rw [hv1]; simp
  refine spec_bind (Pₘ := fun v => ∃ k, n.val ≤ k ∧ v.val = v1.val ++ words.val.take k) ?_ ?_
  · have part : ∀ k : Usize, n.val ≤ k.val → k.val ≤ 26 → k.val ≤ words.length → (do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) words { «end» := k }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s)
        ⦃ v => ∃ k, n.val ≤ k ∧ v.val = v1.val ++ words.val.take k ⦄ := fun k k1 k2 k3 => by
      refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ words k3) fun s ⟨e1, e2⟩ => ?_
      have e2 : s.val.length = k.val := e2
      refine spec_mono (Table.extend_spec _ v1 s (fun _ => rfl) (by omega)) fun v hv => ⟨k.val, k1, ?_⟩
      rw [hv, e1]; simp [List.slice]
    have whole : words.length < 26 → alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 words
        ⦃ v => ∃ k, n.val ≤ k ∧ v.val = v1.val ++ words.val.take k ⦄ := fun k1 => by
      have k1 : words.val.length < 26 := k1
      refine spec_mono (Table.extend_spec _ v1 words (fun _ => rfl) (by omega)) fun v hv =>
        ⟨words.val.length, by rw [hn']; exact hw, ?_⟩
      rw [hv, List.take_length]
    split_ifs
    · exact part _ (by scalar_tac) (by simp) (by scalar_tac)
    · exact part _ (by omega) (by omega) (by scalar_tac)
    · exact whole (by scalar_tac)
    · exact part _ (by omega) (by omega) (by scalar_tac)
    · exact whole (by scalar_tac)
  rintro v2 ⟨k, hk, hv2⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step as ⟨v3, hv3⟩
  step as ⟨m8, hm8⟩
  have hx : nw len.val ≤ ((bvs words.val).take k).length := by
    have : nw len.val ≤ words.val.length := hw
    simp; omega
  have e3 : bvs v3.val = ((bvs l.code.val ++ [headW 1 len.val] ++ (bvs words.val).take k).take
      ((bvs l.code.val).length + 1 + nw len.val)) := by
    rw [hv3, hv2, hv1, bvs_take, bvs_append, bvs_append, bvs_take, he, hd, hn', ← hcb]
    simp [bvs]
  refine spec_bind (Pₘ := fun v => bvs v.val = grown (packedOf l) len.val (bvs words.val)) ?_ ?_
  · split
    · rename_i h8
      refine (spec_ok _).2 ?_
      rw [e3, cut_whole _ _ _ _ hx (by simpa [h8] using hm8), cutW_take _ _ _ (by omega)]
      rfl
    · rename_i h8
      have h8' : len.val % 8 ≠ 0 := by simpa [h8] using hm8
      obtain ⟨c1, c2⟩ := cut_masked (bvs l.code.val) (headW 1 len.val) _ _ hx h8'
      rw [← e3] at c1 c2
      rw [cutW_take _ _ _ (by omega)] at c2
      simp only [bvs_length] at c1 c2
      step as ⟨last, hlast⟩
      step as ⟨f, hf⟩
      step as ⟨g, hg⟩
      step as ⟨i8, hi8, hi8'⟩
      have hp : 2 ^ g.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hp1 : 0 < 2 ^ g.val := Nat.pow_pos (by decide)
      have hi8v : i8.val = 2 ^ g.val := by
        rw [hi8, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
      step as ⟨i9, hi9⟩
      have hi9b : i9.bv = maskW len.val := by
        rw [maskW, ← hf, ← hg]
        refine Eq.trans ?_ (congrArg (· - 1#64) hi8')
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub]
        show i9.val = (2 ^ 64 - 1 + i8.val) % 2 ^ 64
        omega
      have hlast' : last.val = v3.val.length - 1 := by scalar_tac
      step as ⟨x, back, hx1, hx2⟩
      step as ⟨y, hy, hy'⟩
      rw [hx2]
      show bvs (v3.set last y).val = bvs l.code.val ++ headW 1 len.val :: cutW len.val (bvs words.val)
      rw [← c2, ← hlast', bvs_getD _ _ (by omega), ← hx1, ← hi9b, ← hy', ← bvs_set]
      simp
  intro v4 hv4
  have hv4l : v4.val.length = l.code.val.length + 1 + nw len.val := by
    have := congrArg List.length hv4
    simp only [bvs_length, grown, packedOf, List.length_append, List.length_cons, cutW_length] at this
    omega
  have new : (do
      let i7 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize l.most n
      let b2 ← if l.mixed then ok true else (do
        let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v4 0#usize
        let i9 ← i8 >>> 16#i32
        let i10 ← lift (UScalar.cast .U64 len)
        ok (i9 != i10))
      let v5 ← alloc.vec.Vec.push l.starts (alloc.vec.Vec.len l.code)
      ok ({ l with code := v4, starts := v5, most := i7, mixed := b2 } : MessageList))
      ⦃ r => packedOf r = fresh (packedOf l) len.val (bvs words.val) ⦄ := by
    step as ⟨mo, hmo⟩
    have hmo' : mo.val = max l.most.val (nw len.val) := by rw [hmo, ← hn']; scalar_tac
    refine spec_bind (Pₘ := fun q => q = (fresh (packedOf l) len.val (bvs words.val)).mixed) ?_ ?_
    · split
      · rename_i hm; simp [fresh, packedOf, hm]
      · rename_i hm
        step as ⟨x, hx1⟩
        step as ⟨y, hy, hy'⟩
        step as ⟨z, hz⟩
        have ex := bvs_getD v4.val 0 (by omega)
        have hz' : z.val = len.val := by rw [hz, cast64_val]
        simp only [fresh, ← hv4, ex]
        have ex' : v4.val[0].bv >>> 16 = y.bv := by subst hx1; exact hy'.symm
        rw [ex']
        have : (packedOf l).mixed = false := by simpa [packedOf] using hm
        rw [this, Bool.false_or, ← hz']
        show (y != z) = decide (y.val ≠ z.val)
        by_cases q : y = z
        · simp [q]
        · have : y.val ≠ z.val := fun e => q (UScalar.eq_of_val_eq e)
          simp [this]
    rintro _ rfl
    step as ⟨v5, hv5⟩
    simp only [packedOf, fresh, hv4, hv5, nats_snoc, hmo']
    simp
  split
  · step as ⟨i5, hi5⟩
    step as ⟨s, hs1⟩
    have hlast : (packedOf l).starts.getLast? = some s.val := by
      rw [List.getLast?_eq_getElem?, hs1]
      have : (packedOf l).starts.length - 1 = i5.val := by simp [packedOf]; scalar_tac
      rw [this]; simp [packedOf, nats, List.getElem?_eq_getElem (show i5.val < l.starts.val.length by scalar_tac)]
    obtain ⟨t1, t2⟩ := h.last hlast
    have t1 : s.val < l.code.val.length := by simpa [packedOf] using t1
    refine spec_bind (same_spec { l with code := v4 } s l.code.len len (by scalar_tac) (by scalar_tac)) fun q hq => ?_
    have hq : q = true ↔ sameM (grown (packedOf l) len.val (bvs words.val)) s.val (packedOf l).code.length len.val := by
      rw [hq, ← hv4]; simp [packedOf]
    simp only [pushM, hlast]
    split
    · rename_i c
      rw [if_pos (hq.1 c)]
      step as ⟨i7, hi7⟩
      step as ⟨s', hs2⟩
      have : s' = s := by
        have : i7 = i5 := by scalar_tac
        subst this; rw [hs1, hs2]
      subst this
      step as ⟨v5, hv5⟩
      have e5 : bvs v5.val = bvs l.code.val := by
        rw [hv5, bvs_take, hv4]; simp [grown, packedOf]
      have l5 : v5.val.length = l.code.val.length := by simpa using congrArg List.length e5
      step as ⟨x, back, hx1, hx2⟩
      have ex : (bvs l.code.val).getD s'.val 0 = x.bv := by rw [← e5, bvs_getD _ _ (by omega), hx1]
      have xl : x.val < 2 ^ 24 := by
        have : (packedOf l).code.getD s'.val 0 = x.bv := ex
        rw [this] at t2; exact t2
      step as ⟨y, hy⟩
      have ey : y.bv = x.bv + 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add]
        show y.val = (x.val + 1) % 2 ^ 64
        omega
      step as ⟨v6, hv6⟩
      have ef : bvs (v5.set s' y).val = (bvs l.code.val).set s'.val ((bvs l.code.val).getD s'.val 0 + 1#64) := by
        rw [ex, ← ey, ← e5, ← bvs_set]; simp
      simp only [packedOf, joined, hx2, hv6, nats_snoc, ef]
    · rename_i c
      rw [if_neg (mt hq.2 c)]
      exact new
  · have : (packedOf l).starts = [] := List.eq_nil_of_length_eq_zero (by simp only [packedOf, nats_length]; scalar_tac)
    simp only [pushM, this, List.getLast?_nil]
    exact new

theorem add_eq (l : MessageList) (m : Message) (room : Usize) (R : MsgList)
    (h : Building (packedOf l) R) (hR : R.length + 1 < 2 ^ 16) (hm : MessageOk m) (hr : room.val < 2 ^ 16) :
    MessageList.add l m room
    ⦃ r => packedOf r = pushM (packedOf l) (msgOf m).length (selWords (msgOf m)) ⦄ := by
  have := hm.len
  unfold MessageList.add
  step as ⟨s, hs, hs'⟩
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  have hw' : w.val = m.words.val := by rw [hw, ha]; simp
  have hl : s.len.val = (msgOf m).length := by rw [hm.length]; scalar_tac
  refine spec_mono (push_spec l s.len w room R h hR (by scalar_tac) ?_ hr) fun r e => ?_
  · have : w.val.length = 27 := by rw [hw']; simp
    show nw s.len.val ≤ w.val.length
    rw [hl, hm.length, nw]; omega
  · rw [e, hl, hw', hm.words]

@[step] theorem add_spec (l : MessageList) (m : Message) (room : Usize) (R : MsgList)
    (h : Building (packedOf l) R) (hR : R.length + 1 < 2 ^ 16) (hm : MessageOk m) (hr : room.val < 2 ^ 16) :
    MessageList.add l m room ⦃ r => Building (packedOf r) (R ++ [msgOf m]) ⦄ := by
  have hl : (msgOf m).length ≤ 207 := hm.length ▸ hm.len
  refine spec_mono (add_eq l m room R h hR hm hr) fun r e => ?_
  rw [e]
  exact h.push _ _ hl hR (cutW_selWords _ hl)

@[step] theorem one_spec (m : Message) (count : Usize) (hm : MessageOk m) (hc : count.val < 2 ^ 16) :
    MessageList.one m count ⦃ l => MessageListOk l ∧ messagesOf l = List.replicate count.val (msgOf m) ⦄ := by
  have hl : (msgOf m).length ≤ 207 := hm.length ▸ hm.len
  unfold MessageList.one
  step as ⟨l, h0⟩
  refine spec_bind (Pₘ := fun r => { endedM (packedOf r) with count := count.val } = oneM (msgOf m) count.val) ?_ ?_
  · split
    · refine spec_bind (add_eq l m 1#usize [] (h0 ▸ building_empty) (by decide) hm (by decide)) fun l2 e => ?_
      rw [h0, pushM_empty _ _ hl, cutW_selWords _ hl] at e
      have ec : bvs l2.code.val = headW 1 (msgOf m).length :: chunks8 (msgOf m) := congrArg PackedList.code e
      have lc : 0 < l2.code.val.length := by rw [← bvs_length, ec]; simp
      step as ⟨a, ha⟩
      have ha' : a.val = count.val := by rw [ha, cast64_val]
      step as ⟨b, hb⟩
      step as ⟨c, hc1⟩
      have hc' : c.val = count.val := by rw [hc1, hb]; scalar_tac
      step as ⟨d, hd⟩
      step as ⟨x, back, hx1, hx2⟩
      have ex : x.bv = headW 1 (msgOf m).length := by
        have := bvs_getD l2.code.val 0 lc
        rw [ec] at this
        rw [hx1]; exact this.symm
      have xv : x.val = 1 + 2 ^ 16 * (msgOf m).length := by
        show x.bv.toNat = _
        rw [ex, headW_toNat _ _ (by decide) hl]
      step as ⟨y, hy⟩
      have ey : y.bv = headW 1 (msgOf m).length + BitVec.ofNat 64 (count.val - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ← ex, BitVec.toNat_ofNat]
        show y.val = (x.val + (count.val - 1) % 2 ^ 64) % 2 ^ 64
        omega
      rw [← one_steps _ _ (by scalar_tac), ← ey]
      have ef : bvs (l2.code.set 0#usize y).val = y.bv :: chunks8 (msgOf m) := by
        simp [bvs_set, ec]
      have e1 : l2.count.val = 0 := congrArg PackedList.count e
      have e2 : nats l2.starts.val = [0] := congrArg PackedList.starts e
      have e3 : l2.most.val = nw (msgOf m).length := congrArg PackedList.most e
      have e4 : l2.mixed = false := congrArg PackedList.mixed e
      simp only [packedOf, hx2, ef, e1, e2, e3, e4]
    · have : count.val = 0 := by scalar_tac
      refine (spec_ok _).2 ?_
      rw [h0, this]; rfl
  intro l1 e
  step as ⟨l2, e2⟩
  refine listedOk_of ?_
  have : packedOf { l2 with count := count } = oneM (msgOf m) count.val := by rw [← e, ← e2]; rfl
  rw [this]
  exact oneM_ok _ _ hl hc

theorem _root_.Refine.Aggregate.MessageListOk.«at» {l : MessageList} (h : MessageListOk l) {i : ℕ} (hi : i < l.count.val) :
    RunAt (packedOf l).code ((packedOf l).starts.getD i 0) ((messagesOf l).getD i []) ∧ ((messagesOf l).getD i []).length ≤ 207 := by
  have hi' : i < (messagesOf l).length := by simpa using hi
  refine ⟨PackedList.Ok.run h i hi', (PackedList.Ok.fits h).2 _ ?_⟩
  rw [List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

theorem start_cases (l : MessageList) (i : Usize) : MessageList.start l i ⦃ r =>
    (r = none ∧ l.count.val ≤ i.val) ∨
      ∃ s, r = some s ∧ i.val < l.count.val ∧ s.val = (packedOf l).starts.getD i.val 0 ⦄ := by
  refine spec_mono (start_spec l i) fun r e => ?_
  split_ifs at e with c
  · cases r with
    | none => simp at e
    | some s => exact .inr ⟨s, rfl, c, by simpa using e⟩
  · exact .inl ⟨by simpa using e, by omega⟩

@[step] theorem message_spec (l : MessageList) (i : Usize) (h : MessageListOk l) :
    MessageList.message l i ⦃ r => r.map msgOf = (messagesOf l)[i.val]? ∧ ∀ m ∈ r, MessageOk m ⦄ := by
  unfold MessageList.message
  refine spec_bind (start_cases l i) ?_
  rintro _ (⟨rfl, c⟩ | ⟨s, rfl, c, e⟩)
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, c]
  · obtain ⟨h1, h2⟩ := h.at c
    rw [← e] at h1
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    refine spec_bind (run_spec l s _ h1 h2) ?_
    rintro ⟨len, body⟩ ⟨e1, e2⟩
    refine spec_bind (again_spec len body _ h2 e1 e2) fun f ⟨f1, f2⟩ => (spec_ok _).2 ?_
    have hi' : i.val < (messagesOf l).length := by simpa using c
    rw [List.getD_eq_getElem _ _ hi'] at f2
    simp [f1, f2, List.getElem?_eq_getElem hi']

@[step] theorem picked_spec (l : MessageList) (places : Slice Usize) (h : MessageListOk l)
    (hp : places.length < 2 ^ 16) : MessageList.picked l places ⦃ r =>
      match r with
      | some x => (∀ p ∈ nats places.val, p < l.count.val) ∧ MessageListOk x ∧
          messagesOf x = (nats places.val).map fun p => (messagesOf l).getD p []
      | none => ∃ p ∈ nats places.val, l.count.val ≤ p ⦄ := by
  unfold MessageList.picked MessageList.picked_loop
  step as ⟨l0, h0⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  refine Rust.yields_loop _ places.val (fun pre x => (∀ p ∈ nats pre, p < l.count.val) ∧
    Building (packedOf x) ((nats pre).map fun p => (messagesOf l).getD p [])) _ ?_ ?_ (Rust.yields_slice_zero places)
    [] l0 rfl ⟨by simp [nats], h0 ▸ building_empty⟩
  · rintro s s' x e ⟨i1, i2⟩
    unfold MessageList.picked_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, i1, listedOk_of (hy ▸ i2.ended)⟩
  · rintro pre p rest s s' x hall e ⟨i1, i2⟩
    unfold MessageList.picked_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (start_cases l p) ?_
    rintro _ (⟨rfl, c⟩ | ⟨t, rfl, c, et⟩)
    · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, p.val, by simp [hall, nats], c⟩)
    · obtain ⟨h1, h2⟩ := h.at c
      rw [← et] at h1
      have hf : t.val + 1 + nw ((messagesOf l).getD p.val []).length ≤ l.code.val.length := by simpa [packedOf] using h1.fits
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      refine spec_bind (run_spec l t _ h1 h2) ?_
      rintro ⟨len, body⟩ ⟨e1, -⟩
      replace e1 : len.val = ((messagesOf l).getD p.val []).length := e1
      step as ⟨a, ha⟩
      step as ⟨w, hw, hw'⟩
      have hn : ((nats pre).map fun p => (messagesOf l).getD p []).length + 1 < 2 ^ 16 := by
        have : places.val.length < 2 ^ 16 := hp
        rw [hall] at this
        simp at this ⊢
        omega
      refine spec_bind (push_spec x len w places.len _ i2 hn (by omega) (by rw [e1]; scalar_tac) (by scalar_tac))
        fun y hy => (spec_ok _).2 (.inl ⟨y, rfl, ?_, ?_⟩)
      · rw [nats_snoc]
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact i1 q hq
        · rw [List.mem_singleton.1 hq]; exact c
      · rw [hy, nats_snoc, List.map_append, e1]
        refine i2.push _ _ h2 hn ?_
        rw [hw, ha, show bvs (l.code.val.drop (t.val + 1)) = (packedOf l).code.drop (t.val + 1) from List.map_drop]
        exact h1.cut

end Refine.Aggregate.Messages
