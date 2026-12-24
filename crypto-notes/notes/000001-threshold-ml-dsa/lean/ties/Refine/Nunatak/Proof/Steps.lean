import Refine.Nunatak.Proof.Messages
import Refine.Nunatak.Proof.Wipe
/-! # The steps of an attempt -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak

theorem fits_of {i : Signer} {S : Setting} {L : Link} {k b h} (hk : HoldsKey i S k) (hb : HoldsBatch i S L b)
    (hh : HoldsAttempt i S h) : Fits k b h := by
  refine ⟨hk.pk.1, hk.own.1.length, hk.common.1.length, hk.own.2.length, hk.common.2.length, hk.t0.length, hb.tags.1,
    hb.masks.1, hh.rounding.length, hh.eta.length, hh.masked.length, fun j hj => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact ⟨hh.own.xi.length, hh.own.dither.length, hh.own.mask.length, hh.own.xi2.length⟩
  · exact ⟨hh.common.xi.length, hh.common.dither.length, hh.common.mask.length, hh.common.xi2.length⟩

theorem len_ne (x : Slice U8) (n : Usize) : (x.len != n) = true ↔ (bytes x.val).length ≠ n.val := by
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]; simp

theorem named1 : Named 1#u8 "1" := .inl ⟨rfl, rfl⟩
theorem named2 : Named 2#u8 "2" := .inr (.inl ⟨rfl, rfl⟩)
theorem named3 : Named 3#u8 "3" := .inr (.inr (.inl ⟨rfl, rfl⟩))
theorem named4 : Named 4#u8 "4" := .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem body1_eq (η : Eta) (y : etaMac.F) : body1 (η, y) = bitPack 4 (fun k => (η k).val) ++ fieldBytes y := rfl
theorem body2_eq (η : Eta) (y : etaMac.F) (hi : Vec 6 (Fin (2 ^ 16))) :
    body2 (η, y, hi) = body1 (η, y) ++ bitPack 16 fun k => (hi k).val := rfl
theorem body3_eq (v : ModPair) (τ : Tag) : body3 (v, τ) =
    bitPack 23 (fun k => (v.2 k).val) ++ bitPack 23 (fun i => (v.1 i).val) ++ tagBytes τ := rfl
theorem rev0 : (0 : Signer).rev = 1 := rfl
theorem rev1 : (1 : Signer).rev = 0 := rfl
theorem close_label : bytes (Array.to_slice (Array.make 18#usize [110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8,
    47#u8, 115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 99#u8, 108#u8, 111#u8, 115#u8, 101#u8])).val =
    ascii ("nunatak/sign-" ++ "close") := by decide
theorem skip_label : bytes (Array.to_slice (Array.make 17#usize [110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8,
    47#u8, 115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 115#u8, 107#u8, 105#u8, 112#u8])).val =
    ascii ("nunatak/sign-" ++ "skip") := by decide

theorem head_flag (x : Slice U8) (n : Usize) (c : U8) (hn : 0 < n.val) :
    (if x.len = n then do let i ← Slice.index_usize x 0#usize; ok (decide (i = c)) else ok false) ⦃ (r : Bool) =>
      r = true ↔ (bytes x.val).length = n.val ∧ (bytes x.val).head? = some (byte c) ⦄ := by
  split
  · rename_i h
    have h : x.val.length = n.val := by rw [← h]; simp
    step as ⟨i, hi⟩
    obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos (h ▸ hn : 0 < x.val.length)
    simp only [e, List.getElem_cons_zero] at hi
    simp [← h, e, hi, byte_injective.eq_iff]
  · rename_i h
    have h : x.val.length ≠ n.val := fun e => h (by rw [UScalar.eq_equiv]; simpa using e)
    simp [h]

/-- The η of messages 1 and 2. -/
theorem eta_of {o : alloc.vec.Vec U32} {x : Bytes} (h : nats o.val = List.ofFn fun k : Fin (6 * 256) => bitsAt 4 x 0 k) :
    Below 16 o.deref.val fun k : Fin (6 * 256) => (bitsAt 4 x 0 k : ZMod 16) := by
  rw [deref_val]; exact below_of_nats h fun i => bitsAt_lt ..

section
variable [nunatak.Ext] {S : Setting} {L : Link} (hL : Macs L.mac)

/-- The head of messages 1 and 2: η and its tag. -/
theorem head_spec {β : Type} (i : Signer) (h : online.Held) (n : Usize) (hh : HoldsAttempt i S h)
    (next : alloc.vec.Vec U8 → Result β) (post : β → Prop)
    (hn : ∀ r, bytes r.val = body1 (S.r.eta i, (S.r.tag i).2.2) → next r ⦃ post ⦄) :
    (do let v ← online.widen h.eta.deref
        let body1 ← online.pack v.deref online.NIBBLE (alloc.vec.Vec.with_capacity U8 n)
        let a ← tags.field_bytes h.eta_tag
        let s2 ← Std.lift (Array.to_slice a)
        let r ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s2
        next r) ⦃ post ⦄ := by
  have := usize_room
  step as ⟨v, hv⟩
  step with pack_at v _ (alloc.vec.Vec.with_capacity U8 n) _ 4 nibble_val (by rw [hv, deref_val]; exact hh.eta)
    (fun i => ZMod.val_lt _) (by norm_num) (by simp) as ⟨b1, hb1⟩
  have l1 : b1.val.length = 768 := by rw [← bytes_length, hb1]; simp
  step as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok]
  step with extend_spec b1 a.to_slice (by simp; omega) as ⟨r, hr⟩
  refine hn r ?_
  rw [hr, bytes_append, hb1, Array.val_to_slice, ha, hh.tags.2.2, body1_eq, capacity_val, bytes_nil, List.nil_append]

include hL

theorem start_spec (k b h) (f : Slice U8) (hk : HoldsKey 0 S k) (hb : HoldsBatch 0 S L b) (hh : HoldsAttempt 0 S h)
    (hf : f.val.length < 2 ^ 30) :
    let log := header (bytes b.sid.val) h.attempt.val (bytes f.val)
    online.start k b h f ⦃ r => ∃ y out, r = .Ok (y, out) ∧ bytes out.val = step1 S L log ∧
      IsStarted S y (log ++ step1 S L log) (bytes f.val) ∧ Matches y.at k b ⦄ := by
  intro log
  have := usize_room
  unfold online.start
  simp only [wiped_new, wiped_read, bind_tc_ok]
  rw [fits_eq, bind_tc_ok, if_pos (decide_eq_true (fits_of hk hb hh))]
  step with hash_mu_spec k f S.a S.t hk.pk as ⟨mu, hmu⟩
  step as ⟨t, ht⟩
  have lt : t.bytes.val.length = 76 + f.val.length := by rw [← bytes_length, ht]; simp
  step as ⟨i, hi⟩
  refine head_spec 0 h i hh _ _ fun b2 hb2 => ?_
  have l2 : b2.val.length = 800 := by rw [← bytes_length, hb2]; simp
  step with send_spec L hL t _ _ b2 _ hb.link named1 (by omega) as ⟨m, t', hm, ht'⟩
  rw [ht, hb2] at hm
  rw [ht, hm] at ht'
  exact ⟨_, _, rfl, hm, ⟨⟨ht', hh⟩, hmu⟩, rfl, rfl⟩

theorem check_start_spec (key sid n) (f x : Slice U8) (hk : bytes key.val = L.key) (hf : f.val.length < 2 ^ 30) :
    online.check_start key sid n f x ⦃ r => Gives r (if x.val.length ≠ 832 then .error .Malformed else
      if ¬ L.Sealed "1" (header (bytes sid.val) n.val (bytes f.val)) (bytes x.val) then .error .Mac else .ok ()) fun _ _ => True ⦄ := by
  have := usize_room
  unfold online.check_start
  step as ⟨m, hm⟩
  split
  · rename_i h1
    rw [len_ne, hm, bytes_length] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, hm, bytes_length] at h1
  rw [if_neg h1]
  have hx : x.val.length = 832 := by simpa using h1
  step as ⟨t, ht⟩
  have lt : t.bytes.val.length = 76 + f.val.length := by rw [← bytes_length, ht]; simp
  step with take_spec L hL t _ _ x _ hk named1 (by omega) (by omega) as ⟨b1, t1, hb1, ht1⟩
  rw [ht] at hb1
  split
  · rename_i h2; rw [if_neg (not_not.2 (hb1.1 h2))]; simp [Gives]
  · rename_i h2; rw [if_pos (mt hb1.2 h2)]; simp [Gives]
theorem answer_spec (k b h) (f x : Slice U8) (hk : HoldsKey 1 S k) (hb : HoldsBatch 1 S L b) (hh : HoldsAttempt 1 S h)
    (hf : f.val.length < 2 ^ 30) :
    let log := header (bytes b.sid.val) h.attempt.val (bytes f.val)
    online.answer k b h f x ⦃ r => Gives r (step2 S L log (bytes f.val) (bytes x.val)) fun y z =>
      bytes y.2.val = z.2 ∧ IsAnswered S y.1 (log ++ bytes x.val ++ z.2) z.1 ∧ Matches y.1.at k b ⦄ := by
  intro log
  have := usize_room
  unfold online.answer step2
  simp only [wiped_new, wiped_read, bind_tc_ok]
  rw [fits_eq, bind_tc_ok, if_pos (decide_eq_true (fits_of hk hb hh))]
  step as ⟨n, hn⟩
  split
  · rename_i h1
    rw [len_ne, hn] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, hn] at h1
  rw [if_neg h1]
  have hx : x.val.length = 832 := by simpa using h1
  step as ⟨t, ht⟩
  have lt : t.bytes.val.length = 76 + f.val.length := by rw [← bytes_length, ht]; simp
  step with take_spec L hL t _ _ x _ hb.link named1 (by omega) (by omega) as ⟨b1, t1, hb1, ht1⟩
  rw [ht] at hb1 ht1
  have lt1 : t1.bytes.val.length = 76 + f.val.length + 832 := by rw [← bytes_length, ht1]; simp [hx]
  split
  swap
  · rename_i h2
    rw [if_pos (mt hb1.2 h2)]; simp [Gives]
  rename_i h2
  rw [if_neg (not_not.2 (hb1.1 h2))]
  step with unpack_at x 0#usize _ _ (6 * 256) 4 0 commit_len nibble_val rfl (by norm_num) (by omega) as ⟨o, ho⟩
  have ho' := eta_of ho
  have hkey := hh.keys.2.2
  rw [rev1] at hkey
  rcases he : h.eta_key with ⟨g, g1⟩
  rw [he] at hkey
  simp only [Std.uncurry_apply_pair]
  step with eta_passes_spec g g1 _ x _ ho' (by omega) as ⟨b2, hb2⟩
  replace hb2 : b2 = true ↔ (read1 (bytes x.val)).2 = etaMac.tag (S.r.key 0).2.2 (read1 (bytes x.val)).1 := by
    rw [← hkey]; exact hb2
  split
  swap
  · rename_i h3
    rw [if_pos (show (read1 (bytes x.val)).2 ≠ _ from mt hb2.2 h3)]; simp [Gives]
  rename_i h3
  rw [if_neg (show ¬ (read1 (bytes x.val)).2 ≠ _ from not_not.2 (hb2.1 h3))]
  step with unmask_spec h.masked.deref h.eta.deref _ _ _ _ (by rw [deref_val]; exact hh.masked)
    (by rw [deref_val]; exact hh.eta) ho' as ⟨w1, hw1⟩
  rw [sub_right_comm] at hw1
  step with hash_mu_spec k f S.a S.t hk.pk as ⟨mu, hmu⟩
  step with challenge_of_spec mu w1.deref _ (by rw [deref_val]; exact hw1) as ⟨ct, c, _, hc⟩
  rw [hmu] at hc
  step with transform_spec c _ hc as ⟨ch, hch⟩
  step with responses_spec 1 S k h ch _ hk hh hch as ⟨own, hown⟩
  step as ⟨i2, hi2⟩
  refine head_spec 1 h i2 hh _ _ fun b2 hb2 => ?_
  have l2 : b2.val.length = 800 := by rw [← bytes_length, hb2]; simp
  simp only [first_of, bind_tc_ok]
  step with tops_spec (own.commit.val[0]!).deref _ (by rw [deref_val]; exact hown.1.2) as ⟨v2, hv2⟩
  step with pack_at v2 _ b2 _ 16 early_bits hv2 (fun i => Fin.isLt _) (by norm_num) (by omega) as ⟨b3, hb3⟩
  rw [hb2, ← body2_eq] at hb3
  have l3 : b3.val.length = 3872 := by rw [← bytes_length, hb3]; simp
  step with send_spec L hL t1 _ _ b3 _ hb.link named2 (by omega) as ⟨m, t', hm, ht'⟩
  rw [ht1, hb3] at hm
  rw [ht1, hm] at ht'
  exact ⟨hm, ⟨⟨ht', hh⟩, hc, hw1, hown⟩, rfl, rfl⟩

theorem notice_spec (p : String) (key : Std.Array U8 32#usize) (l : Slice U8) (log : alloc.vec.Vec U8) (x : Slice U8)
    (hk : bytes key.val = L.key) (hl : bytes l.val = ascii ("nunatak/sign-" ++ p)) :
    (if x.len != online.MAC_BYTES then ok (.Err Abort.Malformed) else do
      let s ← Std.lift l
      let a ← hash.mac key s log.deref
      let b1 ← online.same_mac a x
      if b1 then ok (.Ok ()) else ok (.Err Abort.Mac) : Result (core.result.Result Unit Abort)) ⦃ r =>
      Gives r (notice L p (bytes log.val) (bytes x.val)) fun _ _ => True ⦄ := by
  unfold notice
  split
  · rename_i h1
    rw [len_ne, mac_bytes] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, mac_bytes] at h1
  rw [if_neg h1]
  simp only [Std.lift, bind_tc_ok]
  step with hash_mac_spec L hL key l log.deref p hk hl as ⟨a, ha⟩
  step with same_mac_spec a x (by simpa using h1) as ⟨b, hb⟩
  rw [ha, deref_val] at hb
  split
  · rename_i h2
    rw [if_neg (not_not.2 (hb.1 h2))]; simp [Gives]
  · rename_i h2
    rw [if_pos (mt hb.2 h2)]; simp [Gives]

theorem close_spec (k b) (y : online.Answered) (x : Slice U8) (hk : bytes b.mac_key.val = L.key) :
    online.close k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (notice L "close" (bytes y.at.log.bytes.val) (bytes x.val))) fun _ _ => True ⦄ := by
  unfold online.close ifMatches
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  · rw [if_pos (decide_eq_true hm), if_pos hm]
    exact notice_spec hL _ _ _ _ x hk close_label
  · simp [hm, Gives]

theorem skipped_spec (k b) (y : online.Opened) (x : Slice U8) (hk : bytes b.mac_key.val = L.key) :
    online.skipped k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (notice L "skip" (bytes y.at.log.bytes.val) (bytes x.val))) fun _ _ => True ⦄ := by
  unfold online.skipped ifMatches
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  · rw [if_pos (decide_eq_true hm), if_pos hm]
    exact notice_spec hL _ _ _ _ x hk skip_label
  · simp [hm, Gives]

theorem skip_spec (k b) (y : online.Answered) (x : Slice U8) (hk : bytes b.mac_key.val = L.key)
    (hl : y.at.log.bytes.val.length < 2 ^ 30 + 2 ^ 16) : online.skip k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (skipOf L (bytes y.at.log.bytes.val) (bytes x.val))) fun y' z => bytes y'.val = z ⦄ := by
  have := usize_room
  unfold online.skip ifMatches skipOf
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  swap
  · simp [hm, Gives]
  rw [if_pos (decide_eq_true hm), if_pos hm]
  step as ⟨n, hn⟩
  split
  · rename_i h1
    rw [len_ne, hn] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, hn] at h1
  rw [if_neg h1]
  have hx : x.val.length = 8155 := by simpa using h1
  step with take_spec L hL y.at.log _ _ x _ hk named3 (by omega) (by omega) as ⟨b1, t1, hb1, ht1⟩
  split
  swap
  · rename_i h2
    rw [if_pos (mt hb1.2 h2)]; simp [Gives]
  rename_i h2
  rw [if_neg (not_not.2 (hb1.1 h2))]
  simp only [Std.lift, bind_tc_ok]
  step with hash_mac_spec L hL _ _ t1.bytes.deref _ hk skip_label as ⟨a, ha⟩
  step as ⟨v, hv⟩
  show bytes v.val = _
  rw [hv, Array.val_to_slice, ha, deref_val, ht1]

theorem open_spec (k b) (y : online.Started) (x : Slice U8) (log msg) (hk : HoldsKey 0 S k) (hb : HoldsBatch 0 S L b)
    (hy : IsStarted S y log msg) (hl : log.length < 2 ^ 30 + 2 ^ 16) : online.open k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step3 S L log msg (bytes x.val))) fun y' z => match y', z.1 with
        | .Closed out, none => bytes out.val = z.2
        | .Opened o out, some (ch, hi) =>
          bytes out.val = z.2 ∧ IsOpened S o (log ++ bytes x.val ++ z.2) msg ch hi ∧ Matches o.at k b
        | _, _ => False ⦄ := by
  have := usize_room
  obtain ⟨⟨ht, hh⟩, hmu⟩ := hy
  have lt : y.at.log.bytes.val.length = log.length := by rw [← bytes_length, ht]
  unfold online.open ifMatches step3
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  swap
  · simp [hm, Gives]
  rw [if_pos (decide_eq_true hm), if_pos hm]
  step as ⟨n, hn⟩
  split
  · rename_i h1
    rw [len_ne, hn] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, hn] at h1
  rw [if_neg h1]
  have hx : x.val.length = 3904 := by simpa using h1
  step with take_spec L hL y.at.log _ _ x _ hb.link named2 (by omega) (by omega) as ⟨b1, t1, hb1, ht1⟩
  rw [ht] at hb1 ht1
  have lt1 : t1.bytes.val.length = log.length + 3904 := by rw [← bytes_length, ht1]; simp [hx]
  split
  swap
  · rename_i h2
    rw [if_pos (mt hb1.2 h2)]; simp [Gives]
  rename_i h2
  rw [if_neg (not_not.2 (hb1.1 h2))]
  have := field_bytes_val
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with unpack_at x i3 _ _ (6 * 256) 16 800 commit_len early_bits (by omega) (by norm_num) (by omega) as ⟨high, hhigh⟩
  have hv : ∀ k, ((read2 (bytes x.val)).2.2 k).val = bitsAt 16 (bytes x.val) 800 k := fun k =>
    Nat.mod_eq_of_lt (bitsAt_lt ..)
  have hhigh' : Fins high.val (read2 (bytes x.val)).2.2 := hhigh.trans (congrArg _ (funext fun k => (hv k).symm))
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨b2, hb2⟩
  rw [deref_val, all_of_nats hhigh', show i5.val = 65473 by omega] at hb2
  split
  swap
  · rename_i h3
    rw [if_pos (show EarlyRule.specified.drops (read2 (bytes x.val)).2.2 from by
      obtain ⟨k, hk⟩ := not_forall.1 (mt hb2.2 h3); exact ⟨k, by omega⟩)]
    simp [Gives]
  rename_i h3
  have htop : ∀ k, ((read2 (bytes x.val)).2.2 k).val ≤ 65472 := fun k => by have := hb2.1 h3 k; omega
  rw [if_neg (show ¬ EarlyRule.specified.drops (read2 (bytes x.val)).2.2 from fun ⟨k, hk⟩ => by have := htop k; omega)]
  step with unpack_at x 0#usize _ _ (6 * 256) 4 0 commit_len nibble_val rfl (by norm_num) (by omega) as ⟨o, ho⟩
  have ho' : Below 16 o.deref.val (read2 (bytes x.val)).1 := eta_of ho
  have hkey := hh.keys.2.2
  rw [rev0] at hkey
  rcases he : y.at.held.eta_key with ⟨g, g1⟩
  rw [he] at hkey
  simp only [Std.uncurry_apply_pair]
  step with eta_passes_spec g g1 _ x _ ho' (by omega) as ⟨b3, hb3⟩
  replace hb3 : b3 = true ↔ (read2 (bytes x.val)).2.1 = etaMac.tag (S.r.key 1).2.2 (read2 (bytes x.val)).1 := by
    rw [← hkey]; exact hb3
  split
  swap
  · rename_i h4
    rw [if_pos (mt hb3.2 h4)]; simp [Gives]
  rename_i h4
  rw [if_neg (not_not.2 (hb3.1 h4))]
  step with unmask_spec y.at.held.masked.deref y.at.held.eta.deref _ _ _ _ (by rw [deref_val]; exact hh.masked)
    (by rw [deref_val]; exact hh.eta) ho' as ⟨w1, hw1⟩
  step with challenge_of_spec y.mu w1.deref _ (by rw [deref_val]; exact hw1) as ⟨ct, c, hct, hc⟩
  rw [hmu] at hc hct
  set ch := challengeAt (muOf S.a S.t msg) (S.r.maskedW1 - S.r.eta 0 - (read2 (bytes x.val)).1) with hch
  step with transform_spec c _ hc as ⟨chat, hchat⟩
  step with responses_spec 0 S k y.at.held chat _ hk hh hchat as ⟨own, hown⟩
  step with times_t0_spec k chat S.t _ hk.t0 hchat as ⟨v, hv⟩
  step with early_spec own high.deref w1.deref v.deref S.t ch.2.2 _ _ _ ch.1 hown.1.2 hown.2.2
    (by rw [deref_val]; exact hhigh') htop (by rw [deref_val]; exact hw1) (by rw [deref_val]; exact hv) hc.2 as ⟨b4, hb4⟩
  split
  · rename_i h5
    rw [if_pos (show EarlyRule.specified.opens S.t ch.2.2 ch.1 ((S.v ch.2.2 0).2 + (S.v ch.2.2 2).2) _ from hb4.1 h5)]
    step with plus_spec _ _ hh.tags.1 hh.tags.2.1 as ⟨a, ha⟩
    step with combine_spec c b.key_tags.deref hc (U := S.r.batch.keyTag 0) (by rw [deref_val]; exact hb.tags) as ⟨a1, ha1⟩
    step with plus_spec _ _ ha ha1 as ⟨tau, htau⟩
    step as ⟨i6, hi6⟩
    simp only [first_of, bind_tc_ok]
    step with pack_at _ _ (alloc.vec.Vec.with_capacity U8 i6) _ 23 wide_val hown.1.2
      (fun i => (ZMod.val_lt _).trans (by norm_num [q])) (by norm_num) (by simp) as ⟨p1, hp1⟩
    have l1 : p1.val.length = 4416 := by rw [← bytes_length, hp1]; simp
    step with pack_at _ _ p1 _ 23 wide_val hown.1.1
      (fun i => (ZMod.val_lt _).trans (by norm_num [q])) (by norm_num) (by omega) as ⟨p2, hp2⟩
    have l2 : p2.val.length = 8096 := by rw [← bytes_length, hp2]; simp [l1]
    step with encode_spec tau p2 htau (by omega) as ⟨p3, hp3⟩
    have l3 : p3.val.length = 8123 := by rw [← bytes_length, hp3]; simp [l2]
    replace hp3 : bytes p3.val = body3 (S.v ch.2.2 0, proverTag S.r ch.2.2 0) := by
      rw [hp3, hp2, hp1, capacity_val, bytes_nil, List.nil_append, body3_eq]; congr 1
    step with send_spec L hL t1 _ _ p3 _ hb.link named3 (by omega) as ⟨m, t', hm', ht'⟩
    rw [ht1, hp3] at hm'
    rw [ht1, hm'] at ht'
    exact ⟨hm', ⟨⟨ht', hh⟩, hmu, rfl, hct, hc, hw1, hhigh', hown⟩, hm⟩
  · rename_i h5
    rw [if_neg (show ¬ EarlyRule.specified.opens S.t ch.2.2 ch.1 ((S.v ch.2.2 0).2 + (S.v ch.2.2 2).2) _ from
      mt hb4.2 h5)]
    simp only [Std.lift, bind_tc_ok]
    step with hash_mac_spec L hL _ _ t1.bytes.deref _ hb.link close_label as ⟨a, ha⟩
    step with to_vec_spec a.to_slice as ⟨v1, hv1⟩
    show bytes v1.val = _
    rw [hv1, Array.val_to_slice, ha, deref_val, ht1]

theorem test_spec (k b) (y : online.Answered) (x : Slice U8) (log ch) (hk : HoldsKey 1 S k) (hb : HoldsBatch 1 S L b)
    (hy : IsAnswered S y log ch) (hl : log.length < 2 ^ 30 + 2 ^ 16) : online.test k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step4 S L log ch (bytes x.val))) fun y' z => y'.1 = z.1 ∧ bytes y'.2.val = z.2 ⦄ := by
  have := usize_room
  obtain ⟨⟨ht, hh⟩, hc, hw1, hown⟩ := hy
  have lt : y.at.log.bytes.val.length = log.length := by rw [← bytes_length, ht]
  unfold online.test ifMatches step4
  simp only [wiped_new, wiped_read, bind_tc_ok]
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  swap
  · simp [hm, Gives]
  rw [if_pos (decide_eq_true hm), if_pos hm]
  step as ⟨n, hn⟩
  split
  · rename_i h1
    rw [len_ne, hn] at h1
    rw [if_pos h1]; simp [Gives]
  rename_i h1
  rw [len_ne, hn] at h1
  rw [if_neg h1]
  have hx : x.val.length = 8155 := by simpa using h1
  step with take_spec L hL y.at.log _ _ x _ hb.link named3 (by omega) (by omega) as ⟨b1, t1, hb1, ht1⟩
  rw [ht] at hb1 ht1
  have lt1 : t1.bytes.val.length = log.length + 8155 := by rw [← bytes_length, ht1]; simp [hx]
  split
  swap
  · rename_i h2
    rw [if_pos (mt hb1.2 h2)]; simp [Gives]
  rename_i h2
  rw [if_neg (not_not.2 (hb1.1 h2))]
  step with opening_spec x (by omega) as ⟨r, hr⟩
  cases h3 : read3 (bytes x.val) with
  | none =>
    simp only [h3] at hr
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Gives,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some m =>
    simp only [h3] at hr
    obtain ⟨o, rfl, ho, hτ⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with expected_spec 1 S L b y.at.held y.c o _ _ hb hh hc ho as ⟨a, ha⟩
    step as ⟨b2, hb2⟩
    rw [hτ.inj ha, rev1] at hb2
    split
    swap
    · rename_i h4
      rw [if_pos (mt hb2.2 h4)]; simp [Gives]
    rename_i h4
    rw [if_neg (not_not.2 (hb2.1 h4))]
    step with sum_spec o.nonce.deref y.own.nonce _ _ _ (by rw [deref_val]; exact ho.1) hown.1.1 hown.2.1 as ⟨psi, hpsi⟩
    step with sum_spec o.commit.deref y.own.commit _ _ _ (by rw [deref_val]; exact ho.2) hown.1.2 hown.2.2 as ⟨psi2, hpsi2⟩
    step with transform_spec y.c _ hc as ⟨chat, hchat⟩
    step with times_t0_spec k chat S.t _ hk.t0 hchat as ⟨v, hv⟩
    step with passes_spec psi.deref psi2.deref y.w1.deref v.deref S.t ch.2.2 _ _ _ (by rw [deref_val]; exact hpsi)
      (by rw [deref_val]; exact hpsi2) (by rw [deref_val]; exact hw1) (by rw [deref_val]; exact hv) hc.2 as ⟨pass, hpass⟩
    replace hpass : pass = true ↔ Passes S.t ch.2.2 (ch.1, (m.1 + S.v ch.2.2 1 + S.v ch.2.2 2).2,
      (m.1 + S.v ch.2.2 1 + S.v ch.2.2 2).1) := hpass
    cases pass with
    | true =>
      rw [if_pos (hpass.1 rfl), if_pos rfl]
      step with release_spec S L b y.at.held y.own y.c _ hb hh hown hc as ⟨body, hbody⟩
      have l1 : body.val.length = 6972 := by rw [← bytes_length, hbody, body4_length]
      step with send_spec L hL t1 _ _ body _ hb.link named4 (by omega) as ⟨m', t', hm', _⟩
      rw [ht1, hbody] at hm'
      exact ⟨rfl, hm'⟩
    | false =>
      rw [if_neg (mt hpass.2 (by simp)), if_neg (by simp)]
      simp only [Std.lift, bind_tc_ok]
      generalize hbody : alloc.slice.Slice.into_vec (Array.make 1#usize [0#u8]).to_slice = body
      have e : body.val = [0#u8] := by rw [← hbody]; simp [alloc.slice.Slice.into_vec]
      step with send_spec L hL t1 _ _ body _ hb.link named4 (by rw [e]; simp; omega) as ⟨m', t', hm', _⟩
      rw [ht1, e] at hm'
      exact ⟨rfl, hm'⟩

theorem finish_spec (k b) (y : online.Opened) (x : Slice U8) (log msg ch hi) (hk : HoldsKey 0 S k)
    (hb : HoldsBatch 0 S L b) (hy : IsOpened S y log msg ch hi) (hl : log.length < 2 ^ 30 + 2 ^ 16) :
    online.finish k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step5 S L log msg ch hi (bytes x.val))) fun y' z => y'.map (bytes ·.val) = z ⦄ := by
  have := usize_room
  obtain ⟨⟨ht, hh⟩, hmu, hch, hct, hc, hw1, hhigh, hown⟩ := hy
  have lt : y.at.log.bytes.val.length = log.length := by rw [← bytes_length, ht]
  unfold online.finish ifMatches step5
  simp only [wiped_new, wiped_read, bind_tc_ok]
  rw [matches_eq, bind_tc_ok]
  by_cases hm : Matches y.at k b
  swap
  · simp [hm, Gives]
  rw [if_pos (decide_eq_true hm), if_pos hm]
  step as ⟨n1, hn1⟩
  step with head_flag x n1 1#u8 (by omega) as ⟨rel, hrel⟩
  step as ⟨n2, hn2⟩
  step with head_flag x n2 0#u8 (by omega) as ⟨rej, hrej⟩
  rw [hn1] at hrel
  rw [hn2] at hrej
  replace hrel : rel = true ↔ (bytes x.val).length = 7004 ∧ (bytes x.val).head? = some 1 := hrel
  replace hrej : rej = true ↔ (bytes x.val).length = 33 ∧ (bytes x.val).head? = some 0 := hrej
  cases rel with
  | false =>
    cases rej with
    | false =>
      rw [if_pos (not_or.2 ⟨mt hrel.2 (by simp), mt hrej.2 (by simp)⟩)]
      simp [Gives]
    | true =>
      have hx : x.val.length = 33 := by simpa using (hrej.1 rfl).1
      rw [if_neg (not_not.2 (Or.inr (hrej.1 rfl)))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with take_spec L hL y.at.log _ _ x _ hb.link named4 (by omega) (by omega) as ⟨b1, t1, hb1, _⟩
      rw [ht] at hb1
      split
      · rename_i h2
        rw [if_neg (not_not.2 (hb1.1 h2)), if_pos (hrej.1 rfl).1]; simp [Gives]
      · rename_i h2
        rw [if_pos (mt hb1.2 h2)]; simp [Gives]
  | true =>
    have hx : x.val.length = 7004 := by simpa using (hrel.1 rfl).1
    obtain rfl : rej = false := by
      cases rej
      · rfl
      · have := (hrej.1 rfl).1; rw [bytes_length] at this; omega
    rw [if_neg (not_not.2 (Or.inl (hrel.1 rfl)))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with take_spec L hL y.at.log _ _ x _ hb.link named4 (by omega) (by omega) as ⟨b1, t1, hb1, _⟩
    rw [ht] at hb1
    split
    swap
    · rename_i h2
      rw [if_pos (mt hb1.2 h2)]; simp [Gives]
    rename_i h2
    rw [if_neg (not_not.2 (hb1.1 h2)), if_neg (show ¬ (bytes x.val).length = 33 by rw [bytes_length]; omega)]
    step with released_values_spec x y.high.deref hi (by rw [deref_val]; exact hhigh) (by omega) as ⟨r, hr⟩
    cases h3 : read4 hi (bytes x.val) with
    | none =>
      simp only [h3] at hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch, Gives,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some m =>
      simp only [h3] at hr
      obtain ⟨o, rfl, ho, hτ, hu, hmask, hrange⟩ := hr
      obtain ⟨lo, psi, τ, u, mask⟩ := m
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at ho hτ hu hmask hrange ⊢
      step with expected_spec 0 S L b y.at.held y.c o _ _ hb hh hc ho as ⟨a, ha⟩
      step as ⟨b2, hb2⟩
      rw [hτ.inj ha, rev0] at hb2
      split
      swap
      · rename_i h4
        rw [if_pos (mt hb2.2 h4)]; simp [Gives]
      rename_i h4
      rw [if_neg (not_not.2 (hb2.1 h4))]
      step with sum_spec o.nonce.deref y.own.nonce _ _ _ (by rw [deref_val]; exact ho.1) hown.1.1 hown.2.1 as ⟨p, hp⟩
      step with sum_spec o.commit.deref y.own.commit _ _ _ (by rw [deref_val]; exact ho.2) hown.1.2 hown.2.2 as ⟨p2, hp2⟩
      set sum := S.v ch.2.2 0 + (psi, joinBits hi lo) + S.v ch.2.2 2 with hsum
      replace hp : Below q p.deref.val sum.1 := by rw [deref_val, hsum, add_comm (S.v ch.2.2 0)]; exact hp
      replace hp2 : Below q p2.deref.val sum.2 := by rw [deref_val, hsum, add_comm (S.v ch.2.2 0)]; exact hp2
      step with transform_spec y.c _ hc as ⟨chat, hchat⟩
      step with times_t0_spec k chat S.t _ hk.t0 hchat as ⟨v, hv⟩
      step with passes_spec p.deref p2.deref y.w1.deref v.deref S.t ch.2.2 _ _ _ hp hp2
        (by rw [deref_val]; exact hw1) (by rw [deref_val]; exact hv) hc.2 as ⟨pass, hpass⟩
      split
      swap
      · rename_i h5
        rw [if_neg fun h => h5 (hpass.2 h.1)]; simp [Gives]
      rename_i h5
      step with response_spec S p.deref y.at.held o _ u mask hp hh hu hmask hrange as ⟨z, hz, hzz⟩
      cases z with
      | none => rw [if_neg fun h => by simpa using hz.2 h.2.1]; simp [Gives]
      | some z =>
        rw [if_congr ((and_iff_right (hpass.1 h5)).trans (and_iff_right (hz.1 rfl))) rfl rfl]
        exact signature_spec k y.mu y.c_tilde z y.w1.deref S.a S.t msg ch _ hk.pk hmu hch hct
          (by rw [deref_val]; exact hw1) (by rw [assemble_z]; exact hzz z rfl) (assemble_ct ..) (assemble_h _ _ _ _ _ _ _ _ _)

end

theorem steps [nunatak.Ext] (S : Setting) (L : Link) (h : Macs L.mac) : Steps S L where
  unfit k b hd f x hf := by
    unfold online.start online.answer
    simp [fits_eq, hf]
  order k b x := by
    unfold online.open online.test online.finish
    refine ⟨fun y hm => ?_, fun y hm => ?_, fun y hm => ?_⟩ <;> simp [matches_eq, hm]
  start := start_spec h
  checkStart := check_start_spec h
  answer := answer_spec h
  «open» := open_spec h
  test := test_spec h
  finish := finish_spec h
  close := close_spec h
  skip := skip_spec h
  skipped := skipped_spec h

end Refine.Nunatak
