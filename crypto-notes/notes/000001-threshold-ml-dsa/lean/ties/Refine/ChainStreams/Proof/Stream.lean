import Refine.ChainStreams.Proof.Read
import Refine.ChainStreams.Proof.Keeps
/-! # One stream -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

@[step] theorem min_usize (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.min.trait_default_Usize.spec x y) ?_
  rintro _ rfl; simp
@[step] theorem max_usize (x y : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = max x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.max.trait_default_Usize.spec x y) ?_
  rintro _ rfl; simp
@[step] theorem min_u64 (x y : U64) : core.cmp.Ord.min.trait_default core.cmp.OrdU64 x y ⦃ r => r.val = min x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.min.trait_default_U64.spec x y) ?_
  rintro _ rfl; simp
@[step] theorem max_u64 (x y : U64) : core.cmp.Ord.max.trait_default core.cmp.OrdU64 x y ⦃ r => r.val = max x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.max.trait_default_U64.spec x y) ?_
  rintro _ rfl; simp

theorem stream_new : streams.Stream.new ⦃ s => toStream s = {} ⦄ := by
  simp [streams.Stream.new, BTreeMapKVGlobal.new, toStream]

theorem stream_flying (s : streams.Stream) : streams.Stream.flying s ⦃ r => r.val = (toStream s).flying ⦄ := by
  unfold streams.Stream.flying Stream.flying
  cases h : s.open with
  | none => simp [toStream, h]
  | some e =>
    step as ⟨i, hi⟩
    simp [toStream, h, usize_sat_sub, hi]

theorem stream_waiting (s : streams.Stream) : streams.Stream.waiting s ⦃ r => r = (toStream s).waiting ⦄ := by
  unfold streams.Stream.waiting Stream.waiting
  cases h : s.open <;> cases hd : s.done <;> simp [toStream, h, hd]

/-- What ask gives, with the stream after it. -/
def Asks (s : Stream) (now room again : ℕ) (r : Option (RAsked × Usize × Usize) × streams.Stream) : Prop :=
  match s.ask now room again with
  | none => r.1 = none ∧ toStream r.2 = s
  | some x => ∃ y, r.1 = some y ∧ x = (toStream r.2, toAsked y.1, y.2.1.val, y.2.2.val)

theorem chunks_le {n k : ℕ} (h : n ≤ k * chunk) : chunks n ≤ k := by
  unfold chunks chunk at *; omega

theorem stream_ask (w : Words64) (hB : B < 2 ^ 32) (s : streams.Stream) (now : U64) (room again : Usize) (h : (toStream s).Good B)
    (hw : (toStream s).waiting) (hr : room.val ≤ 255 * chunk) (_ha : again.val < 2 ^ 40) :
    streams.Stream.ask s now room again ⦃ r => Asks (toStream s) now.val room.val again.val r ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have hc : chunk = 65536 := rfl
  unfold streams.Stream.ask
  refine spec_bind (Pₘ := fun r => r.1 = s.open ∧ r.2.val = (toStream s).upTo.getD (toStream s).held.length ∧ r.2.val ≤ B) ?_ ?_
  · have h1 := h.held.2.1
    have h2 := h.most
    cases c : s.open with
    | none => simpa [toStream, c] using h1
    | some e => simp [Stream.waiting, toStream, c] at hw h2 ⊢; omega
  rintro ⟨_, place⟩ ⟨rfl, hp, hB'⟩
  dsimp only at hp hB'
  simp only [bind_tc_ok, uncurry_apply_pair, lift]
  generalize hrest : core.num.Usize.saturating_sub s.most place = rest
  have hrest : rest.val = s.most.val - place.val := by rw [← hrest, usize_sat_sub]
  refine spec_bind (Pₘ := fun c => c.val = (if rest.val ≤ room.val then max (chunks rest.val) 1 else room.val / chunk) ∧
    c.val ≤ 255) ?_ ?_
  · split
    · rename_i c
      have c : rest.val ≤ room.val := c
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨k, hk⟩
      have := chunks_le (le_trans c hr)
      rw [if_pos c, hk, hj, hi]; exact ⟨rfl, by unfold chunks at this; simp; omega⟩
    · rename_i c
      have c : ¬ rest.val ≤ room.val := c
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      rw [if_neg c, hj, hi]; exact ⟨rfl, by rw [hc] at hr ⊢; omega⟩
  rintro count ⟨hcount, hle⟩
  have most : (toStream s).most = s.most.val := rfl
  have asked : (toStream s).asked = s.asked.val := rfl
  unfold Asks Stream.ask
  simp only [← hp, most, asked, ← hrest, ← hcount]
  split
  · rename_i c
    simp [c]
  rename_i c
  have c : count.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
  rw [if_neg c]
  have hask := h.asked.2.1
  rw [asked] at hask
  refine spec_bind (Pₘ := fun r =>
      let repeats := place.val < s.asked.val ∧ (toStream s).upTo = none
      r.2.1.val = (if repeats then (if (toStream s).yields ∧ again.val ≤ rest.val then 0 else min count.val (chunks again.val))
        else if place.val < s.asked.val then 0 else count.val) ∧
      (r.1.1.val, r.1.2.val) = (if repeats then (place.val + r.2.1.val * chunk, s.asked.val) else (toStream s).again) ∧
      r.2.2.val = if repeats then again.val - min rest.val (r.2.1.val * chunk) else again.val) ?_ ?_
  · by_cases lt : place < s.asked
    · have lt' : place.val < s.asked.val := lt
      cases c : s.open with
      | some e => simp [lt, lt', toStream, c]
      | none =>
        simp only [lt, if_true, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
        refine spec_bind (Pₘ := fun t => t.val = if (toStream s).yields ∧ again.val ≤ rest.val then 0
          else min count.val (chunks again.val)) ?_ fun t ht => ?_
        · have plain : (do let i ← streams.CHUNK
                           let i1 ← core.num.Usize.div_ceil again i
                           core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i1) ⦃ t => t.val = min count.val (chunks again.val) ⦄ := by
            step as ⟨i, hi⟩
            step as ⟨i1, hi1⟩
            step as ⟨t, ht⟩
            simp [chunks, ht, hi1, hi]
          have ys : (toStream s).yields = s.yields := rfl
          rw [ys]
          by_cases y : s.yields = true
          · rw [if_pos y]
            by_cases q : rest ≥ again
            · rw [if_pos q, if_pos ⟨y, q⟩]; simp
            · rw [if_neg q, if_neg fun d => q d.2]; exact plain
          · rw [if_neg y, if_neg fun d => y d.1]; exact plain
        have t255 : t.val ≤ 255 := by rw [ht]; split_ifs <;> omega
        step as ⟨i2, hi2⟩
        have : t.val * i2.val ≤ 255 * 65536 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have : t.val * i5.val ≤ 255 * 65536 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        refine ⟨by rw [if_pos ⟨lt', by simp [toStream, c]⟩]; exact ht, ?_⟩
        simp [lt', toStream, c, usize_sat_sub, hi7, hi6, hi5, hi4, hi3, hi2]
    · have lt' : ¬ place.val < s.asked.val := lt
      simp [lt, lt', toStream]
  rintro ⟨p, twice, left⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have htw : twice.val ≤ 255 := by rw [h1]; split_ifs <;> omega
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  have : count.val * i.val ≤ 255 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨e, he⟩
  refine spec_bind (Pₘ := fun r => r.val = if s.asked.val = 0 then now.val else s.sent.1.val) ?_ fun first hfirst => ?_
  · by_cases z : s.asked = 0#usize
    · simp [z]
    · have z' : s.asked.val ≠ 0 := fun c => z (UScalar.eq_of_val_eq c)
      rw [if_neg z, if_neg z']
      generalize s.sent = q
      obtain ⟨a, b⟩ := q
      simp
  refine spec_bind (Pₘ := fun r => r.val = if 0 < twice.val then now.val else s.leave.val) ?_ fun lv hlv => ?_
  · by_cases z : twice > 0#usize
    · rw [if_pos z, if_pos (show 0 < twice.val from z)]; simp
    · rw [if_neg z, if_neg (show ¬ 0 < twice.val from z)]; simp
  step as ⟨i2, hi2⟩
  step as ⟨i6, hi6⟩
  have : count.val * i6.val ≤ 255 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have : i8.val ≤ room.val := by
    rw [hi8, hi7, hi6, hcount]; split_ifs with c
    exacts [(Nat.min_le_left ..).trans c, (Nat.min_le_right ..).trans (Nat.div_mul_le_self ..)]
  step as ⟨i9, hi9⟩
  refine ⟨_, rfl, ?_⟩
  have c1 : (UScalar.cast .U32 place).val = place.val := by scalar_tac
  have c2 : (UScalar.cast .U8 count).val = count.val := by scalar_tac
  have c3 : (UScalar.cast .U8 twice).val = twice.val := by scalar_tac
  simp only [toAsked, c1, c2, c3, ← h1, ← h2, ← h3]
  simp [toStream, he, hi1, hi, hi2, hi9, hi8, hi7, hi6, hfirst, hlv]

theorem stream_renew (s : streams.Stream) (first now : U64) :
    streams.Stream.renew s first now ⦃ r => toStream r = (toStream s).renew first.val now.val ⦄ := by
  unfold streams.Stream.renew Stream.renew
  have e : (toStream s).sent.2 = s.sent.2.val := rfl
  rw [e]
  obtain ⟨a, b, c⟩ : ∃ a b, s.sent = (a, b) := ⟨_, _, rfl⟩
  simp only [c, uncurry_apply_pair]
  split
  · rename_i z
    have z : first.val ≤ b.val := z
    simp [z, toStream, c]
  · rename_i z
    have z : ¬ first.val ≤ b.val := z
    simp [z]

/-- The test with which a chunk ends its stream with nothing. -/
def Misfits (s : Stream) (total : ℕ) (bytes : Common.Bytes) : Prop :=
  s.most < total ∨ total < (s.held ++ bytes).length ∨ ((s.held ++ bytes).length < total ∧ bytes.length < chunk)

theorem stream_add (w : Words64) (s : streams.Stream) (total : Usize) (b : Slice U8)
    (h : s.held.val.length + b.val.length < 2 ^ 63) :
    streams.Stream.add s total b ⦃ r => r.2.ahead = s.ahead ∧
      (Misfits (toStream s) total.val (Rust.bytes b.val) → r.1 = false ∧ toStream r.2 = { toStream s with done := true, held := [] }) ∧
      (¬ Misfits (toStream s) total.val (Rust.bytes b.val) → r.1 = true ∧ toStream r.2 =
        { toStream s with held := (toStream s).held ++ Rust.bytes b.val, misses := 0,
                          done := decide (((toStream s).held ++ Rust.bytes b.val).length = total.val) }) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold streams.Stream.add Misfits
  step as ⟨next, hn⟩
  have hn : next.val = s.held.val.length + b.val.length := by simpa using hn
  have e : ((toStream s).held ++ Rust.bytes b.val).length = next.val := by simp [toStream, hn]
  have most : (toStream s).most = s.most.val := rfl
  have dec : decide (next = total) = decide (next.val = total.val) := by
    by_cases c : next = total
    · simp [c]
    · simp [c, show next.val ≠ total.val from fun z => c (UScalar.eq_of_val_eq z)]
  rw [e, most, Rust.bytes_length]
  split
  · rename_i c
    have c : s.most.val < total.val := c
    simp [c, toStream]
  rename_i c1
  have c1 : ¬ s.most.val < total.val := c1
  split
  · rename_i c
    have c : total.val < next.val := c
    simp [c, toStream]
  rename_i c2
  have c2 : ¬ total.val < next.val := c2
  split
  · rename_i c3
    have c3 : next.val < total.val := c3
    step as ⟨i, hi⟩
    split
    · rename_i c
      have c : b.val.length < chunk := by rw [← hi]; exact c
      simp [c, c3, toStream]
    · rename_i c
      have c : ¬ b.val.length < chunk := by rw [← hi]; exact c
      step as ⟨v, hv⟩
      simp [c, c1, c2, toStream, hv, dec]
  · rename_i c3
    have c3 : ¬ next.val < total.val := c3
    step as ⟨v, hv⟩
    simp [c1, c2, c3, toStream, hv, dec]

/-- The end of append: what the code's flags say of the stream s, read as the result of the specification. -/
def ending (s : Stream) (fits : Bool) : Stream × Option Common.Bytes :=
  if fits ∧ s.done then ({ s with held := [] }, some s.held) else (s, none)

/-- The chunks that wait lie at rising places, none below the end of what is held, and a chunk or more apart. -/
def Queued (k : ℕ) (ahead : List (ℕ × ℕ × Common.Bytes)) : Prop :=
  Rises ahead ∧ ∀ x ∈ ahead, chunk ∣ x.1 ∧ k ≤ x.1 ∧ x.1 < 2 ^ 40 ∧ x.2.2.length ≤ chunk

/-- What is left to do after a chunk was added: the waiting chunk that is next in place goes on. -/
def goOn (s : Stream) : Stream × Option Common.Bytes :=
  match s.ahead with
  | (place, total, bytes) :: later => if place = s.held.length then s.append total bytes later else (s, none)
  | [] => (s, none)

open Classical in
theorem append_eq (s : Stream) (total : ℕ) (bytes : Common.Bytes) (ahead) :
    s.append total bytes ahead =
      if Misfits s total bytes then ({ s with done := true, held := [], ahead }, none)
      else if (s.held ++ bytes).length = total then ({ s with done := true, held := [], misses := 0, ahead }, some (s.held ++ bytes))
      else goOn { s with held := s.held ++ bytes, misses := 0, ahead } := by
  have free : ∀ (t : Stream) a a' total bytes, Stream.append { t with ahead := a } total bytes a' = t.append total bytes a' := by
    intro t a a' total bytes
    induction a' generalizing t total bytes with
    | nil => unfold Stream.append; rfl
    | cons x a' ih =>
      unfold Stream.append
      dsimp only
      split_ifs
      · rfl
      · rfl
      · exact ih { t with held := t.held ++ bytes, misses := 0 } _ _
      · rfl
  unfold Stream.append Misfits goOn
  by_cases c : s.most < total ∨ total < (s.held ++ bytes).length ∨ ((s.held ++ bytes).length < total ∧ bytes.length < chunk)
  · rw [if_pos c, if_pos c]
  rw [if_neg c, if_neg c]
  split_ifs
  · rfl
  cases ahead with
  | nil => rfl
  | cons x later =>
    dsimp only
    split_ifs
    · exact (free { s with held := s.held ++ bytes, misses := 0 } _ _ _ _).symm
    · rfl

/-- The state of append's loop. -/
def Adding (target : Stream × Option Common.Bytes) (s : Stream) (fits more : Bool) : Prop :=
  if more then s.done = false ∧ fits = true ∧ chunk ∣ s.held.length ∧ s.held.length < 2 ^ 41 ∧ Queued s.held.length s.ahead ∧
    goOn s = target
  else ending s fits = target

theorem after_add (w : Words64) (s : streams.Stream) (total : Usize) (b : Slice U8) (hs : s.done = false) (hc : chunk ∣ s.held.val.length)
    (hl : s.held.val.length < 2 ^ 40) (hb : b.val.length ≤ chunk) (hq : Queued (s.held.val.length + 1) (toStream s).ahead) :
    streams.Stream.add s total b ⦃ r => r.2.ahead = s.ahead ∧
      Adding ((toStream s).append total.val (Rust.bytes b.val) (toStream s).ahead) (toStream r.2) r.1 (decide (¬ r.2.done)) ⦄ := by
  have c64 : chunk = 65536 := rfl
  refine spec_mono (stream_add w s total b (by omega)) ?_
  rintro ⟨fits, t⟩ ⟨h0, h1, h2⟩
  refine ⟨h0, ?_⟩
  rw [append_eq]
  have dn : t.done = (toStream t).done := rfl
  dsimp only at h1 h2 ⊢
  by_cases m : Misfits (toStream s) total.val (Rust.bytes b.val)
  · obtain ⟨rfl, e⟩ := h1 m
    simp [Adding, dn, e, m, ending]
  obtain ⟨rfl, e⟩ := h2 m
  rw [if_neg m]
  by_cases f : ((toStream s).held ++ Rust.bytes b.val).length = total.val
  · rw [if_pos f]; simp [Adding, dn, e, ending, -List.length_append, f]
  rw [if_neg f]
  have len : (toStream s).held.length = s.held.val.length := by simp [toStream]
  have full : b.val.length = chunk := by
    simp only [Misfits, List.length_append, Rust.bytes_length, not_or, not_and] at m f; omega
  have e' : toStream t = { toStream s with held := (toStream s).held ++ Rust.bytes b.val, misses := 0, done := false } := by
    rw [e]; simp [-List.length_append, f]
  have hd : t.done = false := by rw [dn, e']
  simp only [Adding, hd, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, e', List.length_append,
    Rust.bytes_length, len, full, true_and]
  refine ⟨Dvd.dvd.add hc dvd_rfl, by omega, ⟨hq.1, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hq.2 x hx
    refine ⟨h1, ?_, h3⟩
    rw [c64] at h1 hc ⊢; omega
  · congr 1; simp [toStream, hs]

theorem stream_append (w : Words64) (s : streams.Stream) (total : Usize) (b : Slice U8) (hd : s.done = false)
    (hc : chunk ∣ s.held.val.length)
    (hl : s.held.val.length < 2 ^ 40) (hb : b.val.length ≤ chunk) (hq : Queued (s.held.val.length + 1) (toStream s).ahead) :
    streams.Stream.append s total b ⦃ r =>
      (toStream r.2, toWhole r.1) = (toStream s).append total.val (Rust.bytes b.val) (toStream s).ahead ⦄ := by
  unfold streams.Stream.append
  refine spec_bind (after_add w s total b hd hc hl hb hq) ?_
  rintro ⟨fits, t⟩ ⟨-, h⟩
  generalize (toStream s).append total.val (Rust.bytes b.val) (toStream s).ahead = target at h ⊢
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun (i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, b, fits) =>
    ending (toStream ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, b⟩) fits = target) ?_ ?_
  · unfold streams.Stream.append_loop
    refine loop.spec_decr_nat (fun (_, _, _, bm, _, _, _, _, _, _, _, _, _, _, _, more) => 2 * bm.items.length + if more then 1 else 0)
      (fun (i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, b, fits, more) => Adding target (toStream ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, b⟩) fits more)
      _ _ _ ?_ h
    rintro ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, d, fits, more⟩ h
    dsimp only at h ⊢
    unfold streams.Stream.append_loop.body
    cases more with
    | false => simpa [Adding] using h
    | true =>
      simp only [Adding, if_true] at h
      obtain ⟨hd, rfl, hc, hl, hq, hg⟩ := h
      obtain rfl : d = false := hd
      have len : (toStream ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, false⟩).held.length = (alloc.vec.Vec.len v).val := by simp [toStream]
      obtain ⟨bm', e, he⟩ := remove_eq (g := fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val))
        core.core.clone.CloneGlobal core.cmp.OrdUsize reads_usize hq.1 (alloc.vec.Vec.len v)
      have hf := look_read (f := fun x : Usize => x.val) (g := fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val))
        (m := bm) (alloc.vec.Vec.len v)
      simp only [if_true, e, bind_tc_ok, uncurry_apply_pair]
      have ah : (toStream ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, false⟩).ahead =
        read (·.val) (fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val)) bm := rfl
      rw [len] at hc hl hq
      rw [ah] at hq
      cases hfound : found (fun x : Usize => x.val) bm (alloc.vec.Vec.len v) with
      | none =>
        rw [hfound] at hf
        have same := he.trans (erase_of_none hf)
        have st : toStream ⟨i, i1, v, bm', o, o1, p, i2, p1, i3, i4, lv, ys, false⟩ = toStream ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, false⟩ := by
          simp only [toStream, same]
        have ln : bm'.items.length = bm.items.length := by simpa using congrArg List.length same
        simp only [spec_ok, Adding, Bool.false_eq_true, if_false, st, ln]
        refine ⟨?_, by simp⟩
        rw [← hg, goOn, ending, if_neg (by simp [toStream])]
        split
        · rename_i x y z later c
          rw [if_neg]
          rw [len]
          exact look_eq_none.1 hf (x, y, z) (by rw [← ah, c]; simp)
        · rfl
      | some x =>
        rw [hfound] at hf
        obtain ⟨total, bytes⟩ := x
        have hm := mem_of_look hf
        obtain ⟨later, c⟩ : ∃ later, read (·.val) (fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val)) bm =
            ((alloc.vec.Vec.len v).val, total.val, Rust.bytes bytes.val) :: later := by
          obtain ⟨a, later, c⟩ := List.append_of_mem hm
          cases a with
          | nil => exact ⟨later, c⟩
          | cons y a =>
            have h1 := (hq.2 y (by rw [c]; simp)).2.1
            have h2 := (c ▸ hq.1).head ((alloc.vec.Vec.len v).val, total.val, Rust.bytes bytes.val) (by simp)
            dsimp only at h2; omega
        have gone : read (·.val) (fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val)) bm' = later := by
          rw [he, c]; exact erase_mid (a := []) (c ▸ hq.1)
        have hx := hq.2 _ hm
        have ln : bm'.items.length < bm.items.length := by
          have h1 := congrArg List.length c
          have h2 := congrArg List.length gone
          simp at h1 h2; omega
        have ah' : (toStream ⟨i, i1, v, bm', o, o1, p, i2, p1, i3, i4, lv, ys, false⟩).ahead = later := gone
        dsimp only
        refine spec_bind (after_add w ⟨i, i1, v, bm', o, o1, p, i2, p1, i3, i4, lv, ys, false⟩ total (alloc.vec.Vec.deref bytes) rfl
          (by simpa using hc) (by simpa using hx.2.2.1) (by simpa [alloc.vec.Vec.deref] using hx.2.2.2) ?_) ?_
        · rw [ah']
          refine ⟨(c ▸ hq.1).tail, fun y hy => ?_⟩
          obtain ⟨h1, -, h3⟩ := hq.2 y (by rw [c]; simp [hy])
          exact ⟨h1, by simpa using (c ▸ hq.1).head y hy, h3⟩
        rintro ⟨fits, t⟩ ⟨ha, h⟩
        simp only [uncurry_apply_pair, spec_ok]
        dsimp only at ha h
        refine ⟨?_, by rw [ha]; split <;> omega⟩
        convert h using 1
        rw [← hg, goOn, ah, c]
        simp only [len, if_true]
        rw [ah', append_eq, append_eq]
        simp [toStream, alloc.vec.Vec.deref, Misfits]
  rintro ⟨i, i1, v, bm, o, o1, p, i2, p1, i3, i4, lv, ys, d, fits⟩ h
  dsimp only at h
  simp only [uncurry_apply_pair]
  subst h
  cases fits <;> cases d <;>
    simp [ending, toStream, toWhole, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]

theorem stream_gap (s : streams.Stream) :
    streams.Stream.gap s ⦃ r => r.map (·.val) = (toStream s).ahead.head?.map (·.1) ⦄ := by
  unfold streams.Stream.gap
  simp only [BTreeMap.iter, bind_tc_ok, toStream, read]
  rcases s.ahead.items with _ | ⟨⟨a, b⟩, l⟩ <;> simp

theorem stream_lost (w : Words64) (s : streams.Stream) (marked : Bool × Bool) (total place : Usize) (hp : place.val < 2 ^ 40) :
    streams.Stream.lost s marked total place ⦃ r => r = true ↔ (toStream s).Lost marked total.val place.val ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have c64 : chunk = 65536 := rfl
  obtain ⟨marked, old⟩ := marked
  unfold streams.Stream.lost Stream.Lost
  have len : (toStream s).held.length = (alloc.vec.Vec.len s.held).val := by simp [toStream]
  have ag : (toStream s).again = (s.again.1.val, s.again.2.val) := rfl
  have rp : (toStream s).repeated = s.repeated.map (·.val) := rfl
  have ah : (toStream s).ahead ≠ [] ↔ s.ahead.items.isEmpty = false := by simp [toStream, read]
  rw [len, ag, rp, ah]
  generalize alloc.vec.Vec.len s.held = held
  obtain ⟨a, z⟩ := s.again
  simp only [uncurry_apply_pair]
  step as ⟨e, he⟩
  rw [← he]
  refine spec_bind (Pₘ := fun r => r = true ↔ marked ∧ place.val < e.val ∧ e.val ≤ place.val + chunk ∧ held.val < z.val) ?_ ?_
  · cases marked
    · simp
    simp only [if_true]
    split
    · rename_i c
      have c : place.val < e.val := c
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      rw [← hi, ← hj]
      split
      · rename_i c'
        have c' : e.val ≤ j.val := c'
        simp [c, c']
      · rename_i c'
        have c' : ¬ e.val ≤ j.val := c'
        simp [c']
    · rename_i c
      have c : ¬ place.val < e.val := c
      simp [c]
  rintro last hl
  refine spec_bind (Pₘ := fun r => r = true ↔
    (s.repeated.map (·.val)).isSome ∧ held.val < a.val ∧ (old = true ∨ place.val < z.val)) ?_ ?_
  · cases s.repeated with
    | none => simp
    | some r =>
      by_cases d : held < a
      · have d' : held.val < a.val := d
        cases old <;> simp [d, d']
      · have d' : ¬ held.val < a.val := d
        simp [d, d']
  rintro drawn hf
  rw [← hl, ← hf]
  cases last <;> cases drawn <;> simp [BTreeMap.is_empty]

theorem stream_judge (w : Words64) (s : streams.Stream) (marked : Bool × Bool) (total place : Usize) (hp : place.val < 2 ^ 40)
    (ha : s.done = false → ∀ x ∈ (toStream s).ahead, s.held.val.length ≤ x.1) :
    streams.Stream.judge s marked total place ⦃ r =>
      (toStream r.2, r.1.val) = (toStream s).judge marked total.val place.val ⦄ := by
  unfold streams.Stream.judge Stream.judge
  have len : (toStream s).held.length = (alloc.vec.Vec.len s.held).val := by simp [toStream]
  have dn : (toStream s).done = s.done := rfl
  rw [dn]
  cases hd : s.done with
  | true =>
    simp only [if_true, BTreeMap.clear, bind_tc_ok]
    step as ⟨i, hi⟩
    simp [toStream, hi, hd]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine spec_bind (stream_lost w s marked total place hp) ?_
    rintro b hb
    cases b with
    | true =>
      have lost := hb.1 rfl
      rw [if_pos rfl, if_pos lost]
      refine spec_bind (stream_gap s) ?_
      rintro o ho
      rw [← ho]
      refine spec_bind (Pₘ := fun r => r.1 = s.again ∧ r.2.val = (o.map (·.val)).getD (toStream s).again.2 ∧
        s.held.val.length ≤ r.2.val) ?_ ?_
      · cases o with
        | none =>
          have : (toStream s).ahead = [] := by simpa using ho.symm
          rcases lost with l | l
          · have l := l.2.2.2
            simp only [toStream, Rust.bytes_length] at l ⊢
            generalize s.again = a at l ⊢
            obtain ⟨a, z⟩ := a
            simpa using l.le
          · exact absurd this l.1
        | some k =>
          cases c : (toStream s).ahead with
          | nil => simp [c] at ho
          | cons x l =>
            have := ha hd x (by simp [c])
            simp [c] at ho ⊢; omega
      rintro ⟨p, e⟩ ⟨rfl, h1, h2⟩
      simp only [uncurry_apply_pair]
      step as ⟨i, hi⟩
      rw [← h1]
      simp [toStream, hi, hd]
    | false =>
      have lost : ¬ (toStream s).Lost marked total.val place.val := fun z => by simpa using hb.2 z
      rw [if_neg (by simp), if_neg lost]
      cases ho : s.open with
      | none =>
        step as ⟨i, hi⟩
        simp [toStream, hi, hd, ho]
      | some e =>
        dsimp only
        split
        · rename_i c
          have c : e.val ≤ s.held.val.length := by simpa using c
          step as ⟨i, hi⟩
          simp [toStream, hi, hd, ho, Option.filter, not_lt.2 c]
        · rename_i c
          have c : s.held.val.length < e.val := by simpa using c
          step as ⟨i, hi⟩
          simp [toStream, hi, hd, ho, Option.filter, c]

theorem stream_take (w : Words64) (hB : B < 2 ^ 32) (s : streams.Stream) (h : (toStream s).Good B) (hd : s.done = false)
    (marked : Bool × Bool) (total place : Usize) (b : Slice U8) (hp : place.val < s.asked.val) (hb : b.val.length ≤ chunk) :
    streams.Stream.take s marked total place b ⦃ r => (toStream r.2, r.1.1.val, toWhole r.1.2) =
      (toStream s).take marked total.val place.val (Rust.bytes b.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have c64 : chunk = 65536 := rfl
  have len : (toStream s).held.length = (alloc.vec.Vec.len s.held).val := by simp [toStream]
  have len' : s.held.val.length = (alloc.vec.Vec.len s.held).val := by simp
  have most : (toStream s).most = s.most.val := rfl
  have hask : s.asked.val ≤ B + 255 * chunk := h.asked.2.1
  have good := Stream.take_good h hd marked total.val place.val (Rust.bytes b.val) hp (by simpa using hb)
  unfold streams.Stream.take
  refine spec_bind (Pₘ := fun bm => toStream { s with ahead := bm } = { toStream s with
    ahead := if (toStream s).held.length < place.val ∧ chunk ∣ place.val ∧ place.val + b.val.length ≤ s.most.val then
      put (toStream s).ahead place.val (total.val, Rust.bytes b.val) else (toStream s).ahead }) ?_ ?_
  · rw [len]
    split
    · rename_i c
      have c : (alloc.vec.Vec.len s.held).val < place.val := c
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      split
      · rename_i c1
        have c1 : chunk ∣ place.val := by rw [← hi]; exact Nat.dvd_of_mod_eq_zero (by rw [← hj, c1]; rfl)
        step as ⟨k, hk⟩
        have hk : k.val = place.val + b.val.length := by simpa using hk
        split
        · rename_i c2
          have c2 : place.val + b.val.length ≤ s.most.val := hk ▸ c2
          step as ⟨v, hv⟩
          obtain ⟨old, m, e, he⟩ := insert_eq (g := fun x : Usize × alloc.vec.Vec U8 => (x.1.val, Rust.bytes x.2.val))
            core.core.clone.CloneGlobal reads_usize h.ahead.1 place (total, v)
          simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok, if_pos (And.intro c (And.intro c1 c2))]
          simp only [toStream, he, hv]
        · rename_i c2
          have c2 : ¬ place.val + b.val.length ≤ s.most.val := hk ▸ c2
          simp [c2, toStream]
      · rename_i c1
        have c1 : ¬ chunk ∣ place.val := fun z => c1 (UScalar.eq_of_val_eq (by rw [hj, hi]; exact Nat.mod_eq_zero_of_dvd z))
        simp [c1, toStream]
    · rename_i c
      have c : ¬ (alloc.vec.Vec.len s.held).val < place.val := c
      rw [if_neg (fun z => c z.1)]
      simp [toStream]
  intro bm hbm
  unfold Stream.take at good ⊢
  refine spec_bind (Pₘ := fun r => (toStream r.1, toWhole r.2) =
    if place.val = (toStream s).held.length then (toStream s).append total.val (Rust.bytes b.val) (toStream s).ahead
    else if (toStream s).held.length < place.val ∧ chunk ∣ place.val ∧ place.val + (Rust.bytes b.val).length ≤ (toStream s).most then
      ({ toStream s with ahead := put (toStream s).ahead place.val (total.val, Rust.bytes b.val) }, none)
    else (toStream s, none)) ?_ ?_
  · split
    · rename_i c
      have c : place.val = (toStream s).held.length := by rw [len, c]
      rw [if_neg (by omega)] at hbm
      have hbm : toStream { s with ahead := bm } = toStream s := hbm
      have hh := h.held
      refine spec_bind (stream_append w { s with ahead := bm } total b hd (by simpa [toStream] using hh.1) (by rw [len] at hh; dsimp only; omega)
        hb ?_) ?_
      · rw [hbm]
        refine ⟨h.ahead.1, fun x hx => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.ahead.2 x hx
        exact ⟨h1, by rw [len] at h2; dsimp only; omega, by omega, h4⟩
      rintro ⟨whole, t⟩ e
      simpa [hbm, c] using e
    · rename_i c
      have c : place.val ≠ (toStream s).held.length := fun z => c (UScalar.eq_of_val_eq (by rw [z, len]))
      rw [spec_ok, if_neg c, hbm, Rust.bytes_length, most]
      split <;> rfl
  rintro ⟨t, whole⟩ e
  rw [← e] at good ⊢
  dsimp only at good ⊢
  simp only [uncurry_apply_pair]
  refine spec_bind (stream_judge w t marked total place (by omega) fun hd x hx => ?_) ?_
  · have g := good.1
    have same : ((toStream t).judge marked total.val place.val).1.ahead = (toStream t).ahead ∧
        ((toStream t).judge marked total.val place.val).1.held = (toStream t).held := by
      unfold Stream.judge
      rw [if_neg (by simpa [toStream] using hd)]
      split <;> exact ⟨rfl, rfl⟩
    have := (g.ahead.2 x (same.1 ▸ hx)).2.1
    rw [same.2] at this
    simpa [toStream] using this.le
  rintro ⟨i, u⟩ e
  simp [← e]

end Refine.ChainStreams
