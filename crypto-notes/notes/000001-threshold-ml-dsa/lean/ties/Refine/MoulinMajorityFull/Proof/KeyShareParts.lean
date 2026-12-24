import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.KeyShareOut
open Common MoulinMajority
open _root_.Rust moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full ControlFlow Shared.Games
open Refine.MoulinMajorityFull.Early (span_scan stepsSize)

theorem pair_key_val : link.PAIR_KEY.val = 64 := by unfold link.PAIR_KEY; rfl
theorem own_spec (seat : U8) (h : 1 ≤ seat.val) : key_share.own seat ⦃ r => r.val = 64 * (seat.val - 1) ⦄ := by
  have := usize_big
  have := (byte seat).isLt
  have := pair_key_val
  unfold key_share.own
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, pair_key_val]; ((try simp only [nums] at *) <;> omega)
theorem others_spec (k : Slice U8) (seat : U8) (h1 : 1 ≤ seat.val) (h : 64 * seat.val ≤ k.val.length) : others k seat ⦃ r =>
    bytes (alloc.vec.Vec.val r) = (bytes k.val).take (64 * (seat.val - 1)) ++ (bytes k.val).drop (64 * seat.val) ⦄ := by
  have := k.property
  have := pair_key_val
  unfold others
  step as ⟨i, hi⟩
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (own_spec seat h1) fun a ha => ?_
  step as ⟨s, hs, ls⟩
  refine spec_bind (secret_extend_spec _ s (by rw [with_capacity_val]; ((try simp only [nums] at *) <;> omega))) fun o ho => spec_bind (own_spec seat h1) fun c hc => ?_
  step as ⟨d, hd⟩
  step as ⟨t, ht, lt⟩
  refine spec_mono (secret_extend_spec _ t (by rw [ho, with_capacity_val]; ((try simp only [nums] at *) <;> omega))) fun r hr => ?_
  rw [hr, ho, hs, ht, ha, show d.val = 64 * seat.val by omega, List.slice_zero_j]
  simp [bytes_take, bytes_drop]
theorem with_own_spec (k : Slice U8) (seat : U8) (h1 : 1 ≤ seat.val) (h : 64 * (seat.val - 1) ≤ k.val.length)
    (h2 : k.val.length < 2 ^ 31) : with_own k seat ⦃ r => bytes (alloc.vec.Vec.val r) =
      (bytes k.val).take (64 * (seat.val - 1)) ++ List.replicate 64 0 ++ (bytes k.val).drop (64 * (seat.val - 1)) ⦄ := by
  have := usize_big
  have := pair_key_val
  unfold with_own
  step as ⟨i, hi⟩
  simp only [secret.Secret.new, bind_tc_ok, Std.lift]
  refine spec_bind (own_spec seat h1) fun a ha => ?_
  step as ⟨s, hs, ls⟩
  have lz : (Array.repeat 64#usize 0#u8).val.length = 64 := Array.property _
  refine spec_bind (secret_extend_spec _ s (by rw [with_capacity_val]; ((try simp only [nums] at *) <;> omega))) fun o ho => spec_bind
    (secret_extend_spec _ _ (by rw [ho, with_capacity_val]; ((try simp only [nums] at *) <;> omega))) fun o' ho' => spec_bind (own_spec seat h1) fun c hc => ?_
  step as ⟨t, ht, lt⟩
  refine spec_mono (secret_extend_spec _ t (by rw [ho', ho, with_capacity_val]; ((try simp only [nums] at *) <;> omega))) fun r hr => ?_
  rw [hr, ho', ho, hs, ht, ha, hc, List.slice_zero_j]
  simp only [with_capacity_val, List.nil_append, bytes_append, bytes_take, bytes_drop, to_slice_val]
  rfl

theorem lengths_spec (n o : Usize) (h1 : 1 ≤ n.val) (h : n.val ≤ 128) : key_share.lengths n o ⦃ a => nats a.val = lengths n.val o.val ⦄ := by
  have := usize_big
  have := pair_key_val
  have := host_key_val
  unfold key_share.lengths SHARE_Q
  step as ⟨a, ha⟩
  rw [host_key_val] at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  refine spec_bind Out.len_k fun k hk => spec_bind (Out.of_q k) fun v hv => spec_bind (Out.len_spec hv (by omega)) fun t ht => ?_
  have hs : SHARE.val = 2944 := by unfold SHARE; rfl
  refine spec_bind (Out.of_p _) fun v1 hv1 => spec_bind (Out.len_spec hv1 (by omega)) fun s hs' => ?_
  refine spec_bind Out.len_l fun l hl => spec_bind (Out.of_q l) fun v2 hv2 => spec_bind (Out.len_spec hv2 (by omega)) fun q hq => ?_
  rw [hk, show Form.size [(true, 1536)] = 4416 by decide] at ht
  rw [hs, show Form.size [(false, 2944)] = 16192 by decide] at hs'
  rw [hl, show Form.size [(true, 1280)] = 3680 by decide] at hq
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have : task.VERSION.val.length = 10 := by rw [← bytes_length, vb_version, version_length]
  simp [nats, Array.make, lengths, *]
def Shaped (p : List Bytes) : Prop := ∃ n o, 2 ≤ n ∧ n ≤ 128 ∧ (o = 0 ∨ o = 64) ∧ p.map List.length = lengths n o
theorem parts_of_spec (b : Slice U8) : parts_of b ⦃ o => Decodes Shaped (bytes b.val) o ⦄ := by
  have := usize_big
  unfold parts_of parts_of_loop
  refine span_scan stepsSize _ (fun k => ∀ p, ShortParts p → ∀ n o, 2 ≤ n → n < k → (o = 0 ∨ o = 64) → p.map List.length = lengths n o →
    encode p ≠ bytes b.val) _ _ _ (fun _ _ n _ h1 h2 => absurd h2 (not_lt.2 h1)) ?_ ?_
  · intro i it it' h2 hi e hx
    change 2 ≤ i.val at h2
    change i.val < 129 at hi
    have try' : ∀ o : Usize, o.val ≤ 64 → ∀ {β : Type} {f : Option (alloc.vec.Vec hash.Span) → Result β} {post : β → Prop},
        (∀ r, Decodes (·.map List.length = lengths i.val o.val) (bytes b.val) r → f r ⦃ post ⦄) →
        (do let a ← key_share.lengths i o; let r ← hash.spans_as b a.to_slice; f r) ⦃ post ⦄ := fun o ho _ _ _ k =>
      spec_bind (lengths_spec i o (by omega) (by omega)) fun a ha => by
        have := lengths_total (n := i.val) (by omega) ho
        refine spec_bind (spans_as_spec b _ (by rw [to_slice_val, ha]; exact fun n hn => (lengths_le (by omega) ho n hn).trans_lt (by decide))
          (by rw [to_slice_val, ha]; omega)) fun r hr => k r (by rwa [to_slice_val, ha] at hr)
    simp only [parts_of_loop.body, e, bind_tc_ok, Std.lift]
    refine try' _ (by decide) fun o ho => ?_
    rcases o with _ | l
    swap
    · obtain ⟨p, h1, h3, h4, h5⟩ := ho
      exact (spec_ok _).2 (.inr ⟨_, rfl, p, h1, h3, ⟨_, _, h2, by omega, .inl rfl, h4⟩, h5⟩)
    refine try' _ (by decide) fun o' ho' => ?_
    rcases o' with _ | l
    · refine (spec_ok _).2 (.inl ⟨rfl, fun p hp n o h1 h3 c e => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with c' | rfl
      · exact hx p hp n o h1 c' c e
      · rcases c with rfl | rfl
        · exact ho p hp e
        · exact ho' p hp e
    · obtain ⟨p, h1, h3, h4, h5⟩ := ho'
      exact (spec_ok _).2 (.inr ⟨_, rfl, p, h1, h3, ⟨_, _, h2, by omega, .inr rfl, h4⟩, h5⟩)
  · intro it it' e hx
    simp only [parts_of_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun p hp ⟨n, o, h1, h2, c, h3⟩ => hx p hp n o h1 (Nat.lt_succ_of_le h2) c h3⟩
theorem room_of_lengths (p : List Bytes) : roomOf p = ((p.map List.length).map (· + 9)).sum := by
  simp [roomOf, Function.comp_def]
theorem lengths_room {p : List Bytes} {n o : ℕ} (hn : n ≤ 128) (ho : o ≤ 64) (h : p.map List.length = lengths n o) : roomOf p < 2 ^ 21 := by
  rw [room_of_lengths, h]; simp [lengths]; omega
theorem closing_spec [X : MoulinMajority.Rust.Ext] (a : Array U8 64#usize) (s : Slice U8) :
    closing a s ⦃ c => bytes c.val = X.hashed "record" [bytes a.val, bytes s.val] ⦄ := by
  unfold closing
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun c hc => ?_
  rw [hc]
  simp [parts, Array.make]
end Refine.MoulinMajorityFull.Code
