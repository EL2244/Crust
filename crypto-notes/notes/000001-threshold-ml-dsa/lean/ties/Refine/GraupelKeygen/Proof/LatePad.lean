import Refine.MoulinUnaided.Proof.ChannelCode
/-! # Zero-shares under a label that is not a purpose of the engine -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
/-- The calls whose PRF reads the label t for every purpose. -/
def relabel (O : Calls) (t : Bytes) : Calls := { O with prf := fun k _ => O.prf k t }
variable [X : Ext] {O : Calls} {c : channel.Channel} {ch : Chan} (h : ChannelIs c ch) {s : String} {label : Str}
  {input : Slice (alloc.vec.Vec U8)}
section
variable (hO : Answers O) {t : Bytes} (hs : bytes label.val = t) (hi : input.val.length = 1 ∨ input.val.length = 2)
include h hO hs hi
theorem late_stream_spec (hp : ch.party) {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) :
    channel.Channel.zero_stream c j label input =
      ok (moulin_core.hash.opened 136#usize (ch.shared (relabel O t) s (owned input.val) j.val)) := by
  have mine := (h.keys hp).1
  have other := (mem_others.1 hj).2
  have pair : channel.Channel.pair_numbers c j ⦃ r => bytes r.1.val = ch.parties.number (min ch.place j) ∧
      bytes r.2.val = ch.parties.number (max ch.place j) ⦄ := by
    unfold channel.Channel.pair_numbers
    rw [← h.place] at mine ⊢
    split <;> simp only [bind_tc_ok, Std.uncurry_apply_pair]
    · have : c.place.val ≤ j.val := by scalar_tac
      exact spec_bind (number_bytes_spec h.are mine) fun a ha => spec_bind (number_bytes_spec h.are other) fun b hb =>
        (spec_ok _).2 (by simp [this, ha, hb])
    · have : j.val ≤ c.place.val := by scalar_tac
      exact spec_bind (number_bytes_spec h.are other) fun a ha => spec_bind (number_bytes_spec h.are mine) fun b hb =>
        (spec_ok _).2 (by simp [this, ha, hb])
  obtain ⟨⟨a, b⟩, e1, ha, hb⟩ := spec_imp_exists pair
  obtain ⟨k, e2, hk⟩ := spec_imp_exists (key_spec h hp hj)
  dsimp only at ha hb
  unfold channel.Channel.zero_stream
  simp only [e1, e2, Std.lift, bind_tc_ok, Std.uncurry_apply_pair, hO.prf_eq, Chan.shared, relabel, hk, hs]
  rcases hi with one | two
  · obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 one
    rw [if_pos (by scalar_tac), slice_at _ (by simp [one])]
    simp [ex, parts, owned, ha, hb]
  · obtain ⟨x, y, ex⟩ := List.length_eq_two.1 two
    rw [if_neg (by scalar_tac), slice_at _ (by simp [two]), slice_at _ (by simp [two])]
    simp [ex, parts, owned, ha, hb]
end
variable (hz : ch.party → ∀ j : Usize, j.val ∈ ch.parties.others .all ch.place → channel.Channel.zero_stream c j label input =
  ok (moulin_core.hash.opened 136#usize (ch.shared O s (owned input.val) j.val)))
include h hz
theorem add_four_any (hp : ch.party) {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m} (draws : Draws I m)
    {first : Usize} (lt : first.val ≤ 256) {n} (hn : n ≤ 2 ^ 32) {x : Slice (UScalar ty)} {v : Fin n → ZMod m}
    (hx : Holding x.val (List.ofFn (v + ch.below O s (owned input.val) m n first))) :
    channel.Channel.add_four I c first label input x ⦃ z =>
      Holding z.val (List.ofFn (v + ch.below O s (owned input.val) m n (first + 4))) ⦄ := by
  have big := usize_big
  have sorted := others_sorted ch.parties .signers ch.place
  have sl : c.parties.signers.val.length = ch.parties.signers.length := by rw [← h.parties]; simp [partiesOf, nats]
  unfold channel.Channel.add_four channel.Channel.add_four_loop
  step as ⟨e, he⟩
  refine spec_bind (run_loop _ (fun k (p : alloc.vec.Vec moulin_core.hash.Stream × alloc.vec.Vec Usize × alloc.vec.Vec Bool) =>
      ∃ l : List ℕ, l.length ≤ k - first.val ∧ (ch.parties.others .signers ch.place).filter (· < k) =
        (ch.parties.others .signers ch.place).filter (· < first.val) ++ l ∧
        p.1.val = l.map (fun j => moulin_core.hash.opened 136#usize (ch.shared O s (owned input.val) j)) ∧
        nats p.2.1.val = l.map (fun _ => 0) ∧ p.2.2.val = l.map fun j => decide (ch.place < j))
    id (by omega) ⟨[], by simp, by simp, rfl, rfl, rfl⟩ (fun k it it' p h1 h2 e' hq => ?_)
    fun it it' s e => by simp only [channel.Channel.add_four_loop.body, e, bind_tc_ok]; rfl) ?_
  · obtain ⟨A, B, C⟩ := p
    obtain ⟨l, l1, l2, l3, l4, l5⟩ := hq
    dsimp only at l3 l4 l5
    have skip : k.val ∉ ch.parties.others .signers ch.place → (ch.parties.others .signers ch.place).filter (· < k.val + 1) =
        (ch.parties.others .signers ch.place).filter (· < first.val) ++ l := fun no => by
      rw [filter_succ sorted, if_neg no, List.append_nil, l2]
    simp only [channel.Channel.add_four_loop.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, l, by omega, skip fun c => by have := (mem_others.1 c).2; simp [Parties.places] at this; scalar_tac,
        l3, l4, l5⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, l, by omega, skip fun c => (mem_others.1 c).1 (by rw [← h.place]; scalar_tac), l3, l4, l5⟩
    have mo : k.val ∈ ch.parties.others .signers ch.place :=
      mem_others.2 ⟨by rw [← h.place]; scalar_tac, by simp [Parties.places]; scalar_tac⟩
    have al : A.val.length = l.length := by simp [l3]
    have bl : B.val.length = l.length := by simpa [nats] using congrArg List.length l4
    have cl : C.val.length = l.length := by simp [l5]
    rw [hz hp _ (others_all mo), bind_tc_ok]
    step as ⟨A', hA⟩
    step as ⟨B', hB⟩
    step as ⟨C', hC⟩
    refine ⟨_, rfl, l ++ [k.val], by simp; omega, by rw [filter_succ sorted, if_pos mo, l2, List.append_assoc], by simp [hA, l3], ?_, ?_⟩
    · simpa [hB, nats] using l4
    · simp [hC, l5, ← h.place]
  · rintro ⟨A, B, C⟩ ⟨_, ⟨l, l1, l2, l3, l4, l5⟩, rfl⟩
    dsimp only at l3 l4 l5
    have e4 : e.val = first.val + 4 := by simpa using he
    rw [e4] at l1 l2
    have sum : ch.below O s (owned input.val) m n (first + 4) = ch.below O s (owned input.val) m n first + (l.map fun j =>
        if ch.place < j then filled m n (ch.shared O s (owned input.val) j) else -filled m n (ch.shared O s (owned input.val) j)).sum := by
      rw [Chan.below, l2, List.map_append, List.sum_append]; rfl
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ A) fun emp hemp => ?_
    split
    swap
    · refine spec_mono (draws A (l.map fun j => (ch.shared O s (owned input.val) j, decide (ch.place < j))) x _ B.deref C.deref
        (by simp [l3]) (by simp [l5]) (by simpa [Function.comp_def] using l4) (by simp; omega) hx (by simpa using hn)) fun z hz => ?_
      refine hz.trans (congrArg _ (List.ext_getElem (by simp) fun i _ b => ?_))
      have cast : ∀ {k} (e : k = n) (i : Fin k) (l : List ℕ), (l.map fun j => if ch.place < j then filled m k (ch.shared O s (owned input.val) j)
          else -filled m k (ch.shared O s (owned input.val) j)).sum i = (l.map fun j => if ch.place < j then
          filled m n (ch.shared O s (owned input.val) j) else -filled m n (ch.shared O s (owned input.val) j)).sum (i.cast e) := by
        rintro _ rfl _ _; rfl
      simp only [List.getElem_ofFn, List.map_map, Function.comp_def, decide_eq_true_eq, sum, cast (List.length_ofFn ..)]
      simp [add_assoc]
    · have : l = [] := by simpa [l3, hemp] using ‹emp = true›
      exact (spec_ok _).2 (by simpa [sum, this] using hx)
theorem add_zero_any {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m} (draws : Draws I m) {x : Slice (UScalar ty)}
    {v : List (ZMod m)} (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 32) :
    channel.Channel.add_zero I c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄ := by
  have big := usize_big
  have sl : c.parties.signers.val.length = ch.parties.signers.length := by rw [← h.parties]; simp [partiesOf, nats]
  have few := h.fine.1
  unfold channel.Channel.add_zero
  split
  swap
  · rename_i no
    exact (spec_ok _).2 (by simpa [Chan.pad, Chan.zero, ← h.party, no] using hx)
  rename_i yes
  have hp : ch.party := h.party ▸ yes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have eb : b.val = (ch.parties.signers.length + 3) / 4 := by simp [hb, ha, sl]
  unfold channel.Channel.add_zero_loop
  refine spec_mono (run_loop _ (fun k (z : Slice (UScalar ty)) => Holding z.val
      (List.ofFn ((fun i : Fin v.length => v[i]) + ch.below O s (owned input.val) m v.length (4 * k)))) id (by simp)
    (by simpa [Chan.below] using hx) (fun k it it' z _ h2 e hz' => ?_)
    fun it it' s e => by simp only [channel.Channel.add_zero_loop.body, e, bind_tc_ok]; rfl) ?_
  · simp only [channel.Channel.add_zero_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have ef : f.val = 4 * k.val := by simpa using hf
    refine spec_bind (add_four_any h hz hp draws (by omega) hn (ef ▸ hz')) fun z' hz'' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [ef] at hz''
  · rintro z ⟨_, hz, rfl⟩
    rw [Chan.below, filter_all fun y hy => by have := (mem_others.1 hy).2; simp [Parties.places] at this; omega] at hz
    simp only [Chan.pad, Chan.zero, hp, if_true]
    exact hz
end Refine.MoulinUnaided.Wire
