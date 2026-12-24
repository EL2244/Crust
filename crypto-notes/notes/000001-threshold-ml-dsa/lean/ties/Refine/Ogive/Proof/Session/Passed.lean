import Refine.Ogive.Proof.Session.Chains
import Refine.Ogive.Proof.Session.Finish
/-! # The call of two pairs -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

omit X in
theorem range_push {β : Type} {g : ℕ → Step β} {k L b} (h : (List.range k).mapM g = .ok L) (hb : g k = .ok b) :
    (List.range (k + 1)).mapM g = .ok (L ++ [b]) := by
  rw [List.range_succ, List.mapM_append, h]; simp [hb]
omit X in
theorem range_stop {β : Type} {g : ℕ → Step β} {k n L w} (h : (List.range k).mapM g = .ok L) (hb : g k = .error w) (hk : k < n) :
    (List.range n).mapM g = .error w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 = k + 1 + d by omega, List.range_add, List.mapM_append, List.range_succ, List.mapM_append, h]; simp [hb]
omit X in
theorem far_part {v : List U8} {key : ℕ → Bytes} (h : Blocks v 4 key) {g : ℕ} (hg : g < 2) :
    bytes (part v (64 - 64 * g) 64) = Session.far key g := by
  rw [Session.far, ← h.2 _ (by omega), ← h.2 _ (by omega), bytes_part, part, show 64 = 32 + 32 from rfl, List.take_add, List.drop_drop, part, part]
  congr 3 <;> omega
omit X in
theorem unpack20_range {b : Bytes} {v} (h : unpack20 b = some v) : v.length = 640 ∧ ∀ z ∈ v, z < P := by
  have l := upTo_length 640 fun p => field b (20 * p) 20
  unfold unpack20 at h
  generalize (upTo 640 fun p => field b (20 * p) 20) = u at h l
  have ⟨c, e⟩ := Option.ite_none_right_eq_some.1 h
  rw [← Option.some.inj e]
  exact ⟨l, c⟩
theorem passed_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h2 : c.g.τ.form ≠ .three)
    (hc : s.called < s.stage.length) (hf : c.free.length ≤ cap) {replies : Slice (alloc.vec.Vec U8)} {L : ℕ} (hr : Shaped replies 4 L)
    (keys : Slice U8) {key : ℕ → Bytes} (hk : Blocks keys.val 4 key) (a : Array Usize 2#usize) {start : ℕ → ℕ}
    (ha : nats a.val = [start 0, start 1]) (hL : 0 < s.plan.slots → start 0 + 1600 ≤ L ∧ start 1 + 1600 ≤ L) :
    session.Session.passed x y replies keys a ⦃ Goes c (s.passed φ c (owned replies.val) key start) ⦄ := by
  have := usize_big
  have w4 : c.g.τ.width = 4 := if_neg h2
  have sl : x.plan.slots.val = s.plan.slots := by rw [← hs.plan.1]; rfl
  have hs' : IsSession c.g.τ { x with awaits := .Call } { s with awaits := .call } :=
    ⟨hs.names, hs.text, hs.plan, rfl, hs.attempts, hs.done, hs.stage, ⟨hs.called.1, fun _ => hc⟩, hs.digests, hs.taken⟩
  unfold session.Session.passed Session.passed
  simp only [group.Group.form, bind_tc_ok, lift]
  refine spec_bind (id_spec hs) fun nm hn => spec_bind (vec_at _ _ (by rw [hs.stage.1.length_eq, hs.called.1]; exact hc)) fun z hz => ?_
  have rz := (rel_get hs.stage.1 hz).k
  rw [hs.called.1] at rz
  refine spec_bind (join_spec _ _ (by simp; omega)) fun head hh => ?_
  have eh : bytes head.val = s.id ++ le 1 (s.stage[s.called]!).k := by
    rw [hh, bytes_append, to_slice_val, hn, ← rz]
    exact congrArg _ (lit_bytes (congrArg (fun x => [x]) (Fin.ext (by simp [UScalar.cast_val_eq, UScalarTy.numBits]))))
  have lh : head.val.length = 17 := by simp [hh]
  generalize s.id ++ le 1 (s.stage[s.called]!).k = H at eh ⊢
  generalize hg : (fun p => must Why.nobody (unpack20 (xor (slotPad φ c.g.τ.form s.digests[p / 2]!
    (showing φ c.g.τ.form s.digests[p / 2]! (Session.far key (p / 2))) c.places[p]! (s.link p))
    (part (owned replies.val)[p]! (start (p / 2)) 1600)))) = g
  unfold session.Session.passed_loop
  refine span_loop stepsSize _ (fun k (u : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    owned u.1.val = (upTo k fun p => H ++ showing φ c.g.τ.form s.digests[p / 2]! (Session.far key (p / 2))) ∧
    (0 < s.plan.slots → ∃ l, (List.range k).mapM g = .ok l ∧ Parts u.2.val l k)) _ _ _ _
    ⟨rfl, fun _ => ⟨[], rfl, rfl, rfl, nofun⟩⟩ ?_ ?_
  · rintro m it it' ⟨out, parts⟩ - hm e ⟨h1, h3⟩
    dsimp only at h1 h3
    have hm : m.val < 4 := hm
    have lo : out.val.length = m.val := by rw [← owned_length, h1, upTo_length]
    have lk := hk.1
    simp only [session.Session.passed_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    refine spec_bind (digest_at hs n (by omega)) fun d hd => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (slice_part keys i4 i6 64 (by omega) (by omega)) fun u hu => spec_bind (show_spec hX _ d u) fun sh hsh => ?_
    rw [hu, show i4.val = 64 - 64 * n.val by omega, far_part hk (by omega), hd, h.g.terms.form, hn] at hsh
    rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) sh () = ok sh.to_slice from rfl,
      bind_tc_ok]
    refine spec_bind (join_spec _ _ (by simp [lh]; omega)) fun v hv => ?_
    step as ⟨out', ho⟩
    have o' : owned out'.val = upTo (m.val + 1) fun p => H ++ showing φ c.g.τ.form s.digests[p / 2]! (Session.far key (p / 2)) := by
      rw [upTo_succ, ← h1, ← hsh, ← eh, ho]; simp [owned, hv]
    split
    swap
    · exact (spec_ok _).2 (.inl ⟨_, rfl, o', fun k => by scalar_tac⟩)
    have pos : 0 < s.plan.slots := by scalar_tac
    obtain ⟨l, el, pl⟩ := h3 pos
    have lt : x.taken.val.length = 128 := by rw [← hs.taken.2 h2, ← hs.taken.1, bytes_length]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    refine spec_bind (vec_part x.taken i7 i9 32 (by omega) (by omega)) fun tk htk => spec_bind (digest_at hs n (by omega)) fun d' hd' =>
      spec_bind (place_spec h m (by omega)) fun j ⟨hj, _⟩ =>
      spec_bind (slot_pad_spec hX _ d' sh j tk (by rw [Slice.length, htk, part_length _ (by omega)])) fun pad ⟨hp, lp⟩ => ?_
    rw [htk, bytes_part, show bytes x.taken.val = s.taken from hs.taken.1, e7, hd', hsh, hj, h.g.terms.form, hn] at hp
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    have st : a.index_usize n ⦃ r => r.val = start (m.val / 2) ∧ r.val + 1600 ≤ L ⦄ := by
      refine spec_mono (Rime.Tie.array_index a n (by simp; omega)) fun r hr' => ?_
      rw [hr', ← nats_get _ (by simp; omega), ha, hn]
      have := hL pos
      obtain k | k : m.val / 2 = 0 ∨ m.val / 2 = 1 := by omega
      all_goals rw [k]; exact ⟨rfl, by simp [this]⟩
    refine spec_bind (reply_spec hr m hm) fun rp ⟨lr, hrp⟩ => spec_bind st fun b1 ⟨f1, f1'⟩ => spec_bind st fun b2 ⟨f2, f2'⟩ => ?_
    have := rp.property
    step as ⟨b3, f3⟩
    step as ⟨b4, f4⟩
    refine spec_bind (vec_part rp b1 b4 1600 (by omega) (by omega)) fun sp hsp => ?_
    have ls : sp.val.length = 1600 := by rw [hsp, part_length _ (by omega)]
    refine spec_bind (xor_spec _ _ (by show pad.val.length ≤ sp.val.length; omega)) fun xo ⟨lx, hx⟩ => ?_
    have lx : xo.val.length = 1600 := lx.trans lp
    refine spec_bind (unpack20_spec _ (by rw [Slice.length, deref_val]; exact lx.ge)) fun o ho' => ?_
    have eg : g m.val = must .nobody (o.map (nats ·.val)) := by
      rw [ho', deref_val, vec_mk_val, hx, show bytes pad.slice.val = _ from hp, hsp, bytes_part, hrp, f1, ← hg]; rfl
    cases o with
    | none =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_neg pos.ne', range_stop el eg hm]
      exact ⟨rfl, h⟩
    | some pt =>
      have lp' : parts.val.length = m.val := by rw [← pl.2.1, ← pl.1, List.length_map]
      step as ⟨parts', hp'⟩
      refine .inl ⟨_, rfl, o', fun _ => ⟨_, range_push el eg, by rw [hp', List.map_append, pl.1]; rfl, by simp [pl.2.1], ?_⟩⟩
      rw [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨pl.2.2, unpack20_range ho'.symm⟩
  · rintro it it' ⟨out, parts⟩ e ⟨h1, h3⟩
    dsimp only at h1 h3
    rw [show max (0#usize).val (4#usize).val = 4 from rfl] at h1 h3
    simp only [session.Session.passed_loop.body, e, bind_tc_ok]
    split
    · have pos : 0 < s.plan.slots := by scalar_tac
      obtain ⟨l, el, pl⟩ := h3 pos
      refine spec_bind (finish_spec hX h hs' hc hf _ (l := l) (by rw [deref_val, w4]; exact pl) out) fun ⟨nx, y'⟩ hn => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg pos.ne', el, ← h1]
      exact hn
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (by scalar_tac)]
      exact ⟨⟨hs', h1⟩, h⟩
end Refine.Ogive.Sess
