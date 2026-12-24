import Refine.GlazeSamples.Proof.Setup.Base
/-! # One partner's turn on the links -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

theorem step_keeps {O key t y out} {p q : End} (h : p.step O key t y = .ok (out, q)) : q.own = p.own ∧ q.partner = p.partner := by
  unfold Transfers.End.step at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Transfers.End.grow] at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h
theorem turn_keeps (O key t y) (p : End) : (p.turn O key t y).2.own = p.own ∧ (p.turn O key t y).2.partner = p.partner := by
  unfold Transfers.End.turn
  dsimp only
  split
  · next out q h =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    repeat' split at h
    all_goals first | (have k := step_keeps h; exact k) | (cases h; exact ⟨rfl, rfl⟩) | cases h
  · exact ⟨rfl, rfl⟩

/-- The bytes inside the message on the link from a to b. -/
def inner (round a b : ℕ) : ℕ := Shape.turn round (Grows a b) + if round = proves (Grows a b) then Shape.keys else 0
theorem keys_eq : Shape.keys = 721600 := rfl
theorem counters_le {c : List U8} (h : c.length = 20 * 294) : (Packed.counters (nats c)).length ≤ 188160 := by
  have := List.sum_le_card_nsmul ((nats c).map (· + 1)) 256 (by simp only [nats, List.map_map, List.forall_mem_map]; intro x _; have := x.hBounds; simp at this ⊢; omega)
  simp only [List.length_map, nats, h, smul_eq_mul] at this
  have e (n x) : (Rust.le n x).length = n := by simp
  simp only [Packed.counters, e, Packed.span, nats]; omega
theorem turn_eq {round : ℕ} (h : 11 ≤ round ∧ round ≤ 18) (g : Prop) : Transfers.turnBytes (round - 11) g = Shape.turn round g := by
  unfold Transfers.turnBytes Shape.turn
  by_cases e : round = 18
  · subst e; simp
  · simp only [h.1, show round < 18 by omega, true_and]
theorem linked_eq (round a b : ℕ) : Shape.linked round a b = if 0 < inner round a b then inner round a b + 32 else 0 := rfl

variable [X : glaze_lasting_samples.Ext] {E ε ω : Type} {I : moulin_mpc.engine.Engine E}
/-- What the steps on links read of a run. -/
structure Mid (c : setup.Run E) (r : Run ε ω) : Prop where
  seats : Seats c.pairs r.π r.ask
  names : bytes c.channel.sid.val = r.ch.sid ∧ bytes c.channel.digest.val = r.ch.dg
  (key : Option.Rel DrawsIs c.draws r.key) (mine : Option.Rel OwnIs c.own r.mine) (ends : List.Forall₂ EndIs c.ends.val r.ends)
  proving : List.Forall₂ (Option.Rel PartIs) c.proving.val r.proving
  holding : List.Forall₂ (Option.Rel HeldIs) c.holding.val r.holding
  listed : text c.listed = r.samples
  who : r.ends.map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·)
  counts : r.proving.length = r.ask.N - 1 ∧ r.holding.length = r.ask.N - 1
/-- They change the three lists by partner alone. -/
def Same (c c' : setup.Run E) (r r' : Run ε ω) : Prop := c' = { c with ends := c'.ends, proving := c'.proving, holding := c'.holding } ∧
  r' = { r with ends := r'.ends, proving := r'.proving, holding := r'.holding }
theorem Same.trans {c c' c'' : setup.Run E} {r r' r'' : Run ε ω} (h : Same c c' r r') (h' : Same c' c'' r' r'') : Same c c'' r r'' :=
  ⟨by rw [h'.1, h.1], by rw [h'.2, h.2]⟩
def Stepped (c : setup.Run E) (r : Run ε ω) (x : core.result.Result (alloc.vec.Vec U8) glaze_lasting.error.Abort × setup.Run E) : Except glaze_lasting.error.Abort (Bytes × Run ε ω) → Prop
  | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1 ∧ y.val.length ≤ 2 ^ 20) ∧ Same c x.2 r z.2 ∧ Mid x.2 z.2
  | .error e => x.1 = .Err e

variable [Links.Laws] {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Packed.Laws] [Keys.Laws K] {c : setup.Run E} {r : Run ε ω} (h : Mid c r)
include h
theorem Mid.place : c.pairs.place.val = r.π.place ∧ r.π.place < r.ask.N ∧ r.π.set.length = r.ask.N := by
  have l : r.π.set.length = r.ask.N := by rw [h.seats.2, List.length_range]
  exact ⟨by rw [h.seats.1.1], l ▸ h.seats.1.2.2.2.2.1, l⟩
theorem Mid.end_at {k} (hk : k < r.ask.N - 1) : ∃ (lt : k < c.ends.val.length), ∃ e, r.ends[k]? = some e ∧ EndIs c.ends.val[k] e ∧
    e.own = r.π.place ∧ e.partner = partner r.π.place k := by
  have w := h.who
  rw [others_eq h.place.2.1, List.map_map] at w
  have l : r.ends.length = r.ask.N - 1 := by simpa using congrArg List.length w
  have lt : k < c.ends.val.length := by rw [h.ends.length_eq]; omega
  obtain ⟨e, e1, e2⟩ := all_get h.ends lt
  have := congrArg (·[k]?) w
  simp only [List.getElem?_map, e1, List.getElem?_range hk, Option.map_some, Function.comp, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨lt, e, e1, e2, this⟩
theorem Mid.who_set {k e e'} (he : r.ends[k]? = some e) (e1 : e'.own = e.own) (e2 : e'.partner = e.partner) :
    (r.ends.set k e').map (fun e => (e.own, e.partner)) = (r.ask.others r.π.place).map (r.π.place, ·) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 he
  rw [List.map_set, e1, e2, ← h.who]
  exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_set]; split <;> simp_all

theorem toward_runs {s} (hs : ShapeIs s r.ask) (k round : Usize) (turn : Slice U8) (hk : k.val < r.ask.N - 1) (hr : 11 ≤ round.val ∧ round.val ≤ 18) :
    Runs (setup.Run.toward I c s k round turn) (r.toward G K k.val round.val (bytes turn.val)).run (Stepped c r) := by
  obtain ⟨pl, lt, ls⟩ := h.place
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  obtain ⟨lk, e, e1, e2, e3, e4⟩ := h.end_at hk
  unfold setup.Run.toward Run.toward
  obtain ⟨a, b⟩ | ⟨d, key, a, b, hd⟩ := rel_cases h.key
  · simp only [a, b, core.option.Option.as_ref, due_none, bind_tc_ok, branch_err, from_engine, owed_none]
    exact Glaze.Runs.ok rfl
  simp only [due_of a, owed_of b, core.option.Option.as_ref, bind_tc_ok, branch_ok, e1, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (partner_spec _ k (by omega)) fun j hj => Glaze.Runs.step (spec_mono (linked_spec hs round _ j) fun size hz => ?_))
  rw [pl] at hj hz
  have jl : j.val < r.π.set.length := by rw [hj, partner]; split <;> omega
  have fin (head out : alloc.vec.Vec U8) (c' : setup.Run E) (r' : Run ε ω) (hh : head.val.length ≤ 2) (ho : out.val.length ≤ 1000000) (same : Same c c' r r') (mid : Mid c' r') :
      (if size > 0#usize then do
        let v ← glaze_lasting.setup.links.seal c.pairs c.channel.sid c.channel.digest j (UScalar.cast .U8 round) out.deref
        let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head v.deref
        ok (core.result.Result.Ok o, c') else ok (.Ok head, c')) ⦃ x => Stepped c r x (.ok (text head ++ if Shape.linked round.val r.π.place (partner r.π.place k.val) = 0 then [] else
          sealed r.π r.ch.sid r.ch.dg (partner r.π.place k.val) round.val (text out), r')) ⦄ := by
    rw [← hj, ← hz]
    split
    · next z =>
      refine spec_bind (Links.Laws.close _ _ j _ out.deref h.seats.1 jl (by simp only [Slice.length, deref_val]; omega)) fun v ⟨v1, v2⟩ => ?_
      simp only [Slice.length, alloc.vec.Vec.length, deref_val] at v2
      refine spec_bind (extend_spec head _ (by rw [deref_val]; omega)) fun o e => (spec_ok _).2 ⟨⟨o, rfl, ?_, by rw [e, deref_val, List.length_append]; omega⟩, same, mid⟩
      dsimp only
      rw [if_neg (show ¬ size.val = 0 by scalar_tac), text, e, bytes_append, deref_val, v1, h.names.1, h.names.2, deref_val, show (UScalar.cast .U8 round).val = round.val by scalar_tac]; rfl
    · next z => exact (spec_ok _).2 ⟨⟨_, rfl, by rw [if_pos (show size.val = 0 by scalar_tac)]; simp, by omega⟩, same, mid⟩
  refine Glaze.Runs.step (spec_mono (at_mut c.ends k lk) ?_)
  rintro ⟨p, back⟩ ⟨rfl, hb⟩
  refine Glaze.Runs.step (spec_mono (Usize.sub_spec (x := round) (y := setup.shape.DEAL) (by rw [deal_val]; omega)) fun i hi => ?_)
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.turn (O := G) i turn e2 hd) ?_)
  rintro ⟨x, p1⟩ ⟨t1, t2, t3⟩
  simp only [show i.val = round.val - 11 by rw [hi.1, deal_val]] at t1 t2 t3
  obtain ⟨k1, k2⟩ := turn_keeps G key (round.val - 11) (bytes turn.val) e
  generalize e.turn G key (round.val - 11) (bytes turn.val) = z at *
  rw [← t1]
  cases x with
  | Err x => simp only [outcome, branch_err, from_same, bind_tc_ok, tested_error, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  | Ok x =>
  have lx : x.val.length ≤ 19230 := by rw [← bytes_length, t3 _ t1.symm, turn_eq hr]; exact turn_le _ _
  simp only [outcome, branch_ok, bind_tc_ok, tested_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (extend_spec _ _ (by simp only [with_capacity_val, deref_val, List.length_nil]; omega)) fun v hv =>
    Glaze.Runs.step (spec_mono (proves_spec round _ j) fun q hq => ?_))
  simp only [with_capacity_val, List.nil_append, deref_val] at hv
  rw [pl, hj] at hq
  have ends := all_set h.ends t2 k.val
  cases q
  · rw [if_neg (by simp), if_neg (show ¬ round.val = _ by simpa using hq)]
    have := fin (alloc.vec.Vec.new U8) v { c with ends := back p1 } { r with ends := r.ends.set k.val z.2 } (by simp) (by rw [hv]; omega) ⟨rfl, rfl⟩
      { h with ends := (hb p1).symm ▸ ends, who := h.who_set e1 k1 k2 }
    rw [show text v = bytes x.val by rw [text, hv]] at this
    exact this
  rw [if_pos rfl, if_pos (hq.1 rfl)]
  refine Glaze.Runs.step (spec_mono (at_mut (back p1) k (by simpa [hb] using lk)) ?_)
  rintro ⟨p2, back1⟩ ⟨e5, hb1⟩
  obtain rfl : p2 = p1 := by simpa [hb] using e5
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.sending (O := G) t2) ?_)
  rintro ⟨o, p3⟩ ⟨s1, s2⟩
  obtain ⟨a1, b1⟩ | ⟨u, strings, a1, b1, hu, lu⟩ := rel_cases s1
  · dsimp only at a1
    simp only [a1, b1, due_none, bind_tc_ok, branch_err, from_engine, owed_none, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  dsimp only at a1
  obtain ⟨a2, b2⟩ | ⟨m, mine, a2, b2, hm⟩ := rel_cases h.mine
  · simp only [a1, b1, a2, b2, due_some, due_none, bind_tc_ok, branch_ok, branch_err, from_engine, owed_none, owed_some, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  simp only [a1, b1, due_of a2, owed_of b2, due_some, bind_tc_ok, branch_ok, owed_some, pure_bind, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (Keys.Laws.commit (K := K) c.channel.sid _ (alloc.vec.Vec.deref u) v hs hm hd (by rw [(two_get _ _).2]; omega)
    (by rw [Slice.length, deref_val, ← bytes_length, hu, lu]) (by simp only [alloc.vec.Vec.length, hv]; omega)) ?_)
  rintro ⟨y, v7⟩ g
  simp only [deref_val, hu, h.names.1, two_get, pl, hj] at g
  generalize K.commit mine r.ch.sid key r.π.place (partner r.π.place k.val) strings = Y at g ⊢
  rcases y with ⟨P, ct⟩ | y <;> rcases Y with Y | ⟨Q, m, C⟩ <;> try exact False.elim g
  swap
  · obtain rfl : y = Y := g
    simp only [branch_err, from_same, bind_tc_ok, tested_error, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  obtain ⟨c1, c3, c4, rfl, c6⟩ := g
  dsimp only at c1 c3 c4 c6
  have lc : ct.val.length = 20 * 294 := by simpa [nats] using c6
  have e7 : v7.val.length = x.val.length + 721600 := by have := congrArg List.length c3; simpa only [text, List.length_append, bytes_length, c4, hv, keys_eq] using this
  simp only [branch_ok, bind_tc_ok, tested_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (Packed.Laws.write ct (alloc.vec.Vec.new U8) (by simp only [alloc.vec.Vec.length]; omega) (by simp)) fun b hb' => ?_)
  replace hb' : bytes b.val = Packed.counters (nats ct.val) := by simpa using hb'
  have lb : b.val.length ≤ 188160 := by rw [← bytes_length, hb']; exact counters_le lc
  have sz := hz ▸ linked_le round.val r.π.place j.val
  refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := size) (y := b.len) (by simp; omega)) fun i2 _ =>
    Glaze.Runs.step (spec_mono (extend_spec _ _ (by simp only [with_capacity_val, deref_val, List.length_nil]; omega)) fun v11 h11 =>
    Glaze.Runs.step (spec_mono (extend_spec v11 _ (by simp only [h11, with_capacity_val, deref_val, List.nil_append]; omega)) fun v13 h13 => ?_)))
  simp only [h11, with_capacity_val, deref_val, List.nil_append] at h13
  refine Glaze.Runs.step (spec_mono (Usize.sub_spec (x := v13.len) (y := v7.len) (by simp [h13])) fun n hn => ?_)
  have en : n.val = (Packed.counters (nats ct.val)).length := by rw [← hb', bytes_length, hn.1]; simp [h13]
  have top : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by rw [show ∀ w : U16, (UScalar.cast .Usize w).val = w.val from fun w => by scalar_tac]; rfl
  rw [check_eq, ← en]
  by_cases few : n.val < 2 ^ 16
  swap
  · rw [need_no few, if_neg (by simp only [decide_eq_true_eq, UScalar.le_equiv, top]; omega)]
    simp only [branch_err, from_same, bind_tc_ok]; exact Glaze.Runs.ok rfl
  rw [need_ok few, if_pos (by simp only [decide_eq_true_eq, UScalar.le_equiv, top]; omega)]
  simp only [branch_ok, bind_tc_ok, pure_bind]
  refine Glaze.Runs.step (spec_mono (extend_spec _ _ (by simp; omega)) fun hd' eh => ?_)
  refine Glaze.Runs.step (spec_mono (at_mut c.proving k (by have := h.proving.length_eq; have := h.counts.1; omega)) ?_)
  rintro ⟨_, back2⟩ ⟨-, hb2⟩
  have := fin hd' v13 { c with ends := back1 p3, proving := back2 (some P) }
    { r with ends := r.ends.set k.val { z.2 with sending := none }, proving := r.proving.set k.val (some Q) } (by simp [eh]) (by rw [h13, List.length_append]; omega) ⟨rfl, rfl⟩ { h with
      ends := by rw [show (back1 p3).val = c.ends.val.set k.val p3 by simp [hb1, hb]]; exact all_set h.ends s2 k.val
      proving := (hb2 _).symm ▸ all_set h.proving (.some c1) k.val
      who := h.who_set e1 k1 k2, counts := ⟨by simpa using h.counts.1, h.counts.2⟩ }
  rw [show text hd' = Rust.le 2 n.val by
      rw [text, eh, bytes_append, to_slice_val, u16_to_le, UScalar.cast_val_eq]; exact congrArg (Rust.le 2) (Nat.mod_eq_of_lt few),
    show text v13 = bytes x.val ++ m ++ Packed.counters (nats ct.val) by rw [text, h13, bytes_append, hb', ← hv]; exact congrArg (· ++ _) c3] at this
  exact this
/-- The first turn toward all partners, after the bytes out. -/
theorem each_toward (w : Wide) {f T N} (hs : ShapeIs ⟨f, T, N⟩ r.ask) {n : Usize} (hn : n.val = r.ask.N - 1) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) :
    Runs (setup.Run.deal_loop2 I ⟨0#usize, n⟩ c f T N out) (r.each (text out) fun r k => r.toward G K k 11 []).run fun x z => match z with
      | .ok z => (∃ y, x.1 = .Ok y ∧ text y = z.1) ∧ Same c x.2 r z.2 ∧ Mid x.2 z.2
      | .error e => x.1 = .Err e := by
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  unfold setup.Run.deal_loop2 Run.each
  rw [← hn]
  refine Runs.exit_loop _ _ (fun k (q : setup.Run E × alloc.vec.Vec U8) (z : Bytes × Run ε ω) => text q.2 = z.1 ∧ q.2.val.length ≤ 2 ^ 40 + k * 2 ^ 20 ∧
    Same c q.1 r z.2 ∧ Mid q.1 z.2) _ _ _ _ ⟨rfl, by simpa using ho.le, ⟨rfl, rfl⟩, h⟩ ?_ ?_
  · rintro k it it' ⟨c1, o⟩ ⟨y, r1⟩ hk e ⟨h1, h2, h3, h4⟩
    have ask : r1.ask = r.ask := by have := h3.2; dsimp only at this; rw [this]
    simp only [setup.Run.deal_loop2.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, map_run]
    have := toward_runs (I := I) (G := G) (K := K) h4 (ask ▸ hs) k setup.shape.DEAL (Array.to_slice (Std.Array.empty U8)) (by rw [ask]; omega) (by simp [deal_val])
    rw [deal_val] at this
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2⟩ ⟨z, r2⟩ ⟨⟨v, rfl, v1, v2⟩, s1, s2⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      dsimp only at h1 h2
      refine Glaze.Runs.step (spec_mono (extend_spec o _ (by rw [w, deref_val]; omega)) fun o1 e1 => Glaze.Runs.ok ?_)
      rw [deref_val] at e1
      dsimp only at v1
      exact ⟨_, rfl, by rw [← h1, ← v1]; simp [text, e1], by simp only [e1, List.length_append, alloc.vec.Vec.length] at *; omega, h3.trans s1, s2⟩
    · rintro ⟨_, c2⟩ x rfl
      simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨c1, o⟩ ⟨y, r1⟩ e ⟨h1, h2, h3, h4⟩
    simp only [setup.Run.deal_loop2.body, e, bind_tc_ok, uncurry_apply_pair, ct.open_slice]
    exact (spec_ok _).2 ⟨_, rfl, ⟨_, rfl, h1⟩, h3, h4⟩

theorem answer_runs (w : Wide) {s} (hs : ShapeIs s r.ask) (k : Usize) (y : Slice U8) (out : alloc.vec.Vec U8) (hk : k.val < r.ask.N - 1) (rd : c.round.val = r.round)
    (hr : 11 ≤ r.round ∧ r.round ≤ 18) (hy : inner r.round (partner r.π.place k.val) r.π.place ≤ y.val.length ∧ y.val.length < 2 ^ 40)
    (ho : out.val.length < 2 ^ 40) (sm : 13 ≤ r.round → r.samples.length = 151830 * r.ask.N) :
    Runs (setup.Run.answer I c s k y out) (r.answer G K k.val (bytes y.val)).run fun x z => match z with
      | .ok z => x.1 = .Ok () ∧ text x.2.2 = text out ++ z.1 ∧ z.1.length ≤ 2 ^ 20 ∧ Same c x.2.1 r z.2 ∧ Mid x.2.1 z.2
      | .error e => x.1 = .Err e := by
  obtain ⟨pl, lt, ls⟩ := h.place
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  obtain ⟨lk, e, e1, e2, e3, e4⟩ := h.end_at hk
  unfold setup.Run.answer Run.answer
  simp only [Std.lift, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
  refine Glaze.Runs.step (spec_mono (partner_spec _ k (by omega)) fun j hj => Glaze.Runs.step (spec_mono (shape_grows j _) fun g hg =>
    Glaze.Runs.step (spec_mono (turn_spec hs _ g) fun cut hc => Glaze.Runs.step (spec_mono (proves_spec _ j _) fun q hq => ?_))))
  rw [pl] at hj hg hq
  rw [hj] at hg hq
  rw [propext hg] at hc
  rw [rd] at hc hq
  rw [inner, ← hc] at hy
  rw [← hc]
  have last (c1 : setup.Run E) (r1 : Run ε ω) (same : Same c c1 r r1) (mid : Mid c1 r1) : Runs (do
      let i2 ← c.round + 1#usize
      if i2 < setup.shape.TOSS then
        let i3 ← c.round + 1#usize
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) y { «end» := cut }
        let (r2, self1) ← setup.Run.toward I c1 s k i3 s3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue val2 =>
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out val2.deref
          ok (core.result.Result.Ok (), self1, out1)
        | .Break residual =>
          let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
          ok (r3, self1, out)
      else ok (core.result.Result.Ok (), c1, out))
      (if r1.round < 18 then r1.toward G K k.val (r1.round + 1) ((bytes y.val).take cut.val) else pure ([], r1)).run fun x z => match z with
        | .ok z => x.1 = .Ok () ∧ text x.2.2 = text out ++ z.1 ∧ z.1.length ≤ 2 ^ 20 ∧ Same c x.2.1 r z.2 ∧ Mid x.2.1 z.2
        | .error e => x.1 = .Err e := by
    have ask : r1.ask = r.ask ∧ r1.round = r.round ∧ r1.π = r.π := by rw [same.2]; exact ⟨rfl, rfl, rfl⟩
    have add : c.round + 1#usize ⦃ i => i.val = r.round + 1 ⦄ := by step*
    refine Glaze.Runs.step (spec_mono add fun i2 h2 => ?_)
    rw [ask.2.1]
    by_cases d : r.round < 18
    swap
    · rw [if_neg (by simp [h2, toss_val]; omega), if_neg d]
      exact Glaze.Runs.ok ⟨rfl, by simp, by simp, same, mid⟩
    rw [if_pos (by simp [h2, toss_val]; omega), if_pos d]
    refine Glaze.Runs.step (spec_mono add fun i3 h3 => Glaze.Runs.step ?_)
    step as ⟨s3, t1, t2⟩
    have := toward_runs (I := I) (G := G) (K := K) mid (ask.1 ▸ hs) k i3 s3 (by rw [ask.1]; omega) (by omega)
    rw [h3, show bytes s3.val = (bytes y.val).take cut.val by rw [t1, ← bytes_take]; simp [List.slice]] at this
    rw [← bind_pure (r1.toward ..)]
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2⟩ ⟨z, r2⟩ ⟨⟨v, rfl, v1, v2⟩, s1, s2⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine Glaze.Runs.step (spec_mono (extend_spec out _ (by rw [w, deref_val]; omega)) fun o1 e1 => Glaze.Runs.ok ?_)
      rw [deref_val] at e1
      exact ⟨rfl, by rw [← v1]; simp [text, e1], by rw [← v1]; simpa [text] using v2, same.trans s1, s2⟩
    · rintro ⟨_, c2⟩ x rfl
      simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
      exact (spec_ok _).2 rfl
  cases q
  · rw [if_neg (by simp), if_neg (show ¬ r.round = _ by simpa using hq)]
    exact last c r ⟨rfl, rfl⟩ h
  have d' := hq.1 rfl
  rw [if_pos d', keys_eq] at hy
  rw [if_pos rfl, if_pos d']
  refine Glaze.Runs.step (spec_mono (at_mut c.ends k lk) ?_)
  rintro ⟨p, back⟩ ⟨rfl, hb⟩
  refine Glaze.Runs.step (spec_mono (Transfers.Laws.receiving (O := G) e2) ?_)
  rintro ⟨o, p1⟩ ⟨s1, s2⟩
  obtain ⟨a1, b1⟩ | ⟨⟨u, v⟩, P, a1, b1, u1, u2, u3, u4⟩ := rel_cases s1
  · dsimp only at a1
    simp only [e1, a1, b1, due_none, bind_tc_ok, branch_err, from_engine, owed_none, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  dsimp only at a1 u1 u2
  simp only [e1, a1, b1, due_some, bind_tc_ok, branch_ok, owed_some, uncurry_apply_pair, pure_bind]
  have ll : c.listed.val.length = 151830 * r.ask.N := by rw [← sm (by rw [d', proves]; split <;> omega), ← h.listed, text, bytes_length]
  have hN := hs.2.2.1
  have jl : j.val < r.ask.N := by rw [hj, partner]; split <;> omega
  have mul : 151830 * (j.val + 1) ≤ 151830 * r.ask.N := Nat.mul_le_mul_left _ jl
  refine Glaze.Runs.step ?_
  step as ⟨size, hsz⟩
  replace hsz : size.val = 151830 := by rw [hsz, hN]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll]; exact Nat.mul_div_cancel _ (by omega)
  refine Glaze.Runs.step ?_
  step as ⟨i1, h1⟩
  refine Glaze.Runs.step ?_
  step as ⟨i2, h2⟩
  refine Glaze.Runs.step ?_
  step as ⟨i3, h3⟩
  rw [hsz] at h1 h3
  refine Glaze.Runs.step ?_
  step as ⟨li, l1, l2⟩
  refine Glaze.Runs.step ?_
  step as ⟨m, m1, m2⟩
  have H := Keys.Laws.hold (K := K) c.channel.sid (Array.make 2#usize [j, c.pairs.place]) (alloc.vec.Vec.deref u) (alloc.vec.Vec.deref v) m li hs
    (by rw [Slice.length, deref_val, ← bytes_length, u1, u3]) (by rw [Slice.length, deref_val, ← bytes_length, u2, u4]) (by simp only [Slice.length, keys_eq] at *; omega)
    (by simp only [Slice.length] at *; omega)
  have el : bytes li.val = (r.samples.drop (151830 * partner r.π.place k.val)).take 151830 := by
    rw [l1, List.slice, bytes_take, bytes_drop, h1, h3, h2, ← hj, ← h.listed, text]; congr 1; omega
  simp only [deref_val, u1, u2, h.names.1, m1, bytes_drop, two_get, pl, hj, el] at H
  rw [pl, hj] at *
  refine Runs.go H ?_ ?_
  · rintro (x | x) z hx
    swap
    · exact False.elim hx
    simp only [branch_ok, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (at_mut' c.holding k (by have := h.holding.length_eq; have := h.counts.2; omega)) ?_)
    rintro ⟨_, back1⟩ ⟨-, hb1⟩
    exact last { c with ends := back p1, holding := back1 (some x) } { r with ends := r.ends.set k.val { e with receiving := none }, holding := r.holding.set k.val (some z) }
      ⟨rfl, rfl⟩ { h with
        ends := (hb p1).symm ▸ all_set h.ends s2 k.val
        holding := (hb1 _).symm ▸ all_set h.holding (.some hx) k.val
        who := h.who_set e1 rfl rfl, counts := ⟨h.counts.1, by simpa using h.counts.2⟩ }
  · rintro (x | x) z hx
    · exact False.elim hx
    obtain rfl : x = z := hx
    simp only [branch_err, from_same, bind_tc_ok]; exact (spec_ok _).2 rfl

end Refine.GlazeSamples.Setup
