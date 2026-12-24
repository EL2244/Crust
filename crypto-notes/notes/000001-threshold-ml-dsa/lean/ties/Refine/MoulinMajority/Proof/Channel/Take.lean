import Refine.MoulinMajority.Proof.Channel.Send
open Common MoulinMajority
/-! # Taking a reply -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G}

/-- The result r of a reply y in the state H, where good says what holds of the channel once the reply x has passed. A party
makes all tests, a replay tests the form, and a follower the form of the common part. -/
def Takes (X : Tables) (role : Role) (H : Here G) (y : Bytes × Bytes) (good : Cut G → Prop) (r : core.result.Result wire.Landed Abort) : Prop :=
  match role with
  | .live => match H.testAt X y.1 y.2 with
    | .ok x => ∃ d, r = .Ok d ∧ LandedIs role H.l d x y.1 ∧ good x
    | .error (h, w) => ∃ a, r = .Err a ∧ ∀ l : Line, Names a h (w.elim l fun z => { l with left := some (some z) })
  | .replay => match H.l.cut y.1 y.2 with
    | some x => ∃ d, r = .Ok d ∧ LandedIs role H.l d x y.1 ∧ good x
    | none => r = .Err .Malformed
  | .follower => if (cutBy (H.l.fields.flatMap (·.common H.l.task)) y.1).isSome ∧ y.2 = [] then
      ∃ d, r = .Ok d ∧ ∀ p x, H.l.cut y.1 p = some x → LandedIs role H.l d x y.1 ∧ good x else r = .Err .Malformed
theorem Takes.mono {y good good' r} (h : Takes X role H y good r) (i : ∀ x, good x → good' x) : Takes X role H y good' r := by
  unfold Takes at *
  cases role <;> dsimp only at h ⊢
  · split at h
    · obtain ⟨d, a, b, c⟩ := h; exact ⟨d, a, b, i _ c⟩
    · exact h
  · split at h
    · obtain ⟨d, a, b, c⟩ := h; exact ⟨d, a, b, i _ c⟩
    · exact h
  · split at h
    · obtain ⟨d, a, b⟩ := h; rw [if_pos ‹_›]; exact ⟨d, a, fun p x hx => ⟨(b p x hx).1, i _ (b p x hx).2⟩⟩
    · rwa [if_neg ‹_›]
/-- The tag of party j in the field f fails. -/
def Fails (X : Tables) (H : Here G) (x : Cut G) (f : MoulinMajority.Field G) (j : Party G) : Prop := match f with
  | .echo w .. => x.pieceOf f j ≠ H.tagAt X w j H.l.party (x.bytes j)
  | .batched w _ => (x.pieceOf f j).drop ((x.pieceOf f j).length - 32) ≠ H.tagAt X w j H.l.party ((x.pieceOf f j).take ((x.pieceOf f j).length - 32))
  | _ => False
theorem mem_spoiled {x : Cut G} {c p : Bytes} (ok : RoundOk H.l) (hc : H.l.cut c p = some x) {j : Party G} :
    j ∈ H.spoiledAt X x ↔ ∃ f ∈ H.l.fields, j ∈ f.sources H.l.task H.l.party ∧ Fails X H x f j := by
  unfold Here.spoiledAt
  conv_lhs => rw [cut_ps ok hc]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨⟨f, m, i, hi, rfl⟩, e⟩, rfl⟩
    exact ⟨f, m, hi, by cases f <;> first | cases e | simpa [Fails] using e⟩
  · rintro ⟨f, m, hi, e⟩
    exact ⟨_, ⟨⟨f, m, j, hi, rfl⟩, by cases f <;> first | cases e | simpa [Fails] using e⟩, rfl⟩
theorem source_facts (ok : RoundOk H.l) {f : MoulinMajority.Field G} (m : f ∈ H.l.fields) (ht : isTagged f) {j : Party G} (hj : j ∈ f.sources H.l.task H.l.party) :
    j ∈ f.senders H.l.task ∧ j ∈ partyList H.l.task ∧ j ≠ H.l.party := by
  rw [sources_plain (by rintro m rfl; cases ht), List.mem_filter] at hj
  exact ⟨hj.1, (ok.senders f m).2 hj.1, fun e => (ok.targets f m j).2.2 (by simpa [e] using hj.2)⟩
variable {d : wire.Landed} {x : Cut G} {common : Bytes}
theorem ChannelIs.tag_fails_spec (h : ChannelIs .live early skew ch H) (hn : H.l.n ≠ 0) (hk : H.Keyed) (D : LandedIs .live H.l d x common)
    {n p : Usize} {f : MoulinMajority.Field G} (hf : H.l.fields[n.val]? = some f) (ht : isTagged f) {j : Party G} (hj : j ∈ f.sources H.l.task H.l.party)
    (e : p.val = placeOf H.l.task j) {y : Slice U8} (hy : bytes y.val = x.pieceOf f j) :
    channel.Channel.tag_fails (X := X.ext) ch d n p y ⦃ r => r = true ↔ Fails X H x f j ⦄ := by
  obtain ⟨hn', F, m⟩ := D.field_at hf
  obtain ⟨q, hc, -⟩ := D.cut
  obtain ⟨s1, s2, s3⟩ := source_facts D.ok m ht hj
  have len := (piece_fits D.ok hc m hj).length
  have tag : wire.TAG.val = 32 := by simp [wire.TAG]
  have me := h.me_eq (by simp)
  have l32 : 32 ≤ y.val.length := by
    rw [← bytes_length, hy, len]; cases f <;> first | exact Nat.le_add_left _ _ | cases ht
  unfold channel.Channel.tag_fails
  rw [vec_at _ _ hn', bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨row, τ, _, _, h1, h2⟩
  have yl : (x.pieceOf f j).length - 32 = i.val := by rw [← hy, bytes_length]; scalar_tac
  rw [route_eq, F.route, bind_tc_ok]
  cases f <;> cases ht
  · rw [if_pos (by simp [routeOf])]
    refine spec_bind (D.entry_spec hf rfl s1 e) fun s hs => spec_bind (h.tag_spec hn hk (by rw [deref_val]; exact F.called) s2 h.member s3
      (.inr rfl) e me s) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨b, hb⟩
    have : i.val = 0 := by rw [← yl, len]; rfl
    rw [to_slice_val, ha, hs, h2, this, List.drop_zero, hy] at hb
    simp only [Fails, ne_eq, eq_comm (a := x.pieceOf _ j), ← hb]; simp
  · rw [if_neg (by simp [routeOf])]
    refine spec_bind (h.tag_spec hn hk (by rw [deref_val]; exact F.called) s2 h.member s3 (.inr rfl) e me row) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [to_slice_val, ha, h1, h2, bytes_take, bytes_drop, hy, ← yl] at hb
    simp only [Fails, ne_eq, eq_comm (a := List.drop _ _), ← hb]; simp
/-- r is the least place of a party with the property P, or the count of parties where there is none. -/
def Least (t : MoulinMajority.Task G) (P : Party G → Prop) (r : ℕ) : Prop :=
  (r = (partyList t).length ∨ ∃ j, P j ∧ r = placeOf t j) ∧ r ≤ (partyList t).length ∧ ∀ j, P j → r ≤ placeOf t j
theorem Least.min {t : MoulinMajority.Task G} {P Q : Party G → Prop} {a c : ℕ} (h : Least t P a) (k : Least t Q c) : Least t (fun j => P j ∨ Q j) (Min.min a c) := by
  refine ⟨?_, (min_le_left ..).trans h.2.1, fun j u => u.elim (fun u => (min_le_left ..).trans (h.2.2 j u)) fun u => (min_le_right ..).trans (k.2.2 j u)⟩
  rcases le_total a c with e | e
  · rw [min_eq_left e]; exact h.1.imp_right fun ⟨j, u, v⟩ => ⟨j, .inl u, v⟩
  · rw [min_eq_right e]; exact k.1.imp_right fun ⟨j, u, v⟩ => ⟨j, .inr u, v⟩
theorem Least.congr {t : MoulinMajority.Task G} {P Q : Party G → Prop} {a : ℕ} (h : Least t P a) (e : ∀ j, P j ↔ Q j) : Least t Q a := by
  rwa [← show P = Q from funext fun j => propext (e j)]
theorem ChannelIs.false_tag_spec (h : ChannelIs .live early skew ch H) (hn : H.l.n ≠ 0) (hk : H.Keyed) (D : LandedIs .live H.l d x common)
    {n : Usize} {f : MoulinMajority.Field G} (hf : H.l.fields[n.val]? = some f) (ht : isTagged f) :
    channel.Channel.false_tag (X := X.ext) ch d n 0#usize ⦃ r =>
      Least H.l.task (fun j => j ∈ f.sources H.l.task H.l.party ∧ Fails X H x f j) r.val ⦄ := by
  obtain ⟨hn', F, m⟩ := D.field_at hf
  obtain ⟨q, hc, -⟩ := D.cut
  have np : ∀ m, f ≠ .packed m := by rintro m rfl; cases ht
  have e2 (i) : f.pieceAt H.l.task i = f.piece H.l.task := by cases f <;> first | exact absurd rfl (np _) | rfl
  unfold channel.Channel.false_tag channel.Channel.false_tag_loop
  rw [vec_at _ _ hn', bind_tc_ok]
  refine spec_bind (F.sources_spec D.ok m h.member (h.me_eq (by simp)) np) fun s hs => spec_bind h.group.size_spec fun z hz => ?_
  have sl : s.val.length = (f.sources H.l.task H.l.party).length := by simpa [placesOf] using congrArg List.length hs
  refine index_loop _ (fun k (r : Usize) => Least H.l.task (fun j => j ∈ (f.sources H.l.task H.l.party).take k ∧ Fails X H x f j) r.val) _
    0#usize s.len _ (by simp) ⟨.inl hz, hz.le, by simp⟩ ?_ ?_
  · intro k it it' r hk' u hr
    have hq : k.val < s.val.length := by simpa using hk'
    have ey : s.val[k.val].val = placeOf H.l.task (f.sources H.l.task H.l.party)[k.val] := by
      have := congrArg (·[k.val]?) hs
      simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem (sl ▸ hq), Option.map_some, Option.some.injEq] using this
    have mj := List.getElem_mem (sl ▸ hq : k.val < (f.sources H.l.task H.l.party).length)
    simp only [channel.Channel.false_tag_loop.body, u, bind_tc_ok]
    refine spec_bind (D.private_at (by simp) hf) fun y hy => ?_
    have yl : y.val.length = (f.sources H.l.task H.l.party).length * ((f.piece H.l.task).1.size + (f.piece H.l.task).2) := by
      rw [← bytes_length, hy, List.length_flatMap, List.map_congr_left fun i hi => ((piece_fits D.ok hc m hi).length.trans (by rw [e2]))]; simp
    step as ⟨w, hw⟩
    refine spec_bind (D.piece_spec (by simp) hf np (List.getElem?_eq_getElem (sl ▸ hq)) (by
      rw [hw]; simp only [Slice.len_val, Slice.length, vec_len_val, yl, sl]; exact Nat.mul_div_cancel_left _ (by omega))) fun z' hz' => ?_
    simp only [vec_at' _ _ hq, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    refine spec_bind (h.tag_fails_spec hn hk D hf ht mj ey hz') fun b hb => ?_
    simp only [List.take_succ_eq_append_getElem (sl ▸ hq), List.mem_append, List.mem_singleton]
    split
    · step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      have : r'.val = min r.val (placeOf H.l.task (f.sources H.l.task H.l.party)[k.val]) := by rw [hr', ← ey]; simp
      rw [this]
      refine (hr.min (Q := (· = (f.sources H.l.task H.l.party)[k.val])) ⟨.inr ⟨_, rfl, rfl⟩, (placeOf_lt (source_facts D.ok m ht mj).2.1).le,
        fun j e => e ▸ le_rfl⟩).congr fun j => ⟨fun u => u.elim (fun u => ⟨.inl u.1, u.2⟩) fun u => ⟨.inr u, u ▸ hb.1 ‹_›⟩,
          fun u => u.1.imp (⟨·, u.2⟩) id⟩
    · exact (spec_ok _).2 ⟨_, rfl, hr.congr fun j => ⟨fun u => ⟨.inl u.1, u.2⟩, fun u => ⟨u.1.resolve_right fun e => ‹¬ _› (hb.2 (e ▸ u.2)), u.2⟩⟩⟩
  · intro it it' r u hr
    simp only [channel.Channel.false_tag_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [sl])] at hr⟩
theorem ChannelIs.test_loop_spec (h : ChannelIs .live early skew ch H) (hf : Flies .live H) (D : LandedIs .live H.l d x common)
    {listed : alloc.vec.Vec (alloc.vec.Vec U8)} (hl : List.Forall₂ (fun (e : alloc.vec.Vec U8) f => H.l.party ∈ f.senders H.l.task →
      bytes e.val = H.entryAt X H.l.last f) listed.val H.l.fields) {z : Usize} (hz : z.val = (partyList H.l.task).length) :
    channel.Channel.test_loop (X := X.ext) ⟨0#usize, d.fields.len⟩ ch.group ch.me ch.session ch.view ch.round ch.pair_keys ch.tail
      ch.session_keys ch.fields ch.listed listed d true z ⦃ r => r.1 = d ∧
        (r.2.1 = true ↔ ∀ f ∈ H.l.fields, isListed f → H.l.party ∈ f.senders H.l.task → x.bytes H.l.party = H.entryAt X H.l.last f) ∧
        Least H.l.task (· ∈ H.spoiledAt X x) r.2.2.val ⦄ := by
  obtain ⟨q, hc, -⟩ := D.cut
  have n := D.count; have n2 := hl.length_eq
  unfold channel.Channel.test_loop
  refine index_loop _ (fun k (s : Bool × Usize) => (s.1 = true ↔ ∀ f ∈ H.l.fields.take k, isListed f → H.l.party ∈ f.senders H.l.task →
      x.bytes H.l.party = H.entryAt X H.l.last f) ∧
    Least H.l.task (fun j => ∃ f ∈ H.l.fields.take k, j ∈ f.sources H.l.task H.l.party ∧ Fails X H x f j) s.2.val) _ 0#usize d.fields.len _ (by simp)
    ⟨by simp, .inl hz, hz.le, by simp⟩ ?_ ?_
  · rintro i it it' ⟨kept, b⟩ hi u ⟨h1, h2⟩
    have hi' : i.val < d.fields.val.length := by simpa using hi
    have hf' : H.l.fields[i.val]? = some H.l.fields[i.val] := List.getElem?_eq_getElem (n ▸ hi')
    have t := List.take_succ_eq_append_getElem (n ▸ hi' : i.val < H.l.fields.length)
    have E := hl.get (n2 ▸ n ▸ hi') (n ▸ hi')
    simp only [List.get_eq_getElem] at E
    generalize H.l.fields[i.val] = f at hf' t E
    obtain ⟨_, F, m⟩ := D.field_at hf'
    simp only [channel.Channel.test_loop.body, u, secret_deref, bind_tc_ok]
    step as ⟨c, hc'⟩
    subst hc'
    have ie : alloc.vec.Vec.index_usize (α := secret.Secret (alloc.vec.Vec U8)) listed i = .ok listed.val[i.val] := vec_at' listed i (n2 ▸ n ▸ hi')
    simp only [route_eq, F.route, vec_at' _ i hi', ie, bind_tc_ok]
    have own (hl : isListed f) : (do
        let b1 ← ch.among d.fields.val[i.val].from.deref
        if b1 then do
          let b2 : Bool ← if kept then (do
            let s3 ← d.entry i ch.me
            channel.same s3 (alloc.vec.Vec.deref listed.val[i.val])) else .ok false
          .ok (b2, it')
        else .ok (kept, it')) ⦃ r => r.2 = it' ∧ (r.1 = true ↔ ∀ f ∈ H.l.fields.take (i.val + 1), isListed f → H.l.party ∈ f.senders H.l.task →
          x.bytes H.l.party = H.entryAt X H.l.last f) ⦄ := by
      refine spec_bind (h.among (hf.ok.senders f m).2 (by rw [deref_val]; exact F.senders)) fun b1 hb1 => ?_
      simp only [t, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← h1]
      split
      · have c : H.l.party ∈ f.senders H.l.task := (of_decide_eq_true (hb1 ▸ ‹b1 = true›)).2
        cases kept
        · simp
        · simp only [if_true, LawfulMonad.bind_assoc]
          refine spec_bind (D.entry_spec hf' hl c (h.me_eq (by simp))) fun s hs => spec_bind (same_spec _ _) fun b2 hb2 => (spec_ok _).2 ⟨rfl, ?_⟩
          rw [hb2, hs, deref_val, E c]; simp [hl, c]
      · have c : H.l.party ∉ f.senders H.l.task := fun w => ‹¬ b1 = true› (hb1 ▸ decide_eq_true ⟨by simp, w⟩)
        simp [c]
    refine spec_bind (Pₘ := fun r : Bool × Span => r.2 = it' ∧ (r.1 = true ↔ ∀ f ∈ H.l.fields.take (i.val + 1), isListed f →
      H.l.party ∈ f.senders H.l.task → x.bytes H.l.party = H.entryAt X H.l.last f)) ?_ ?_
    · by_cases hl : isListed f
      · have := own hl
        cases f <;> cases hl <;> simp only [routeOf, reduceCtorEq, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact this
      · have : kept = true ↔ ∀ f ∈ H.l.fields.take (i.val + 1), isListed f → H.l.party ∈ f.senders H.l.task → x.bytes H.l.party = H.entryAt X H.l.last f := by
          simp only [t, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← h1]; simp [hl]
        cases f <;> first | exact absurd rfl hl | (simp only [routeOf, reduceCtorEq, decide_false, if_false, Bool.false_eq_true]; exact (spec_ok _).2 ⟨rfl, this⟩)
    rintro ⟨k1, it1⟩ ⟨rfl, hk1⟩
    have tagged (ht : isTagged f) : (do
        let i2 ← channel.Channel.false_tag (X := X.ext) ch d i 0#usize
        let blamed1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize b i2
        .ok (ControlFlow.cont (it1, k1, blamed1)) : Result (ControlFlow (Span × Bool × Usize) (wire.Landed × Bool × Usize))) ⦃ r => ∃ s' : Bool × Usize,
          r = .cont (it1, s') ∧ (s'.1 = true ↔ ∀ f ∈ H.l.fields.take (i.val + 1), isListed f → H.l.party ∈ f.senders H.l.task →
            x.bytes H.l.party = H.entryAt X H.l.last f) ∧
          Least H.l.task (fun j => ∃ f ∈ H.l.fields.take (i.val + 1), j ∈ f.sources H.l.task H.l.party ∧ Fails X H x f j) s'.2.val ⦄ := by
      obtain ⟨n0, ky⟩ := hf.keyed rfl ⟨f, m, ht⟩
      refine spec_bind (h.false_tag_spec n0 ky D hf' ht) fun y hy => ?_
      step as ⟨b', hb'⟩
      refine ⟨_, rfl, hk1, ?_⟩
      rw [show b'.val = min b.val y.val by rw [hb']; simp]
      exact (h2.min hy).congr fun j => by simp [t, or_and_right, exists_or]
    have quiet (ht : ¬ isTagged f) : Least H.l.task (fun j => ∃ f ∈ H.l.fields.take (i.val + 1), j ∈ f.sources H.l.task H.l.party ∧ Fails X H x f j) b.val :=
      h2.congr fun j => by
        have : ¬ Fails X H x f j := by cases f <;> first | exact absurd rfl ht | exact id
        simp [t, or_and_right, exists_or, this]
    cases f <;> simp only [routeOf, reduceCtorEq, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
      first | exact tagged rfl | exact (spec_ok _).2 ⟨_, rfl, hk1, quiet (by simp [isTagged])⟩
  · rintro it it' ⟨kept, b⟩ u ⟨h1, h2⟩
    simp only [channel.Channel.test_loop.body, u, bind_tc_ok]
    rw [List.take_of_length_le (by simp [n])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2.congr fun j => (mem_spoiled hf.ok hc).symm⟩
theorem take_vec {T : Type} (v : alloc.vec.Vec T) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) v = ok (v, alloc.vec.Vec.new T) := by
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
/-- The model's tests on a reply that is cut, in the terms of the code's loop. -/
theorem testAt_cases (hf : Flies .live H) {c p : Bytes} (hc : H.l.cut c p = some x) {r : ℕ} (hr : Least H.l.task (· ∈ H.spoiledAt X x) r) :
    H.testAt X c p = if ¬ ∀ f ∈ H.l.fields, isListed f → H.l.party ∈ f.senders H.l.task → x.bytes H.l.party = H.entryAt X H.l.last f then .error (.changed, none)
      else match (partyList H.l.task)[r]? with
        | none => .ok x | some j => if H.l.task.attempts = 0 then .error (.falseTag, none) else .error (.blame, some (le 1 (H.l.task.number j))) := by
  have ok := hf.ok; have S := ok.sound
  unfold Here.testAt
  rw [hc]
  dsimp only
  refine if_congr ⟨fun ⟨y, hy, e⟩ u => ?_, fun u => ?_⟩ rfl ?_
  · obtain ⟨a, b, c'⟩ := listed_mem ok hc hy
    have := listed_eq ok hc a b c'
    rw [show x.listed H.l.party = some y from hy] at this
    exact e ((congrArg (·.2) (Option.some.inj this)).trans (u _ a b c'))
  · push Not at u
    obtain ⟨f, a, b, c', e⟩ := u
    exact ⟨_, listed_eq ok hc a b c', e⟩
  have bad (j) (hj : j ∈ H.spoiledAt X x) : j ∈ (H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x) ∧ j ∈ partyList H.l.task := by
    obtain ⟨f, m, hs, e⟩ := (mem_spoiled ok hc).1 hj
    have ht : isTagged f := by cases f <;> first | rfl | cases e
    obtain ⟨-, a, b⟩ := source_facts ok m ht hs
    exact ⟨mem_filter.2 ⟨mem_erase.2 ⟨b, hf.echoes f m ht j hs⟩, hj⟩, a⟩
  rcases hr.1 with e | ⟨j, hj, e⟩
  · have : (H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x) = ∅ := filter_eq_empty_iff.2 fun j _ hj => by
      have := hr.2.2 j hj; have := placeOf_lt (bad j hj).2; omega
    rw [this, e, List.getElem?_eq_none le_rfl]; rfl
  · rw [e, party_at (bad j hj).2]
    obtain ⟨i, hi⟩ := Finset.min_of_mem (bad j hj).1
    rw [hi]
    show (if _ then _ else _) = if _ then _ else _
    split
    · rfl
    · have mi := (mem_filter.1 (Finset.mem_of_min hi)).2
      have nw : H.l.task.receivers = ∅ := by
        rename_i h0; revert h0; cases H.l.task <;> simp [Task.attempts, Task.receivers]
      have old (k) (hk : k ∈ H.spoiledAt X x) : k ∈ H.l.task.parties := by simpa [nw] using mem_partiesOf.1 (bad k hk).2
      have le1 : i ≤ j := Finset.min_le_of_eq (bad j hj).1 hi
      have le2 : ¬ i < j := fun u => by have := (S.place_lt_old (old i mi) (old j hj)).2 u; have := hr.2.2 i mi; omega
      rw [le_antisymm le1 (not_lt.1 le2)]
/-- The tests leave the channel as it was, but closed. -/
theorem ChannelIs.test_spec (h : ChannelIs role early skew ch H) (hf : Flies role H) (hw : Waits X role ch H) (incoming : Slice U8) :
    channel.Channel.test (X := X.ext) ch incoming ⦃ r => Takes X role H (unframe (bytes incoming.val)) (fun _ => True) r.1 ∧
      r.2 = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ⦄ := by
  have ok := hf.ok; have S := ok.sound
  unfold channel.Channel.test
  simp only [take_vec, bind_tc_ok]
  step as ⟨b, hb⟩
  have : b = false := by
    have := hw.1.fields.length_eq
    rw [hb, List.isEmpty_eq_false_iff, ← List.length_pos_iff, this, List.length_pos_iff]; exact hw.2
  simp only [this, require_eq, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (cut_spec (role := role) ok h.group h.member hw.1.fields h.me incoming) fun o ho => ?_
  change CutsAs role H.l (unframe (bytes incoming.val)) o at ho
  generalize unframe (bytes incoming.val) = y at ho
  have h' := h.fields (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
  cases o with
  | none =>
    refine (spec_ok _).2 ⟨?_, rfl⟩
    unfold CutsAs at ho
    cases role <;> simp only [reduceCtorEq, if_true, if_false, Takes] at ho ⊢
    · cases hc : H.l.cut y.1 y.2
      · simp only [Here.testAt, hc]; exact ⟨_, rfl, fun _ => rfl⟩
      · simp [hc] at ho
    · cases hc : H.l.cut y.1 y.2
      · trivial
      · simp [hc] at ho
    · split
      · rw [if_pos ‹_›] at ho; simp at ho
      · trivial
  | some d =>
    dsimp only
    refine spec_bind h.group.size_spec fun z hz => ?_
    unfold channel.Channel.pair_keys_due
    simp only [secret_deref, bind_tc_ok]
    step as ⟨e, he⟩
    have k := h.keys
    by_cases r : role = .live
    · subst r
      have := placeOf_lt h.member
      rw [if_pos rfl] at k
      have : e = false := by rw [he, List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
      simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, bind_tc_ok]
      unfold CutsAs at ho
      rw [if_neg (by simp)] at ho
      cases hc : H.l.cut y.1 y.2 with
      | none => simp [hc] at ho
      | some x =>
        simp only [hc, Option.some.injEq, exists_eq_left'] at ho
        refine spec_bind (h'.test_loop_spec hf ho (hw.1.entries.imp fun _ _ u => u (by simp)) hz) ?_
        rintro ⟨_, kept, bl⟩ ⟨rfl, h1, h2⟩
        simp only [uncurry_apply_pair, Takes, testAt_cases hf hc h2, ← h1]
        cases kept
        · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Names]
        simp only [if_true, not_true_eq_false, if_false, bind_tc_ok]
        refine spec_bind h.group.size_spec fun z' hz' => ?_
        dsimp only at h2
        split
        · rw [spec_ok, List.getElem?_eq_none (by scalar_tac)]; exact ⟨⟨_, rfl, ho, trivial⟩, rfl⟩
        have lt : bl.val < (partyList H.l.task).length := by have := h2.2.1; scalar_tac
        have blame (h0 : H.l.task.attempts ≠ 0) : (do
            let a ← ch.group.number bl
            let i2 ← Array.index_usize a 0#usize
            .ok (core.result.Result.Err (Abort.Complaint i2), { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ }) :
              Result (core.result.Result wire.Landed Abort × channel.Channel)) ⦃ r => (∃ a, r.1 = .Err a ∧ ∀ l : Line, Names a .blame
                { l with left := some (some (le 1 (H.l.task.number (partyList H.l.task)[bl.val]))) }) ∧
              r.2 = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ⦄ := by
          refine spec_bind (h.group.number_spec (List.getElem_mem lt) (S.placeOf_at lt).symm) fun a ha => ?_
          step as ⟨i, hi⟩
          refine ⟨_, rfl, fun l => ⟨i, rfl, ?_⟩⟩
          have : [byte i] = (bytes a.val).take 1 := by
            have hl : a.val.length = 2 := a.property
            rw [hi, ← bytes_take, List.take_succ_eq_append_getElem (by omega)]; rfl
          rw [this, ha]; rfl
        rw [List.getElem?_eq_getElem lt]
        simp only [kind_eq, h.group.kind, bind_tc_ok, decide_eq_true_eq]
        have tr := S.attempts_ne
        split
        · have := tr.2 (.inl ‹_›); simp only [if_neg this]; exact blame this
        · split
          · have := tr.2 (.inr ‹_›); simp only [if_neg this]; exact blame this
          · have : H.l.task.attempts = 0 := by_contra fun u => by have := tr.1 u; tauto
            simp only [if_pos this]; exact (spec_ok _).2 ⟨⟨_, rfl, fun _ => rfl⟩, rfl⟩
    · rw [if_neg r] at k
      have : e = true := by simp [he, k]
      simp only [this, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
      unfold channel.Channel.test_loop
      refine spec_bind (index_loop _ (fun _ s => s = (true, z)) (fun s => s = (d, true, z)) 0#usize 0#usize _ le_rfl rfl
        (fun i _ _ _ hi => absurd hi (by simp)) ?_) ?_
      · rintro it it' _ u rfl
        simp only [channel.Channel.test_loop.body, u, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl⟩
      rintro _ rfl
      simp only [uncurry_apply_pair, if_true, bind_tc_ok]
      refine spec_bind h.group.size_spec fun z' hz' => ?_
      rw [if_pos (UScalar.eq_of_val_eq (hz.trans hz'.symm)), spec_ok]
      refine ⟨?_, rfl⟩
      unfold CutsAs at ho
      cases role <;> simp only [reduceCtorEq, if_true, if_false, Takes] at ho ⊢
      · exact absurd rfl r
      · cases hc : H.l.cut y.1 y.2 <;> simp only [hc, Option.some.injEq, exists_eq_left'] at ho
        exact ⟨_, rfl, ho, trivial⟩
      · split
        · rw [if_pos ‹_›] at ho
          obtain ⟨_, ⟨⟩, u⟩ := ho
          exact ⟨_, rfl, fun p x hx => ⟨u p x hx, trivial⟩⟩
        · rw [if_neg ‹_›] at ho; cases ho
theorem chained_spec (v : Array U8 64#usize) (c : Slice U8) {t : Slice U8} (ht : t.val = []) :
    channel.chained (X := X.ext) v c t ⦃ r => bytes r.val = hashed X "view" [bytes v.val, bytes c.val] ⦄ := by
  unfold channel.chained
  step as ⟨b, hb⟩
  rw [if_pos (by simp [hb, ht])]
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (hash_hashed X label_view _) fun r e => by simpa [parts] using e
/-- What passes the tests is read as some cut of the reply, and Takes then asks good of each such cut. -/
theorem Takes.ok {y good} (h : Takes X role H y (fun _ => True) (.Ok d)) : (∃ x, LandedIs role H.l d x y.1) ∧
    ((∀ x, LandedIs role H.l d x y.1 → good x) → Takes X role H y good (.Ok d)) := by
  unfold Takes at *
  cases role <;> dsimp only at h ⊢
  · split at h
    · obtain ⟨_, ⟨⟩, a, -⟩ := h; exact ⟨⟨_, a⟩, fun g => ⟨_, rfl, a, g _ a⟩⟩
    · obtain ⟨_, ⟨⟩, -⟩ := h
  · split at h
    · obtain ⟨_, ⟨⟩, a, -⟩ := h; exact ⟨⟨_, a⟩, fun g => ⟨_, rfl, a, g _ a⟩⟩
    · cases h
  · split at h
    · rename_i c
      obtain ⟨_, ⟨⟩, a⟩ := h
      obtain ⟨p, hp⟩ := exists_private H.l
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((cut_isSome H.l _ p).2 ⟨c.1, hp⟩)
      exact ⟨⟨x, (a p x hx).1⟩, fun g => by rw [if_pos c]; exact ⟨_, rfl, fun p x hx => ⟨(a p x hx).1, g _ (a p x hx).1⟩⟩⟩
    · cases h
theorem Takes.err {y good good' a} (h : Takes X role H y good (.Err a)) : Takes X role H y good' (.Err a) := by
  unfold Takes at *
  cases role <;> dsimp only at h ⊢
  · split at h
    · obtain ⟨_, ⟨⟩, -⟩ := h
    · exact h
  · split at h
    · obtain ⟨_, ⟨⟩, -⟩ := h
    · exact h
  · split at h
    · obtain ⟨_, ⟨⟩, -⟩ := h
    · rwa [if_neg ‹_›]
theorem err_residual {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- A reply past the first. After an abort the channel still holds H. -/
theorem ChannelIs.take_spec (h : ChannelIs role early skew ch H) (hf : Flies role H) (hw : Waits X role ch H) (hn : H.l.n ≠ 0)
    (incoming : Slice U8) : channel.Channel.take (X := X.ext) ch incoming ⦃ r => let y := unframe (bytes incoming.val)
      Takes X role H y (fun x => ChannelIs role early skew r.2 { H with l := H.linkAt X x y.1 }) r.1 ∧ Closed r.2 ∧
        ((∃ a, r.1 = .Err a) → r.2.round = ch.round) ∧ r.2.session = ch.session ∧ r.2.me = ch.me ∧ r.2.group = ch.group ⦄ := by
  unfold channel.Channel.take
  refine spec_bind (h.test_spec hf hw incoming) ?_
  rintro ⟨r, _⟩ ⟨h1, rfl⟩
  cases r with
  | Err a =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, err_residual]
    exact (spec_ok _).2 ⟨h1.err, rfl, fun _ => rfl, rfl, rfl, rfl⟩
  | Ok d =>
    obtain ⟨⟨x₀, D⟩, k⟩ := h1.ok (good := fun x => ∀ c : channel.Channel, c.round.val = ch.round.val + 1 →
      bytes c.view.val = hashed X "view" [H.l.digest, (unframe (bytes incoming.val)).1] → c = { ch with
        fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _, view := c.view, round := c.round } →
      ChannelIs role early skew c { H with l := H.linkAt X x (unframe (bytes incoming.val)).1 })
    have := h.round; have := h.small; have := hf.ok.rounds hw.2; have := hf.ok.sound.max
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind D.all_spec fun s hs => spec_bind (chained_spec _ _ (by rw [deref_val]; exact h.tail)) fun a ha => ?_
    step as ⟨i, hi⟩
    refine ⟨(k fun x _ c e1 e2 e3 => ?_).mono fun x u => u _ hi (by rw [ha, hs, h.view hn]) rfl, rfl, by simp⟩
    rw [e3]
    exact ⟨h.group, h.member, h.me, fun _ => (h.session hn).trans (if_neg hn).symm, fun _ => e2.trans (by simp [Here.linkAt, hn]),
      by show c.round.val + H.l.start = H.l.n + 1 + 1 + skew; omega, h.small, h.keys, h.own, h.runs, h.erased, h.tail⟩
/-- The first reply, where the code's task gives the session identifier on the listed nonces. -/
theorem ChannelIs.open_spec (h : ChannelIs role early 0 ch H) (hf : Flies role H) (hw : Waits X role ch H) (h0 : H.l.n = 0 ∧ H.l.start = 0)
    (h1 : H.l.fields.head? = some .nonces) {task : committee.Task}
    (hs : ∀ (v : Slice U8) (ns : List Bytes), bytes v.val = ns.flatten → ns.length ≤ 256 → (∀ n ∈ ns, n.length = 64) →
      committee.Task.session (X := X.ext) task v ⦃ r => bytes r.val = hashed X "rid" (H.l.parts ++ ns) ⦄)
    (incoming : Slice U8) : channel.Channel.open (X := X.ext) ch task incoming ⦃ r => let y := unframe (bytes incoming.val)
      Takes X role H y (fun x => ChannelIs role early 0 r.2 { H with l := H.linkAt X x y.1 }) r.1 ∧ Closed r.2 ∧
        ((∃ a, r.1 = .Err a) → r.2.round = ch.round) ⦄ := by
  unfold channel.Channel.open
  refine spec_bind (h.test_spec hf hw incoming) ?_
  rintro ⟨r, _⟩ ⟨h2, rfl⟩
  cases r with
  | Err a =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, err_residual]
    exact (spec_ok _).2 ⟨h2.err, rfl, fun _ => rfl⟩
  | Ok d =>
    have f0 : H.l.fields[(0#usize).val]? = some .nonces := by rw [← h1, List.head?_eq_getElem?]; rfl
    have m := List.mem_of_getElem? f0
    generalize unframe (bytes incoming.val) = y at h2 ⊢
    obtain ⟨⟨x₀, D⟩, -⟩ := h2.ok (good := fun _ => True)
    have cutAt (x) (D : LandedIs role H.l d x y.1) : sliceAt (commonSizes H.l) 0 y.1 = ((partyList H.l.task).map x.bytes).flatten ∧
        ∀ n ∈ (partyList H.l.task).map x.bytes, n.length = 64 := by
      obtain ⟨p, hc, -⟩ := D.cut
      refine ⟨listed_slice D.ok hc f0 rfl, fun n hn => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
      exact bytes_size D.ok hc m rfl hj
    have same (x) (D' : LandedIs role H.l d x y.1) : H.ridAt X x = H.ridAt X x₀ := by
      have e (z) (Z : LandedIs role H.l d z y.1) : pieces ((partyList H.l.task).map fun _ => 64) (sliceAt (commonSizes H.l) 0 y.1) =
          (partyList H.l.task).map z.bytes := by
        rw [(cutAt z Z).1]
        refine Byte.pieces_flatten _ _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j hj => ?_)))
        exact (cutAt z Z).2 _ (List.mem_map_of_mem hj)
      simp only [Here.ridAt, if_pos h0.1]
      rw [show H.l.task.partyList ++ H.l.task.receiverList = partyList H.l.task from rfl, ← e x D', ← e x₀ D]
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (D.at_spec (List.getElem?_eq_some_iff.1 f0).1) fun s hs' =>
      spec_bind (hs s _ (hs'.trans (cutAt _ D).1) (by simpa using hf.ok.sound.size_le) (cutAt _ D).2) fun a ha =>
      spec_bind D.all_spec fun s1 hs1 => spec_bind (chained_spec _ _ (by rw [deref_val]; exact h.tail)) fun v hv => (spec_ok _).2 ?_
    have ea : bytes a.val = H.ridAt X x₀ := by rw [ha, Here.ridAt, if_pos h0.1]; rfl
    refine ⟨?_, rfl, by simp⟩
    obtain ⟨-, k2⟩ := h2.ok (good := fun x => ChannelIs role early 0 { ch with
      fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _, session := a, view := v, round := 2#usize } { H with l := H.linkAt X x y.1 })
    refine k2 fun x D' => ?_
    exact ⟨h.group, h.member, h.me, fun _ => ea.trans (same x D').symm, fun _ => hv.trans (by simp [Here.linkAt, h0.1, ea, hs1, same x D']),
      by show 2 + H.l.start = H.l.n + 1 + 1 + 0; omega, h.small, h.keys, h.own, h.runs, h.erased, h.tail⟩
theorem Closed.test_eq (h : Closed ch) (incoming : Slice U8) :
    channel.Channel.test (X := X.ext) ch incoming = ok (.Err .OutOfTurn, { ch with listed := alloc.vec.Vec.new _ }) := by
  have e : ch.fields = alloc.vec.Vec.new _ := alloc.vec.Vec.ext _ _ h
  unfold channel.Channel.test
  simp [take_vec, alloc.vec.Vec.is_empty, require_eq, core.result.Result.Insts.CoreOpsTry.branch, err_residual, e]
/-- A closed channel takes no reply. -/
theorem Closed.take_spec (h : Closed ch) (incoming : Slice U8) : channel.Channel.take (X := X.ext) ch incoming ⦃ r =>
    r.1 = .Err .OutOfTurn ∧ r.2 = { ch with listed := alloc.vec.Vec.new _ } ⦄ := by
  unfold channel.Channel.take
  simp [h.test_eq, core.result.Result.Insts.CoreOpsTry.branch, err_residual]
theorem Closed.open_spec (h : Closed ch) (task) (incoming : Slice U8) : channel.Channel.open (X := X.ext) ch task incoming ⦃ r =>
    r.1 = .Err .OutOfTurn ∧ r.2 = { ch with listed := alloc.vec.Vec.new _ } ⦄ := by
  unfold channel.Channel.open
  simp [h.test_eq, core.result.Result.Insts.CoreOpsTry.branch, err_residual]
end Refine.Moulin
