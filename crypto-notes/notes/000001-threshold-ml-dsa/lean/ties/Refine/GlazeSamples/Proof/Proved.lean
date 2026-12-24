import Refine.GlazeSamples.Proof.Proved.Hand
/-! # The calls of relation.rs compute the text -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Glaze (F Runs Words64 cshake sq stream)
open GlazeLasting.Relation (leafOf LeafOk)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Wire (Holding)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

theorem row_spec (a b c : Slice I192) {x y z} (ha : Bigs a.val x) (hb : Bigs b.val y) (hc : Bigs c.val z) (l : a.val.length + b.val.length + c.val.length < 2 ^ 20) :
    relation.row a b c ⦃ r => Bigs r.val (x ++ y ++ z) ⦄ := by
  have := masks_val; have := usize_big
  unfold relation.row
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  simp only [sn, bind_tc_ok]
  refine spec_bind (grow_spec _ (fun _ => rfl) _ a (by simp; omega)) fun r1 e1 => spec_bind (grow_spec _ (fun _ => rfl) _ b (by simp [e1]; omega)) fun r2 e2 => ?_
  refine spec_mono (grow_spec _ (fun _ => rfl) _ c (by simp [e2, e1]; omega)) fun r e => ?_
  rw [Bigs, e, e2, e1, ← ha, ← hb, ← hc]; simp
theorem longer {T} (c : core.clone.Clone T) (v : alloc.vec.Vec T) (n : Usize) (x : T) (hc : c.clone x = ok x) (k : ℕ) (h : n.val = v.val.length + k) :
    alloc.vec.Vec.resize c v n x ⦃ r => r.val = v.val ++ .replicate k x ⦄ := by
  refine spec_mono (alloc.vec.Vec.resize_spec _ _ _ _ hc) fun w hw => ?_
  rw [hw, List.resize, if_pos (by omega), List.take_of_length_le (by omega), h, Nat.add_sub_cancel_left]
theorem lift_spec [K : Quintic.Laws] (vs : alloc.vec.Vec U64) (o : alloc.vec.Vec field.K) (n : Usize) {v t : List F} (h : Holding vs.val (v ++ t)) (l : v.length = n.val)
    (lo : o.val.length = n.val) : relation.list_loop ⟨0#usize, n⟩ vs o ⦃ r => AreE r.val n.val (inK <| v[·]!) ⦄ := by
  have lv := Holding.length h; rw [List.length_append] at lv
  unfold relation.list_loop
  refine range_loop _ n.val (fun k (r : alloc.vec.Vec field.K) => r.val.length = n.val ∧ ∀ i < k, IsE r.val[i]! (inK v[i]!)) _ _ _ rfl (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨I1, I2⟩
    unfold relation.list_loop.body
    simp only [e, bind_tc_ok, sd, sm, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
    step as ⟨f, ef⟩
    have := (holds_of h rfl).2 i.val (by omega); rw [← ef] at this; dsimp only at this
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v] at this
    refine spec_bind (K.of this) fun k hk => spec_bind (vec_mut r i (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, c⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [c, I1], fun j hj => ?_⟩
    rw [c, getElem!_pos _ j (by simp; omega), List.getElem_set]
    split
    · obtain rfl : i.val = j := ‹_›
      rw [IsE, inK, Kq.coords_lift]; exact hk
    · have := I2 j (by omega); rwa [getElem!_pos r.val] at this
  · rintro it r e ⟨I1, I2⟩
    unfold relation.list_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, fun i hi => by have := I2 i (by omega); rwa [getElem!_pos r.val] at this⟩

variable [Ext] [W : Wide.Laws] [B : Packed.Laws] [L : GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide] [Quintic.Laws] [Vl : Values] [Q : Weigh]
omit L in
attribute [local irreducible] commit packed formed Packed.samples split in
theorem list_runs {b V os key salt leaf x w v K P own} (st : relation.Statement) (p) (prover k : Usize) (path : Slice U8) (kept : relation.Kept) (ok : InputOk st)
    (f : (input st).Formed) (hp : PartsAre p (split cshake (input st))) (ho : Own own os) (lp : path.length < 2 ^ 16) (hk : k.val < 32) (pp : prover.val = P.prover)
    (lw : w.length = count (input st).row.slack ∧ 556 ≤ w.length ∧ w.length ≤ 557) (hb : BegunIs b (input st) V os (557 + 20 * k.val) w.length key salt leaf)
    (fl : Fit (leaf.map (·.1)) ∧ (∀ y ∈ leaf.map (·.2), |y| < 2 ^ 150) ∧ leaf.length = 400) (ht : Tried kept.sent x kept.g.val kept.z.val w v K true) :
    let all := leaf ++ K.sent ++ commit V os key "second" 0 466 (w.drop 466)
    let listed := bytes path.val ++ salt ++ packed (all.map (·.1)) ++ Packed.samples 25 (K.z.map fun a => (a + 2 ^ 24).toNat)
    Runs (relation.list st p prover own path k b x kept) (formed (input st) listed path.length (all.map (·.1))) fun r y => bytes r.1.val = listed ∧ listed.length < 2 ^ 17 ∧
      ListedIs r.2 (input st) P V os key k.val ⟨w.take 400 ++ K.values ++ w.drop 466, all.map (·.2), K.G, K.z, y.1, y.2.1, y.2.2⟩ := by
  intro all listed
  have mv := masks_val; have tv := top_val; have big := usize_big
  obtain ⟨m, ⟨x1, x2, -⟩, x3⟩ := ht.values
  set vals := w.take 400 ++ K.values ++ w.drop 466
  have ev : w.take 400 ++ m ++ w.drop 460 = vals := by
    simp only [vals, x3, List.append_assoc]; congr 2; rw [show 466 = 460 + 6 from rfl, ← List.drop_drop, List.take_append_drop]
  have lh : (w.take 400 ++ K.values).length = 466 := by simp [x3, x2]; omega
  have lv : vals.length = w.length := by simp only [vals, List.length_append] at lh ⊢; simp only [List.length_drop]; omega
  rw [ev] at x1
  have ln : (alloc.vec.Vec.len x.values).val = w.length := by rw [← lv, ← Holding.length x1]; simp
  unfold relation.list
  simp only [sd, sm, zd, sn, Std.lift, bind_tc_ok, alloc.vec.Vec.index, uncurry_apply_pair, ct.open_slice, full_at, slices_eq]
  generalize alloc.vec.Vec.len x.values = n at ln
  refine Runs.step ?_; step as ⟨i, ei⟩
  refine Runs.step (spec_mono error_spec fun c hc => Runs.step (spec_mono (chain_spec 0#usize i hb.draws (named "second" (by simp)) hc (by omega)) fun er he => ?_))
  rw [show i.val = (w.drop 466).length by simp; omega] at he
  refine Runs.step (spec_mono (slice_from b.held.slice _ (by show _ ≤ b.held.val.length; rw [hb.held.length]; omega)) fun s0 e0 => ?_)
  refine Runs.step (spec_mono (slice_from x.values.slice _ (by show _ ≤ x.values.val.length; rw [Holding.length x1]; omega)) fun s1 e1 => ?_)
  refine Runs.step (spec_mono (commit_spec (V := V) (os := os) (first := 466) s0 _ s1 ?_ ?_ (by rw [dv]; exact he)) fun last hl => ?_)
  · have := hb.held.part 466 (w.length - 466) (by omega)
    rw [List.take_of_length_le (by simp [hb.held.length])] at this
    rw [e0, tv, List.length_drop]; exact this
  · have := Holding.drop x1 466; rw [List.drop_left' lh] at this; rw [e1, tv]; exact this
  obtain ⟨f1, f2⟩ := commit_fit V os key "second" 0 466 (w.drop 466)
  have lc := commit_length V os key "second" 0 466 (w.drop 466); rw [List.length_drop] at lc
  obtain ⟨a1, a2⟩ := hb.first.lengths; obtain ⟨b1, b2⟩ := ht.sent.lengths; obtain ⟨c1, c2⟩ := hl.lengths
  have l400 := fl.2.2; have l66 := ht.fit.2.2
  replace c1 : last.samples.val.length = w.length - 466 := c1.trans lc; replace c2 : last.rests.val.length = w.length - 466 := c2.trans lc
  have la : all.length = w.length := by simp only [all, List.length_append]; omega
  refine Runs.step (spec_mono (row_spec _ _ _ (by rw [dv]; exact hb.first.1) (by rw [dv]; exact ht.sent.1) (by rw [dv]; exact hl.1) (by simp; omega)) fun sa ha => ?_)
  refine Runs.step (spec_mono (row_spec _ _ _ (by rw [dv]; exact hb.first.2) (by rw [dv]; exact ht.sent.2) (by rw [dv]; exact hl.2) (by simp; omega)) fun sr hr => Runs.step ?_)
  rw [← List.map_append, ← List.map_append] at ha hr
  replace ha : Bigs sa.val (all.map (·.1)) := ha; replace hr : Bigs sr.val (all.map (·.2)) := hr
  have fa : Fit (all.map (·.1)) := fun y hy => by
    simp only [all, List.map_append, List.mem_append] at hy; exact hy.elim (·.elim (fl.1 y) (ht.fit.1 y)) (f1 y)
  have fr : ∀ y ∈ all.map (·.2), |y| < 2 ^ 150 := fun y hy => by
    simp only [all, List.map_append, List.mem_append] at hy; exact hy.elim (·.elim (fl.2.1 y) (ht.fit.2.1 y)) (f2 y)
  have lsa : sa.val.length = w.length := by simpa [la] using congrArg List.length ha
  have lsr : sr.val.length = w.length := by simpa [la] using congrArg List.length hr
  have lx := Holding.length x1
  step as ⟨_, _⟩
  refine Runs.step (spec_mono (filled _ _ rfl n) fun wd ew => Runs.step (spec_mono (grow_spec _ (fun _ => rfl) _ _ (by simp; omega)) fun v1 ev1 => Runs.step ?_))
  replace ev1 : v1.val = x.values.val := by simpa using ev1
  step as ⟨j1, g1⟩
  refine Runs.step (spec_mono (longer _ v1 j1 _ rfl 20 (by rw [ev1]; omega)) fun v2 ev2 => Runs.step ?_)
  step as ⟨j2, g2⟩
  refine Runs.step (spec_mono (longer _ sr j2 _ rfl 20 (by omega)) fun r2 er2 => Runs.step (spec_mono (listed_spec _ f.2.2.2.1) fun lb ⟨_, _⟩ => Runs.step ?_))
  replace lp : path.val.length < 2 ^ 16 := lp
  step as ⟨_, _⟩
  refine Runs.step (spec_mono (append_spec _ (fun _ => rfl) _ path (by simp; omega)) fun o1 q1 => Runs.step (spec_mono (append_spec _ (fun _ => rfl) o1 _ (by simp [q1]; omega)) fun o2 q2 => ?_))
  have lo2 : o2.val.length = path.val.length + 32 := by simp [q2, q1]
  refine Runs.step (spec_mono (pack_spec _ o2 (by rw [dv]; exact ha) fa (by simp; omega) (by simp; omega)) fun o3 q3 => ?_)
  have lo3 : o3.val.length = path.val.length + 32 + (59 * w.length + 7) / 8 := by
    rw [← List.length_map byte, show o3.val.map byte = _ from q3, List.length_append, packed_length, List.length_map, la, bytes, List.length_map, lo2]
  refine Runs.step (spec_mono (z_spec kept.z.deref (by simpa using ht.z.2.1) (by rw [dv]; exact ht.z.2.2 rfl)) fun zb ⟨z1, z2⟩ => ?_)
  refine Runs.step (spec_mono (append_spec _ (fun _ => rfl) o3 _ (by simp; omega)) fun o4 q4 => ?_)
  have lo4 : o4.val.length = o3.val.length + 185 := by simp [q4, z2]
  have e4 : bytes o4.val = listed := by
    rw [q4, bytes_append, dv, z1, q3, q2, bytes_append, q1, dv, ht.z.1, Array.val_to_slice, hb.salt]; simp [listed]
  have key1 := weighed_runs st ok f o4.deref path.len sa.deref kept.g.deref kept.z.deref (by rw [dv]; exact ha) fa (by simp [la]; omega) (by simp; omega)
    ⟨by simpa using ht.g.2.1, by rw [dv]; exact ht.g.2.2⟩ (by simpa using ht.z.2.1)
  rw [dv, dv, dv, e4, ht.g.1, ht.z.1] at key1
  refine after key1 ?_
  rintro ⟨pd, ctx, Wt⟩ ⟨PD, CTX, chi⟩ ⟨w1, w2, w3⟩
  simp only [uncurry_apply_pair]
  step as ⟨j3, g3⟩
  rw [mv] at g3
  refine spec_bind (at_spec hb.vectors ho 557#usize j3 (by simp; omega) (by omega)) fun hd hh => ?_
  have nv : Holding v2.val (vals ++ .replicate 20 0) := by
    rw [ev2, ev1]; exact Holding.append x1 (by rw [Holding, nats, List.map_replicate, List.map_replicate]; simp [moulin_core.field.Fp.ZERO])
  refine spec_bind (lift_spec v2 wd n nv (by omega) (by simp [ew])) fun wk hw => ?_
  refine spec_bind (Q.maps st p _ wk.deref n.val (vals[·]!) f hp (by omega) (by rw [dv]; exact hw)) fun im him => (spec_ok _).2 ⟨e4, ?_, pp, hb.vectors, hb.draws, w3, w1, w2,
    ⟨lv.trans lw.1, by dsimp only; omega, by dsimp only; rw [List.length_map]; omega, fr⟩, ⟨_, nv, List.length_replicate⟩, ⟨.replicate 20 (MoulinUnaided.Ring.big I192.ZERO), ?_, List.length_replicate⟩, ?_, ?_, him⟩
  · rw [← e4, bytes, List.length_map]; omega
  · rw [Bigs, er2, List.map_append, List.map_replicate, show sr.val.map _ = _ from hr]
  · rw [show 20 * k.val = j3.val by omega]; exact hh
  · dsimp only; rw [lv, ← ln]; exact hw

omit W B L Vl Q in
theorem mapM_fold {α β} (f : α → Option β) (l : List α) (acc : List β) : l.foldlM (fun a x => (f x).map fun y => a ++ [y]) acc = (l.mapM f).map (acc ++ ·) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => rw [List.foldlM_cons, List.mapM_cons]; cases f x <;> simp [ih]; cases l.mapM f <;> simp
variable [Tags.Laws modP onP IsP] [Tags.Joins] [Inner.Columns]
omit Vl in
theorem finish_runs {a s P V os key y all} (st : relation.Statement) (p) (listed : alloc.vec.Vec U8) (dest : Slice (Std.Array Usize 2#usize)) (towards : Slice samples.Toward)
    (ha : ListedIs a s P V os key dest.length y) (e : input st = s) (ok : InputOk st) (hp : PartsAre p (split cshake s)) (ht : List.Forall₂ IsToward towards.val all)
    (oks : ∀ x ∈ all, x.tags.Ok) (ld : dest.length < 32) (hd : ∀ x ∈ dest.val, x.val[0]!.val < 2 ^ 20 ∧ x.val[1]!.val < all.length) :
    Runs (relation.finish st p listed a dest towards) ((dest.val.map fun x => (x.val[0]!.val, all[x.val[1]!.val]!)).zipIdx.mapM fun ((h, q), i) => hand s P V os key y i h q.tags.long)
      fun r m => r.listed = listed ∧ bytes r.context.val = y.context ∧ owned r.handed.val = m ∧ m.length = dest.length ∧ ∀ x ∈ m, x.length < 2 ^ 15 := by
  have big := usize_big
  set g := fun i : ℕ => hand s P V os key y i dest.val[i]!.val[0]!.val all[dest.val[i]!.val[1]!.val]!.tags.long
  have : ((dest.val.map fun x => (x.val[0]!.val, all[x.val[1]!.val]!)).zipIdx.mapM fun ((h, q), i) => hand s P V os key y i h q.tags.long) =
      (List.range' 0 (dest.len.val - 0)).foldlM (fun acc i => (g i).map fun m => acc ++ [m]) [] := by
    rw [mapM_fold, show (dest.val.map fun x => (x.val[0]!.val, all[x.val[1]!.val]!)).zipIdx = (List.range' 0 (dest.len.val - 0)).map
      fun i => ((dest.val[i]!.val[0]!.val, all[dest.val[i]!.val[1]!.val]!), i) from List.ext_getElem (by simp) fun i h1 _ => by
        simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range', zero_add, one_mul, getElem!_pos dest.val i (by simpa using h1)], List.mapM_map]
    simp only [List.nil_append, Option.map_id']; rfl
  rw [this]
  unfold relation.finish relation.finish_loop
  refine after (Runs.index_loop _ _ (fun k (x : relation.Listed × alloc.vec.Vec (alloc.vec.Vec U8)) m => ListedIs x.1 s P V os key dest.length y ∧ owned x.2.val = m ∧
    m.length = k ∧ ∀ x ∈ m, x.length < 2 ^ 15) (fun x m => ListedIs x.1 s P V os key dest.length y ∧ owned x.2.val = m ∧ m.length = dest.length ∧ ∀ x ∈ m, x.length < 2 ^ 15)
    0#usize dest.len _ [] (by simp) ⟨ha, rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, o⟩ m - hi e' ⟨I1, I2, I3, I4⟩
    have hi' : i.val < dest.val.length := by simpa using hi
    have lo : o.val.length = i.val := by rw [← I3, ← I2, owned, List.length_map]
    simp only [relation.finish_loop.body, e', bind_tc_ok, sd]
    refine Runs.step ?_; step as ⟨x, ex⟩; refine Runs.step ?_; step with at_bang as ⟨h, eh⟩
    refine Runs.step ?_; step as ⟨x', ex'⟩; refine Runs.step ?_; step with at_bang as ⟨j, ej⟩
    obtain rfl : x' = x := by rw [ex, ex']
    obtain ⟨d1, d2⟩ := hd x' (ex ▸ List.getElem_mem _)
    have := ht.length_eq
    replace ej : j = x'.val[1]! := ej; replace eh : h = x'.val[0]! := eh
    have lj : j.val < towards.val.length := by rw [ej]; omega
    refine Runs.step ?_; step as ⟨t, et⟩
    have tw := ht.get (i := j.val) (by rw [ej]; omega) (by rw [ej]; omega)
    simp only [List.get_eq_getElem, ← et] at tw
    have eg : g i.val = hand s P V os key y i.val h.val all[j.val]!.tags.long := by simp only [g, getElem!_pos dest.val i.val hi', ← ex, ← eh, ← ej]
    rw [eg, getElem!_pos all _ (by rw [ej]; omega)]
    refine Runs.map (hand_runs I1 st p e ok hp i h _ hi' ld (eh ▸ d1) (by rw [dv]; exact tw.1) (oks _ (List.getElem_mem _))) ?_
    rintro ⟨msg, a'⟩ mm - ⟨rfl, h2, h3⟩
    simp only [uncurry_apply_pair]
    step as ⟨o', eo⟩
    exact ⟨_, rfl, h3, by rw [eo, ← I2]; simp [owned], by simp [I3], fun x hx => (List.mem_append.1 hx).elim (I4 x) fun h => List.mem_singleton.1 h ▸ h2⟩
  · rintro it it' ⟨a, o⟩ m e' I
    simp only [relation.finish_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  · rintro ⟨a, o⟩ m ⟨I1, I2⟩
    exact (spec_ok _).2 ⟨rfl, I1.context, I2⟩

variable [Inner.Laws] [Signed]
theorem prove_runs (w64 : Words64) {p P own os all} (s : relation.Statement) (b : relation.Block) (x) (r : I64) (path seed : Slice U8) (dest : Slice (Std.Array Usize 2#usize))
    (towards : Slice samples.Toward) (ok : InputOk s) (sh : (input s).Short) (hp : PlacesIs p P) (ho : Own own os) (hx : LeafOk x) (lp : path.length < 2 ^ 16)
    (ls : seed.length < 2 ^ 32) (ht : List.Forall₂ IsToward towards.val all) (oks : ∀ y ∈ all, y.tags.Ok) (ld : dest.length < 32)
    (hd : ∀ y ∈ dest.val, y.val[0]!.val < 2 ^ 20 ∧ y.val[1]!.val < all.length) :
    Runs (relation.prove s p own b x r path seed dest towards)
      (prove (input s) P os (blockOf b) (leafOf x) r.val (bytes path.val) (bytes seed.val) (dest.val.map fun y => (y.val[0]!.val, all[y.val[1]!.val]!)))
      (Made fun v y => Glaze.text v.listed = y.listed ∧ bytes v.context.val = y.context ∧ owned v.handed.val = y.handed ∧ y.listed.length < 2 ^ 17 ∧
        y.handed.length = dest.length ∧ ∀ m ∈ y.handed, m.length < 2 ^ 15) := by
  unfold relation.prove prove
  refine Runs.step (spec_mono (formed_spec s) fun c hc => ?_)
  split
  case isFalse h => rw [if_pos (.inl (mt hc.2 h))]; exact Runs.ok rfl
  have f := hc.1 ‹_›
  have hd' : decide (s.context ≠ b.context) = true ↔ (input s).context ≠ (blockOf b).context := by
    rw [decide_eq_true_iff]; exact not_congr ⟨fun h => by simp only [input, blockOf, h], fun h => Aeneas.Std.Array.ext _ _ (bytes_inj.1 h)⟩
  rw [array_ne, bind_tc_ok]
  split
  case isTrue h => rw [if_pos (.inr (hd'.1 h))]; exact Runs.ok rfl
  rw [if_neg (not_or.2 ⟨not_not.2 f, mt hd'.2 ‹_›⟩)]
  refine Runs.step (spec_mono (split_spec s f sh) fun sp hsp => Runs.step (spec_mono (Vl.witness s sp _ b.kappa x r ok f hsp hx) ?_))
  rintro ⟨wt, off⟩ ⟨o1, o2⟩
  simp only [uncurry_apply_pair, core.hint.black_box, ct.open, bind_tc_ok, sd]
  show Runs _ (match witness (input s) (split cshake (input s)) (ints b.kappa.val) (leafOf x) r.val with | none => _ | some (w, v) => _) _
  generalize witness (input s) (split cshake (input s)) (ints b.kappa.val) (leafOf x) r.val = y at o1 o2
  split
  case isFalse h =>
    cases y with
    | none => exact Runs.ok rfl
    | some y => exact absurd (by simpa using UScalar.eq_of_val_eq (o1.2 rfl)) h
  obtain ⟨⟨w, v⟩, rfl⟩ := Option.isSome_iff_exists.1 (o1.1 (by simp_all))
  obtain ⟨⟨w1, w2⟩, lw, lv⟩ := o2 _ rfl
  dsimp only at w1 w2 lw lv
  obtain ⟨cn, -, c1, c2, c3⟩ := spec_imp_exists (Vl.count s.numbers f.2.2.2.1)
  have key := begin_runs w64 s b wt.values.deref seed dest.len hp ho (by rw [dv]; exact w1) (by omega) ls ld
  simp only [List.length_map]
  refine Runs.bind key fun bg V _ ⟨hb, gd⟩ => ?_
  refine Runs.bind (trials_runs w64 hb gd (m := (w.drop 400).take 60) ⟨by
    rw [show 460 = 400 + 60 from rfl, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]; exact w1, by simp; omega, w2⟩ (by omega) lv) ?_
  rintro ⟨res, bg', wt'⟩ y - h
  cases res with
  | Err e => cases y with
    | some _ => exact h.elim
    | none =>
      obtain rfl : e = .Tries := h
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok]
      exact Runs.some (by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Made, failOf])
  | Ok k => cases y with
    | none => exact h.elim
    | some K =>
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have key := list_runs (P := P) s sp p.prover dest.len path k ok f hsp ho lp ld (by rw [hp.1]) ⟨lw, by omega, by omega⟩ h.1
        ⟨(commit_fit ..).1, (commit_fit ..).2, by rw [commit_length]; simp; omega⟩ h.2
      rw [show path.length = (bytes path.val).length by simp [bytes]] at key
      refine Runs.bind key ?_
      rintro ⟨li, af⟩ ⟨pd, ctx, chi⟩ - ⟨l1, l2, l3⟩
      refine Runs.bind (finish_runs s sp li dest towards l3 rfl ok hsp ht oks ld hd) fun pf m _ ⟨q1, q2, q3, q4, q5⟩ => Runs.ok ⟨by rw [q1]; exact l1, q2, q3, l2, q4, q5⟩

end Refine.GlazeSamples.Prover.Own
namespace Refine.GlazeSamples.Prover
open Own

theorem claim : Claim := fun w _ _ _ _ _ _ _ _ _ V _ _ => ⟨⟨V.takes, listed_spec⟩, {
  leaves := leaves_runs w, prove := prove_runs w, read := read_runs, shown := fun h => ⟨h.strings.1, h.strings.2.1⟩
  test := fun h s r hs ho hd hk => test_runs h s r hs ho hd hk (by
    obtain ⟨n, -, e, a, b⟩ := Aeneas.Std.WP.spec_imp_exists (V.count _ (r.input.1 ▸ r.input.2.2.1).2.2.2.1)
    rw [← r.input.1]; exact e ▸ ⟨a, b⟩) }⟩

end Refine.GlazeSamples.Prover
