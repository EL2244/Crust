import Refine.GlazeSamples.Proof.Proved.Trials
import Refine.GlazeSamples.Proof.Proved.Verify
import Refine.GlazeSamples.Proof.Tags
/-! # The listed part and the handed parts -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Runs Words64 cshake sq stream)
open GlazeLasting (DrawsIs)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Wire (Holding)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

/-- What the prover holds between handed parts, for k verifiers. -/
structure ListedIs (a : relation.Listed) (s : Input) (P : Places) (V : ℕ → List ℕ) (os : List ℤ) (key : Bytes) (k : ℕ) (y : Listed) : Prop where
  (prover : a.prover.val = P.prover) (vectors : Inner.IsPublic a.vectors 39 [(0, 557 + 20 * k)] V) (draws : DrawsIs a.of_call key)
  (weights : Weighs a.weights s y.G y.z y.chi) (pd : bytes a.pd.val = y.pd) (context : bytes a.context.val = y.context)
  (count : y.values.length = count s.row.slack ∧ y.values.length ≤ 557 ∧ y.rests.length = y.values.length ∧ ∀ r ∈ y.rests, |r| < 2 ^ 150)
  (values : ∃ t : List F, Holding a.values.val (y.values ++ t) ∧ t.length = 20) (rests : ∃ t, Bigs a.rests.val (y.rests ++ t) ∧ t.length = 20)
  (held : Owns a.held.val V os 557 (20 * k)) (w : AreE a.w.val y.values.length (inK <| y.values[·]!))
  (images : AreE a.images.val 770 (images s (split cshake s) (inK <| y.values[·]!)))

theorem tail_set {α} (x u : List α) (n : ℕ) (h : x.length = n + u.length) : x.setSlice! n u = x.take n ++ u := by
  simp only [List.setSlice!, show min u.length (x.length - n) = u.length by omega, List.take_length]
  rw [List.drop_of_length_le (by omega), List.append_nil]
variable [Ext] [W : Wide.Laws]
theorem opened_spec (a : relation.Listed) (ls : Slice (alloc.vec.Vec U64)) (u : Std.Array field.K 4#usize) {m L w} {U : List Kq} (hL : LanesAre ls.val m L) (hw : Holding a.values.val w)
    (lw : w.length = m) (hm : m ≤ 2 ^ 20) (hU : AreE u.val 4 (U[·]!)) (lU : U.length = 4) :
    a.opened ls u ⦃ r => Holding r.val (L.map (fun l => ∑ v ∈ range m, l[v]! * w[v]!) ++ U.tail.flatMap (List.ofFn ·.coords)) ∧ r.val.length = 20 ⦄ := by
  have five := hashed_val; have ll : ls.val.length = 5 := hL.1.length_eq.trans hL.2.1
  unfold relation.Listed.opened relation.Listed.opened_loop0 relation.Listed.opened_loop1
  simp only [sn, bind_tc_ok]
  set f := fun l : List F => ∑ v ∈ range m, l[v]! * w[v]!
  refine spec_bind (range_loop _ 5 (fun k (o : alloc.vec.Vec U64) => Holding o.val ((L.take k).map f)) (fun o => Holding o.val (L.map f)) _ _ five (by simp) (by simp [Holding, nats]) ?_ ?_) fun o ho => ?_
  · rintro l it it' o hl e I
    unfold relation.Listed.opened_loop0.body
    simp only [e, bind_tc_ok, sd]
    step as ⟨v, ev⟩
    have a1 := List.Forall₂.get hL.1 (i := l.val) (by omega) (by rw [hL.2.1]; omega)
    have b1 := hL.2.2 _ (List.getElem_mem (show l.val < L.length by rw [hL.2.1]; omega))
    simp only [List.get_eq_getElem, ← ev] at a1
    refine spec_bind (W.onP.dot v.deref a.values.deref (by rw [dv]; exact holding_iff.1 a1) (by rw [dv]; exact holding_iff.1 hw)
      (by simp [Holding.length a1, Holding.length hw, b1, lw]) (by simp [Holding.length a1, b1]; omega)) fun d hd => ?_
    refine spec_bind (push_spec _ o d (by rw [Holding.length I]; simp; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo, List.take_add_one, List.getElem?_eq_getElem (by rw [hL.2.1]; omega), List.map_append]
    rw [show v.deref.length = m by simp [Holding.length a1, b1]] at hd
    simp only [List.getD_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD, show (0 : ZMod onP.p) = default from rfl] at hd
    exact Holding.append I (congrArg (· :: []) hd)
  · rintro it o e I
    unfold relation.Listed.opened_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le hL.2.1.le] at I⟩
  refine range_loop _ 4 (fun k (o : alloc.vec.Vec U64) => 1 ≤ k ∧ Holding o.val (L.map f ++ (U.take k).tail.flatMap (List.ofFn ·.coords)) ∧ o.val.length = 5 * k) _ _ _ rfl (by simp)
    ⟨le_rfl, by obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (show 0 < U.length by omega); simpa using ho, by rw [Holding.length ho]; simp [hL.2.1]⟩ ?_ ?_
  · rintro k it it' o hk e ⟨I0, I1, I2⟩
    have lu : u.val.length = 4 := u.property
    unfold relation.Listed.opened_loop1.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨x, ex⟩
    have lx : x.val.length = 5 := x.property
    refine spec_bind (grow_spec _ (fun _ => rfl) o _ (by simp; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, by omega, ?_, by simp [eo]; omega⟩
    have hx := hU.2 k.val (by omega); rw [← ex] at hx; dsimp only at hx; rw [getElem!_pos U _ (by omega)] at hx
    rw [eo, List.take_add_one, List.getElem?_eq_getElem (by omega), List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)), List.flatMap_append, ← List.append_assoc]
    refine Holding.append I1 (holding_iff.2 (List.forall₂_of_length_eq_of_get (by simp) fun i h1 h2 => ?_))
    have := hx ⟨i, by simpa using h1⟩
    rw [getElem!_pos _ _ (by simpa using h1)] at this
    simp only [List.get_eq_getElem, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_ofFn, Array.val_to_slice]; exact this
  · rintro it o e ⟨_, I1, I2⟩
    unfold relation.Listed.opened_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le lU.le] at I1, I2⟩
omit W in
theorem counters_short (t : List ℕ) (h : ∀ c ∈ t, c < 256) : (Packed.counters t).length ≤ 32 * t.length := by
  have : Packed.span t ≤ 256 * t.length := by
    induction t with
    | nil => simp [Packed.span]
    | cons a t ih =>
      have := ih fun c hc => h c (List.mem_cons_of_mem _ hc); have := h a List.mem_cons_self
      simp only [Packed.span, List.map_cons, List.sum_cons, List.length_cons] at *; omega
  simp only [Packed.counters, le, List.length_map, List.length_range]; omega
omit W in
theorem counters_length (k n x rs) : (Tags.counters k n x rs).length = 20 * ((n + 27) / 28) := by
  rw [Tags.counters, flat_length _ ((n + 27) / 28) fun _ => by simp, mul_comm]

variable [B : Packed.Laws] [L : GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide] [T : Tags.Laws modP onP IsP] [J : Tags.Joins] [C : Inner.Columns] [Q : Weigh]
attribute [local irreducible] Packed.sums sums proven lanes joined Inner.dithered Tags.tag Tags.counter maskKey Kq.group split commit in
theorem hand_runs {a s P V os key k y} (ha : ListedIs a s P V os key k y) (st : relation.Statement) (p) (e : input st = s) (ok : InputOk st) (hp : PartsAre p (split cshake s))
    (i h : Usize) (long : Slice I32) {x : Side} (hi : i.val < k) (hk : k < 32) (hh : h.val < 2 ^ 20) (hl : long.val.map (·.val) = x.long) (xo : x.Ok) :
    Runs (a.hand st p i h long) (hand s P V os key y i.val h.val x.long) fun r m => bytes r.1.val = m ∧ m.length < 2 ^ 15 ∧ ListedIs r.2 s P V os key k y := by
  have mv := masks_val; have big := usize_big
  obtain ⟨n1, n2, n3, n4⟩ := ha.count; obtain ⟨t1, v1, v2⟩ := ha.values; obtain ⟨t2, r1, r2⟩ := ha.rests
  have ln : (alloc.vec.Vec.len a.w).val = y.values.length := by simpa using ha.w.1
  have lv := Holding.length v1; have lr : a.rests.val.length = y.values.length + 20 := by simpa [n3, r2] using congrArg List.length r1
  rw [List.length_append, v2] at lv
  unfold relation.Listed.hand hand tagAt
  simp only [sd, sm, zd, zn, Std.lift, bind_tc_ok, alloc.vec.Vec.index, alloc.vec.Vec.deref_mut, uncurry_apply_pair, ct.open_slice]
  generalize alloc.vec.Vec.len a.w = n at ln
  have key1 := L.uniform_p i relation.MASKS ha.draws (named "mask" (by simp))
  rw [mv] at key1
  refine Runs.bind key1 fun ms M _ ⟨m1, m2⟩ => ?_
  refine Runs.step (spec_mono error_spec fun c hc => Runs.step (spec_mono (chain_spec i _ ha.draws (named "masks" (by simp)) hc (by omega)) fun er he => Runs.step ?_))
  rw [mv, ← m2] at he
  step as ⟨i1, e1⟩; refine Runs.step ?_; step as ⟨i2, e2⟩; refine Runs.step ?_; step as ⟨i3, e3⟩
  rw [mv] at e1 e3
  refine Runs.step (spec_mono (slice_range a.held.slice i1 i3 (by show _ ∧ _ ≤ a.held.val.length; rw [ha.held.length]; omega)) fun s0 e0 => ?_)
  refine Runs.step (spec_mono (commit_spec (V := V) (os := os) (first := 557 + 20 * i.val) s0 _ _ (by
    rw [m2, e0, show i3.val - i1.val = 20 by omega, e1]; exact ha.held.part _ 20 (by omega)) (by rw [dv]; exact m1) (by rw [dv]; exact he)) fun sent hs => ?_)
  obtain ⟨f1, f2⟩ := commit_fit V os key "masks" i.val (557 + 20 * i.val) M
  obtain ⟨l1, l2⟩ := hs.lengths; rw [commit_length, m2] at l1 l2
  have lc := commit_length V os key "masks" i.val (557 + 20 * i.val) M
  generalize commit V os key "masks" i.val (557 + 20 * i.val) M = cm at *
  refine Runs.step (spec_mono (vec_from_mut a.values n (by omega)) ?_)
  rintro ⟨s3, back⟩ ⟨c1, c2⟩
  refine Runs.step (spec_mono (copied _ (fun _ => rfl) s3 _ (by simp [c1, Holding.length m1]; omega)) fun s5 e5 => ?_)
  refine Runs.step (spec_mono (vec_from_mut a.rests n (by omega)) ?_)
  rintro ⟨s6, back'⟩ ⟨c3, c4⟩
  refine Runs.step (spec_mono (copied _ (fun _ => rfl) s6 _ (by simp [c3, l2]; omega)) fun s8 e8 => ?_)
  have nv : Holding (back s5).val (y.values ++ M) := by
    rw [c2, e5, dv, tail_set _ _ _ (by rw [Holding.length m1]; omega)]
    have := Holding.take v1 n.val; rw [ln, List.take_left] at this; rw [ln]; exact Holding.append this m1
  have nr : Bigs (back' s8).val (y.rests ++ cm.map (·.2)) := by
    rw [c4, e8, dv, tail_set _ _ _ (by omega)]
    rw [Bigs, List.map_append, List.map_take, show a.rests.val.map _ = _ from r1, ln, ← n3, List.take_left]; exact congrArg _ hs.2
  obtain ⟨pw, pl⟩ := parts_within (n := y.values.length) (i := i.val) (stop := 557 + 20 * k) n2 (by omega) (by omega)
  refine Runs.step (spec_mono (P₀ := fun r => Tags.Bigs r.val (20 * (y.values.length + 20)) (Inner.dithered V 39 (parts y.values.length i.val) (x.long[·]!) key "dither" h.val) ∧
    ∀ j < 20 * (y.values.length + 20), |Inner.dithered V 39 (parts y.values.length i.val) (x.long[·]!) key "dither" h.val j| < 2 ^ 177) ?_ fun nb ⟨b1, b2⟩ => ?_)
  · unfold relation.Listed.numbers
    simp only [sd, slices_eq, Std.lift, bind_tc_ok]
    step as ⟨j1, g1⟩; step as ⟨j2, g2⟩
    have sp : Inner.spans (Array.make 2#usize [(⟨0#usize, alloc.vec.Vec.len a.w⟩ : inner.Part), ⟨j2, relation.MASKS⟩]).to_slice.val = parts y.values.length i.val := by
      simp [Inner.spans, parts, Array.make, g1, g2, mv, ha.w.1]
    have := C.dithered long _ h ha.vectors (sp ▸ pw) (long_short hl xo) ha.draws (named "dither" (by simp)) hh.le
    simp only [sp, pl] at this; exact this
  generalize Inner.dithered V 39 (parts y.values.length i.val) (x.long[·]!) key "dither" h.val = D at *
  set m := y.values.length + 20
  refine Runs.step (spec_mono (T.rounded nb.slice (back' s8).deref (rs := ((y.rests ++ cm.map (·.2))[·]!)) (by omega) b1 (by rw [dv]; exact bigs_of nr (by simp [n3, lc, m2, m]))
    (fun j hj => (b2 j hj).trans (by decide)) fun j hj => ?_) ?_)
  · have : (y.rests ++ cm.map (·.2))[j]! ∈ y.rests ++ cm.map (·.2) := by rw [getElem!_pos _ j (by simp [n3, lc, m2]; omega)]; exact List.getElem_mem _
    exact (List.mem_append.1 this).elim (n4 _) (f2 _)
  rintro ⟨⟨ct, tags⟩, _⟩ ⟨k1, k2, -⟩
  dsimp only at k1 k2
  obtain ⟨K, eK, k2⟩ : ∃ K : ℕ → F, _ = K ∧ Tags.IsTable IsP tags m K := ⟨_, rfl, k2⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (packed_spec _ (by rw [dv]; exact hs.1) f1 (by simp; omega)) fun z hz => Runs.step (spec_mono (to_vec_spec _ (fun _ => rfl) _) fun msg em => ?_))
  have lct : ct.val.length ≤ 440 := by have := congrArg List.length k1; rw [nats, List.length_map, counters_length] at this; omega
  refine Runs.step (spec_mono (B.write ct _ (by simp; omega) (by simp)) fun cnt ec => Runs.step ?_)
  replace ec : bytes cnt.val = Packed.counters (nats ct.val) := by simpa using ec
  have lcn : cnt.val.length ≤ 32 * 440 := by
    have := counters_short (nats ct.val) fun c hc => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc; scalar_tac
    rw [← ec, bytes, nats, List.length_map, List.length_map] at this; omega
  rw [dv] at em
  have bm : bytes msg.val = packed (cm.map (·.1)) := em ▸ hz.1
  have lmsg : msg.val.length = 148 := by rw [← List.length_map byte, show msg.val.map byte = _ from bm, packed_length]; simp [lc, m2]
  step as ⟨mm, emm⟩
  have key2 := lanes_runs a.pd a.prover h msg.deref cnt.deref mm (by simp; omega) (by simp; omega) (by omega)
  rw [dv, dv, bm, ec, k1, ha.pd, ha.prover, show mm.val = m by omega] at key2
  refine Runs.bind key2 fun ls Ls _ hL => Runs.some ?_
  refine spec_bind (J.join_k (by omega) k2) fun jn hj => spec_bind (slice_from jn.slice n (by show _ ≤ jn.val.length; rw [hj.1]; omega)) fun s18 e18 => ?_
  obtain ⟨j1, j2⟩ := joined_parts hj
  refine spec_bind (Q.keys s18 20 _ (by rw [e18, ln]; exact j2) (by decide)) fun mk hmk => spec_bind (Q.values _ M (by rw [dv]; exact m1) (by omega)) fun mv' hmv => ?_
  refine spec_bind (slice_to jn.slice n (by show _ ≤ jn.val.length; rw [hj.1]; omega)) fun s21 e21 => ?_
  refine spec_bind ((ha.weights st p _ e ok hp).1 a.w.deref s21 a.images _ (y.values[·]!) (joined m K) _ _ (by rw [dv, ← n1]; exact ha.w) ha.images
    (by rw [← n1, e21, ln]; exact j1) hmk hmv) fun u hu => ?_
  generalize eU : proven s (split cshake s) y.G y.z y.chi (joined m K) (y.values[·]!) (maskKey fun c => joined m K (y.values.length + c)) ((Kq.group M 3)[·]!) = U at hu
  have lU : U.length = 4 := by rw [← eU]; unfold proven; rfl
  refine spec_bind (opened_spec _ ls.deref u.val (m := m) (L := Ls) (by rw [dv]; exact hL) nv (by simp [m, m2]) (by omega) hu lU) fun op ⟨o1, o2⟩ => ?_
  refine spec_bind (W.onP.pack op.deref msg (by rw [dv]; exact holding_iff.1 o1) (by simp; omega)) fun g1 eg1 => ?_
  have lg1 : g1.val.length = 258 := by
    rw [← List.length_map byte, show g1.val.map byte = _ from eg1, List.length_append, Kind.packed, ← Holding.length o1, o2]; simp [bytes, lmsg]
  refine spec_bind (append_spec _ (fun _ => rfl) g1 _ (by simp; omega)) fun g2 eg2 => ?_
  refine spec_bind (T.sums ls.deref (m := 5) (w := fun l v => (Ls[l]!)[v]!) (by omega) (by decide) k2 (by rw [dv]; exact hL.lanes)) fun sm hsm => ?_
  step with at_bang as ⟨u0, eu0⟩
  have lu : u.val.val.length = 4 := u.val.property
  refine spec_bind (sums_spec sm.deref u0 (f := column Ls m K) (U := U[0]!) (by rw [dv]; exact hsm) (by rw [eu0, getElem!_pos _ _ (by simp)]; exact hu.2 0 (by omega))) fun due hd => ?_
  refine spec_bind (B.hash _ _ _ _ _ (by simp) (by simp [eg2]; omega) (by simpa using hd.2)) fun hh eh => ?_
  refine spec_bind (append_spec _ (fun _ => rfl) g2 _ (by simp [eg2]; omega)) fun g3 eg3 => (spec_ok _).2 ?_
  have b2 : bytes g2.val = packed (cm.map (·.1)) ++ onP.packed (Ls.map (fun l => ∑ v ∈ range m, l[v]! * (y.values ++ M)[v]!) ++ U.tail.flatMap (List.ofFn ·.coords)) ++
      Packed.counters (Tags.counters onP m D ((y.rests ++ cm.map (·.2))[·]!)) := by rw [eg2, bytes_append, dv, eg1, bm, ec, k1]
  have fin : bytes g3.val = bytes g2.val ++ Packed.sums y.context P.prover h.val (bytes g2.val) (sums (column Ls m K) U[0]!) := by
    rw [eg3, bytes_append, Array.val_to_slice, eh, dv, dv, hd.1, Array.val_to_slice, ha.context, ha.prover]
  rw [b2, ← eU, ← eK] at fin
  refine ⟨fin, ?_, ha.1, ha.2, ha.3, ha.4, ha.5, ha.6, ha.7, ⟨M, nv, m2⟩, ⟨_, nr, by simp [lc, m2]⟩, ha.10, ha.11, ha.12⟩
  rw [← fin, bytes, List.length_map, eg3]; simp [eg2]; omega

end Refine.GlazeSamples.Prover.Own
