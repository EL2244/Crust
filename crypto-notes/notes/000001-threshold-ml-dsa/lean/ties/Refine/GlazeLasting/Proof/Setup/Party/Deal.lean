import Refine.GlazeLasting.Proof.Setup.Party.Toward
import Refine.GlazeLasting.Proof.Setup.Party.Lengths
import Refine.MoulinUnaided.Proof.StoredCode
/-! # Steps 1 to 4 of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)

theorem message_two (O : Calls) (ch : Chan) (n k) (x y : Bytes) :
    (ch.message O ⟨[.values n, commitments k .signers .signers], [x, y]⟩).length ≤ x.length + y.length := by
  simp only [Chan.message, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, Field.values, commitments, plain]
  split <;> simp
theorem sized_values {ch : Chan} {n} {x : Bytes} (h : x.length = (n * 44 + 7) / 8) : Sized ch (.values n) x := fun _ m => by
  show _ = len (Field.sent ..)
  rw [Field.sent, if_pos m, h]; simp [Field.values, len, Form.len, Form.mod, bitsOf_P, Field.entryOf]
theorem sized_two {ch : Chan} {x : Bytes} (h : x.length = 256) : Sized ch (commitments 2 .signers .signers) x := fun _ m => by
  show _ = len (Field.sent ..)
  rw [Field.sent, if_pos m, h]; simp [commitments, plain, len, Form.len, Form.bytes, Field.entryOf]
theorem range_mapM {α : Type} (g : ℕ → Option α) (n : ℕ) : (List.range n).mapM g = (List.range' 0 n).foldlM (fun acc l => (g l).map fun x => acc ++ [x]) [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih, List.range'_concat, List.foldlM_append]
    cases (List.range' 0 n).foldlM (fun acc l => (g l).map fun x => acc ++ [x]) [] with
    | none => rfl
    | some x => cases e : g n <;> simp [e]
theorem add_rest {v s : alloc.vec.Vec U64} {x y : List Fp} (hv : Holding v.val x) (hs : Holding s.val y) (e : x.length = y.length) :
    setup.Run.deal_loop0 ⟨0#usize, v.len⟩ s v ⦃ r => Holding r.val (List.zipWith (· + ·) x y) ⦄ := by
  unfold setup.Run.deal_loop0
  have l1 := hv.size_eq; have l2 := hs.size_eq
  refine index_loop _ (fun k (z : alloc.vec.Vec U64) => z.val.length = x.length ∧ ∀ i (hi : i < z.val.length), Word z.val[i] (if i < k then x[i]! + y[i]! else x[i]!))
    _ _ _ _ (by simp) ⟨l1, fun i hi => by simpa using word_at hv hi⟩ ?_ ?_
  · intro i it it' z hi e' ⟨h1, h2⟩
    have hi : i.val < x.length := by simpa [l1] using hi
    simp only [setup.Run.deal_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨f, hf⟩; step as ⟨g, hg⟩
    have wf : Word f x[i.val]! := by have := h2 i.val (by omega); rwa [if_neg (lt_irrefl _), ← hf] at this
    step with fp_add wf (hg ▸ word_at hs (by omega)) as ⟨u, hu⟩; step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun j hj => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · rename_i q; subst q; rwa [if_pos (by omega)]
    · have := h2 j (by simpa [hb] using hj); split at this <;> [rwa [if_pos (by omega)]; rwa [if_neg (by omega)]]
  · intro it it' z e' ⟨h1, h2⟩
    simp only [setup.Run.deal_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, holding_of_get (by simp [h1, e]) fun i hi => ?_⟩
    have := h2 i hi
    rw [if_pos (by simp; omega)] at this
    rwa [getElem!_pos _ i (by simp; omega), List.getElem_zipWith, ← getElem!_pos x i (by omega), ← getElem!_pos y i (by omega)]

variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {F : Trees.Fns} [T : Transfers.Laws G] [Tests G F] [Rows G F] [S : Shares]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run' ε ω}
theorem ends_runs (G : Trees.Grown) [T : Transfers.Laws G] {f t p a d key x} (hs : ShapeIs ⟨f, t, p⟩ a) (hd : DrawsIs d key) (sid) {own n : Usize} (ho : own.val < a.N) (hn : n.val = a.N - 1)
    {v : alloc.vec.Vec U64} (hv : Holding v.val x) (hx : x.length = a.handed own.val) {v0 v1 v2} (e0 : v0.val = []) (e1 : v1.val = []) (e2 : v2.val = []) :
    Runs (setup.Run.deal_loop1 ⟨0#usize, n⟩ sid own v0 v1 v2 f t p v d)
      ((a.others own.val).mapM fun j => (ofPair key own.val j x).map fun y => End.start (bytes sid.val) own.val j y.1 y.2) fun y z =>
      List.Forall₂ EndIs y.1.val z ∧ z.map (fun e => (e.own, e.partner)) = (a.others own.val).map (own.val, ·) ∧
        y.2.1.val = z.map (fun _ => none) ∧ y.2.2.val = z.map fun _ => none := by
  unfold setup.Run.deal_loop1
  have h32 : a.N ≤ 32 := hs.2.2.2.2.2.2
  have big := big32
  rw [others_eq ho, List.mapM_map, range_mapM, show a.N - 1 = n.val - (0#usize).val by simp [hn]]
  refine Glaze.Runs.index_loop _ _ (fun k (y : alloc.vec.Vec setup.transfers.Pair × alloc.vec.Vec (Option columns.Prover) × alloc.vec.Vec (Option columns.Verifier)) (z : List End) =>
    List.Forall₂ EndIs y.1.val z ∧ z.map (fun e => (e.own, e.partner)) = ((List.range k).map (partner own.val)).map (own.val, ·) ∧
      y.2.1.val = z.map (fun _ => none) ∧ y.2.2.val = z.map fun _ => none) _ 0#usize n _ [] (by simp) ⟨e0 ▸ .nil, rfl, e1, e2⟩ ?_ ?_
  · rintro k it it' ⟨y0, y1, y2⟩ z - hk e ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h2 h3
    have lz : z.length = k.val := by simpa using congrArg List.length h1
    have l0 := h0.length_eq
    have l1 : y1.val.length = k.val := by rw [h2, List.length_map, lz]
    have l2 : y2.val.length = k.val := by rw [h3, List.length_map, lz]
    simp only [setup.Run.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, Function.comp, Option.map_map]
    refine Glaze.Runs.step (spec_mono (partner_spec own k (by omega)) fun j hj => ?_)
    rw [← hj]
    refine Glaze.Runs.map (S.ofPair own j v.deref hs hd ho (by rw [others_eq ho, hj]; exact List.mem_map_of_mem (List.mem_range.2 (by omega))) (by rwa [deref_val]) hx) ?_
    rintro hd y - ⟨a1, a2⟩
    step with transfers_spec hs as ⟨i, hi⟩; step with T.new sid own j hd i a1 a2 hi as ⟨q, hq⟩
    step as ⟨w0, k0⟩; step as ⟨w1, k1⟩; step as ⟨w2, k2⟩
    exact ⟨_, rfl, k0 ▸ List.rel_append h0 (.cons hq .nil), by simp [List.range_succ, h1, End.start, hj], by simp [k1, h2], by simp [k2, h3]⟩
  · rintro it it' ⟨y0, y1, y2⟩ z e h
    simp only [setup.Run.deal_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩

variable (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs' B c r) {n : moulin_mpc.channel.Channel} {M : moulin_mpc.channel.Landed} {l : Landed}
  (hn : ChannelIs n (r.ch.absorb calls l)) (hl : Heard r.ch (r.ask.fields En r.round) M l)
include w sg h hn hl
theorem hand_runs (hr : r.round = 9) : Runs (setup.Run.hand_over I { c with channel := n } c.request.shape)
    ({ r with ch := r.ch.absorb calls l }.handOver calls En).run (Went B c.request r.round) := by
  obtain ⟨sid, dg, e, -⟩ := absorb_eq calls r.ch l
  rw [e] at hn ⊢
  have hs := h.request.1
  have big := big32
  unfold setup.Run.hand_over Run'.handOver
  obtain ⟨a, b⟩ | ⟨k, K, a, b, hk⟩ := rel_cases h.kept.1
  · simp only [a, b, core.option.Option.take, due_none, bind_tc_ok, branch_err, from_engine, owed_none, Std.uncurry_apply_pair]
    exact Glaze.Runs.ok rfl
  obtain ⟨a', b'⟩ | ⟨d, key, a', b', hd⟩ := rel_cases h.coins.2.2.2
  · simp only [a, b, a', b', core.option.Option.take, core.option.Option.as_ref, due_none, due_some, bind_tc_ok, branch_err, branch_ok, from_engine, owed_none,
      owed_some, Std.uncurry_apply_pair]
    exact Glaze.Runs.ok rfl
  simp only [a, b, a', b', core.option.Option.take, core.option.Option.as_ref, due_some, bind_tc_ok, branch_ok, owed_some, Std.uncurry_apply_pair,
    core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, Std.lift]
  rw [← show bytes n.digest.val = dg from hn.dg]
  refine Runs.drawn (S.handOver n.digest k.handed hs h.pairs.1 hd hk.2.2.2.1 hk.2.2.2.2) ?_
  rintro ⟨beside, rest⟩ ⟨y1, y2⟩ hy ⟨p1, p2, p3⟩
  refine Runs.drawn (S.lift n.digest k.v hs h.pairs.1 hd hk.1 hk.2.1) ?_
  rintro ⟨lifted, ws⟩ ⟨z1, z2⟩ hz ⟨q1, q2⟩
  dsimp only at p1 p2 p3 q1 q2
  have l1 := handOver_length hs.2.2.2.2.2.2 (fun x hx => by
    have : x.length ∈ (List.range r.ask.N).map r.ask.handed := hk.2.2.2.2 ▸ List.mem_map_of_mem hx
    obtain ⟨j, -, q⟩ := List.mem_map.1 this
    have := handed_le hs j; omega) hy
  have l2 := lift_length hz
  have l3 := h.tosses.2.2.2.2 (by omega)
  rw [hk.2.1] at l2
  dsimp only at l1 l2
  have f10 : r.ask.fields En setup.shape.LIFT.val = [.values 143360, commitments 2 .signers .signers] := by rw [lift_val]; rfl
  simp only [Std.uncurry_apply_pair]
  refine Glaze.Runs.some (spec_bind (send_spec' w B sg (c := { c with channel := n, draws := some d, commitments := alloc.vec.Vec.new U8, kept := none, row := some k.row, rest, w := ws })
    hs h.prep.1 hn h.channel.2.1 h.channel.2.2.2.1 setup.shape.LIFT _ (data := [z1, r.commitments]) (by rw [listed_val, ← q1, ← h.tosses.2.2.2.1]; rfl) ?_) ?_)
  · rw [f10]
    exact .cons (sized_values l2.1) (.cons (sized_two l3) .nil)
  rintro _ ⟨y, n', rfl, m1, m2, m3⟩
  have l4 : y.val.length ≤ 2 ^ 20 := by
    have := message_two calls { r.ch with sid := sid, dg := bytes n.digest.val, task := none } 143360 2 z1 r.commitments
    rw [← f10, show bytes n.digest.val = dg from hn.dg, ← m1, Glaze.text, bytes_length] at this; omega
  have l5 : beside.val.length = y1.length := by rw [← p1, Glaze.text, bytes_length]
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, ct.open_slice]
  step with extend_spec y beside.deref (by rw [deref_val]; omega) as ⟨o, ho⟩
  rw [lift_val] at m1 m3
  rw [show bytes n.digest.val = dg from hn.dg]
  refine ⟨⟨o, rfl, by rw [Glaze.text, ho, deref_val, bytes_append]; exact congrArg₂ _ m1 p1⟩, fun x => by omega, rfl, h.round.1, fun i hi => ?_⟩
  have t := h.tosses
  rw [hr] at hi t ⊢
  constructor <;> dsimp only [Run'.send]
  exacts [h.request, ⟨hi, by omega⟩, ⟨m2, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun z => absurd rfl z⟩, fun _ => ⟨m3, rfl⟩, h.pairs,
    ⟨h.coins.1, nofun, h.coins.2.2.1, .some hd⟩, ⟨t.1, t.2.1, t.2.2.1, rfl, by omega⟩, ⟨h.prep.1, by omega, nofun, by omega, nofun, by omega⟩, ⟨.none, .some hk.2.2.1⟩,
    ⟨p2, q2, fun _ => ⟨p3, l2.2⟩⟩, ⟨h.share.1, by omega, by omega, h.share.2.2.2⟩, ⟨h.ends.1, h.ends.2.1, h.ends.2.2.1, fun _ => h.ends.2.2.2.1 (by omega), by omega⟩,
    ⟨h.columns.1, h.columns.2.1, h.columns.2.2.1, by have := h.columns.2.2.2; rwa [hr] at this⟩, ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, by omega⟩, by omega]

theorem deal_runs (hr : r.round = 10) (y : Slice U8) : Runs (setup.Run.deal I { c with channel := n } c.request.shape M y)
    ({ r with ch := r.ch.absorb calls l }.deal G F l (bytes y.val)).run (Went B c.request r.round) := by
  obtain ⟨sid, dg, e, -⟩ := absorb_eq calls r.ch l
  rw [e] at hn ⊢
  have hs := h.request.1
  have big := big32
  have h4 : 4 ≤ r.ask.N := hs.2.2.2.2.2.1
  obtain ⟨r1, r2, r3⟩ := h.lifted
  obtain ⟨r3, r4⟩ := r3 hr
  have lr := r1.size_eq; have := handed_le hs r.π.place; have := dealtBy_length (a := r.ask) r.π.place
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  have lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
  rw [hr, show r.ask.fields En 10 = [.values 143360, commitments 2 .signers .signers] from rfl] at hl
  have old : ¬ r.ch.parties.IsNew r.ch.place := by rw [h.channel.2.2.2.1, ← h.pairs.2.1]; simp [Parties.IsNew, Ask.indices, lt]
  unfold setup.Run.deal Run'.deal
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (vector_values _) fun v hv => ?_)
  rw [show c.rest.len.val = r.rest.length by simpa using lr] at hv
  refine Glaze.Runs.step (spec_mono (fits_mod (f := .mod P r.rest.length) (by simp [formsOf, hv])
    (by simp only [Form.Fine, Form.mod, bitsOf_P]; exact ⟨by omega, by omega, by norm_num⟩) y) fun b hb => ?_)
  rw [check_eq]
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, branch_err, from_same]
    rw [need_no fun q => by simpa using hb.2 q]
    exact Glaze.Runs.ok rfl
  have fit := hb.1 rfl
  have ly : y.val.length = (r.rest.length * 44 + 7) / 8 := by have := fit.1; simpa [len, Form.len, Form.mod, bitsOf_P] using this
  simp only [if_true, bind_tc_ok, branch_ok]
  rw [need_ok fit]
  refine Glaze.Runs.step (spec_mono (tosses_keep w (i := 1#usize) h.tosses.1 hl rfl fun _ => .inl old) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (read_into_p y (v := []) rfl (by omega) (by simp)) fun v3 h3 => ?_)
  rw [List.nil_append] at h3
  have lv := (pack_read count_P fit).1
  refine Glaze.Runs.step (spec_mono (add_rest h3 r1 lv) fun v4 h4' => ?_)
  refine Glaze.Runs.step (spec_mono (values_of w hl (i := 0#usize) (n := 143360) (dst := .signers) rfl (fun _ => .inl old) (by omega)) fun v5 h5 => ?_)
  have lw : c.w.val.length = r.w.length := by rw [← r2, List.length_map]
  have D := S.deal n.digest v5.deref c.w.deref hs h.pairs.1 (by rw [deref_val]; exact h5.1) h5.2 (by simp [lw, r4])
  rw [deref_val, r2, show bytes n.digest.val = dg from hn.dg] at D
  refine Runs.drawn D ?_
  rintro ⟨out, share⟩ ⟨y1, y2⟩ hy ⟨p1, p2, p3⟩
  have lo := deal_length hs.2.2.2.2.2.2 (by omega) hy
  dsimp only at p1 p2 p3 lo
  obtain ⟨a', b'⟩ | ⟨d, key, a', b', hd⟩ := rel_cases h.coins.2.2.2
  · simp only [a', b', core.option.Option.as_ref, due_none, bind_tc_ok, branch_err, from_engine, owed_none, Std.uncurry_apply_pair]
    exact Glaze.Runs.ok rfl
  simp only [a', b', core.option.Option.as_ref, due_some, bind_tc_ok, branch_ok, owed_some, Std.uncurry_apply_pair]
  have hN := hs.2.2.1
  have sub : c.request.shape.parties - 1#usize ⦃ i => i.val = r.ask.N - 1 ⦄ := by step*
  refine Glaze.Runs.step (spec_mono sub fun i2 _ => Glaze.Runs.step (spec_mono sub fun i3 h3' => ?_))
  have Z := ends_runs G (f := c.request.shape.form) (t := c.request.shape.threshold) (p := c.request.shape.parties) hs hd n.sid (own := c.pairs.place) (pl ▸ lt) h3' h4'
    (by rw [List.length_zipWith, lv, min_self, r3, pl]) (v0 := alloc.vec.Vec.with_capacity _ i2) rfl (h.ends.2.2.2.1 (by omega)).1 (h.ends.2.2.2.1 (by omega)).2
  rw [pl, show bytes n.sid.val = sid from hn.sid] at Z
  refine Runs.drawn Z ?_
  rintro ⟨v8, v9, v10⟩ ends - ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k3 k4
  have le : ends.length = r.ask.N - 1 := by rw [← others_length lt]; simpa using congrArg List.length k2
  have none' {α β : Type} {R : α → β → Prop} : List.Forall₂ (Option.Rel R) ((ends.map fun _ => none).take (ends.map fun _ => (none : Option β)).length) (ends.map fun _ => none) := by
    rw [List.take_of_length_le (by simp), List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ => .none
  simp only [Std.uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono sub fun i4 h4'' => ?_)
  rw [← p1]
  refine Glaze.Runs.mono (each_toward (c := { c with channel := n, draws := some d, tosses := t, rest := alloc.vec.Vec.new _, w := alloc.vec.Vec.new _, share, ends := v8, proving := v9, holding := v10 })
    ?_ w ?_ ?_ out ?_) ?_
  · exact ⟨h.pairs.1, ⟨hn.sid, hn.dg⟩, .some hd, h.share.2.2.2, k1, k3 ▸ none', k4 ▸ none', k2, (List.length_map _).trans le, (List.length_map _).trans le⟩
  · exact hs
  · exact h4''
  · have : out.val.length = y1.length := by rw [← p1, Glaze.text, bytes_length]
    simp only [alloc.vec.Vec.length]; omega
  rintro ⟨x, c'⟩ (_ | ⟨z, r'⟩) - q
  · exact q
  obtain ⟨q1, ⟨s1, s2⟩, m⟩ := q
  dsimp only at q1 s1 s2 m
  refine ⟨q1, fun x => by omega, by rw [s1], by rw [s1]; exact h.round.1, fun i hi => ?_⟩
  have t' := h.tosses
  rw [hr] at hi t' ⊢
  have m1 := m.ends; have m2 := m.proving; have m3 := m.holding; have m4 := m.who; have m5 := m.counts
  rw [s1, s2]
  rw [s2] at m4 m5
  constructor <;> dsimp only [Run'.send]
  exacts [h.request, ⟨hi, by omega⟩, ⟨hn, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun z => absurd rfl z⟩, by omega, h.pairs,
    ⟨h.coins.1, nofun, h.coins.2.2.1, .some hd⟩, ⟨ht, t'.2.1, ⟨_, rfl, fun f hf => by rw [hl.2.2] at hf; cases hf; rfl⟩, t'.2.2.2.1, by omega⟩,
    ⟨h.prep.1, by omega, nofun, by omega, nofun, by omega⟩, h.kept, ⟨rfl, rfl, nofun⟩, ⟨p2, fun _ => p3, by omega, h.share.2.2.2⟩,
    ⟨m1, m2, m3, by omega, fun _ => ⟨m4, m5⟩⟩,
    ⟨h.columns.1, h.columns.2.1, h.columns.2.2.1, by have := h.columns.2.2.2; rwa [hr] at this⟩, ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, by omega⟩, by omega]

end Refine.GlazeLasting.Setup
