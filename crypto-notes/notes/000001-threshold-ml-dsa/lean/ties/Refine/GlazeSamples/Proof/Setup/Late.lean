import Refine.GlazeSamples.Proof.Setup.Calls
/-! # Steps 8 to 11 of a party -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeSamples.Setup
open GlazeLasting hiding check_eq Store Loaded IsStore IsLoaded keyed_spec dealt_spec digit_spec
open GlazeLasting.Setup hiding RequestIs ShapeIs End EndIs RunIs turnBytes linked Own OwnIs First Second FirstIs SecondIs KeptIs Awaited Stages fields_spec handed_spec near_spec sums_spec dealt_by_spec transfers_spec places_spec trees_spec turn_spec linked_spec linked_le shape_grows partner_spec per_pair_spec handed_for_spec base_val wide_val deal_val tie_lanes_val squared_val layout_spec listed_one triangle_spec first_group_spec hashes test
open Shape.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open _root_.Moulin (P Fp)
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Glaze (Runs text)
attribute [local irreducible] Glaze.Runs

theorem hashes_length {a : Ask} {π : Pairs} {dg step y K} : (Tie.hashes a π step dg y K).length = 96 * (a.N - 1) := by
  rw [Tie.hashes, GlazeJoined.Sign.flat_length _ 96 _ fun x _ => by simp [Pairs.hand, Pairs.tag, Packed.sums, Glaze.digest, Mldsa.read], List.length_range, Nat.mul_comm]
theorem room {α} (x : alloc.vec.Vec α) (e : x.val = []) (i : Usize) : alloc.vec.Vec.reserve_exact Global x i = ok x := by
  unfold glaze_lasting_samples.alloc.vec.Vec.reserve_exact alloc.vec.Vec.reserve; rw [if_pos (by rw [e]; scalar_tac)]
theorem packed_length (f g) : (Tie.packed f g).length = 4180 := by rw [Tie.packed, List.length_append, Wide.Own.packWide_length, packZ_length]; simp
theorem opened_is {o : setup.tie.Opened} {b y} (e : Tie.opened b = some y) (h : Bigs o.own.val y.1 ∧ AreZ o.columns.val y.2) :
    Tie.Residues o.own.val 4 (y.1[·]!) ∧ Tags.Holds IsZ o.columns.val 2 (y.2[·]!) := by
  obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨v, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have l2 := (unpackZ_length e2).1
  unfold unpackWide at e1
  dsimp only at e1 h ⊢
  split at e1
  swap
  · cases e1
  next c =>
  obtain rfl := Option.some.inj e1
  have l0 : (GlazeJoined.cut 22 4 (b.take 88)).length = 4 := by simp [GlazeJoined.cut]
  generalize GlazeJoined.cut 22 4 (b.take 88) = z at *
  have l1 : o.own.val.length = 4 := by have := congrArg List.length h.1; simpa [l0] using this
  refine ⟨⟨⟨l1, fun i a => ?_⟩, fun i a => ?_⟩, l2 ▸ holds_of h.2⟩
  · rw [← h.1]; simp [a]
  · have := c.2 _ (List.mem_map_of_mem (List.getElem_mem (l := z) (n := i) (by omega)))
    dsimp only
    rw [getElem!_pos _ i (by simp; omega), List.getElem_map, List.getElem_map]
    exact ⟨by positivity, by exact_mod_cast this⟩

variable [X : glaze_lasting_samples.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Wide.Laws] [Packed.Laws] [Tags.Joins] [Share.Laws] [Keys.Laws K] [Tie.Weights] [Tie.Ties] [Tie.Tests]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run ε ω}
  (w : Wide) (sg : σ.signers = r.ask.indices) (h : RunIs B c r)
include h
theorem RunIs.place_lt : r.π.place < r.ask.N := by have := h.pairs.1.1.2.2.2.2.1; rwa [h.pairs.1.2, List.length_range] at this
theorem RunIs.places : r.ch.parties.places .signers = List.range r.ask.N := h.channel.2.2.2.1 ▸ (places_eq r.ask).1
theorem RunIs.old : ¬ r.ch.parties.IsNew r.ch.place := h.channel.2.2.1.old.1
theorem RunIs.others : (r.ch.parties.others .signers r.ch.place).length = r.ask.N - 1 := by
  rw [Parties.others, h.places, ← h.pairs.2.1, List.length_erase_of_mem (List.mem_range.2 h.place_lt), List.length_range]
theorem RunIs.seen : r.ch.place ∈ r.ch.parties.places .signers := by rw [h.places, ← h.pairs.2.1]; exact List.mem_range.2 h.place_lt
variable {n : moulin_mpc.channel.Channel} {M : moulin_mpc.channel.Landed} {l : Landed} {d : Bytes}
/-- The lengths of a listed field and of the handed field in a reply of three fields. -/
theorem RunIs.heard {fs} (hl : Heard r.ch fs M l) : (∀ i k, fs[i]? = some (plain .listed [.bytes k] .signers .signers) → (l.common.getD i []).length = r.ask.N * k) ∧
    (∀ i k, fs[i]? = some (plain .handed [.bytes k] .signers .signers) → (l.own.getD i []).length = k * (r.ask.N - 1)) := by
  obtain ⟨-, ⟨-, f⟩, rfl⟩ := hl
  refine ⟨fun i k e => ?_, fun i k e => ?_⟩
  · rw [((f i _ e).1 fun _ => .inl h.old).1]
    simp [Field.common, plain, Field.entryOf, len_flatMap, h.places]
  · rw [((f i _ e).2 h.channel.2.1).1]
    simp [Field.own, plain, h.seen, h.others, len, Nat.mul_comm]

include w in
theorem entry_at {fs k} (hl : Heard r.ch fs M l) (i : Usize) (f : l.fields[i.val]? = some (plain .listed [.bytes k] .signers .signers)) (j : Usize) (hj : j.val < r.ask.N) :
    moulin_mpc.channel.Landed.entry M i j ⦃ y => bytes y.val = l.entry i.val j.val ∧ y.val.length = k ⦄ := by
  have fits := (hl.2.1.2 _ _ f).1 fun _ => .inl h.old
  have mem : j.val ∈ l.parties.places .signers := by rw [hl.2.1.1, h.places]; exact List.mem_range.2 hj
  rw [← hl.2.1.1] at fits
  refine spec_mono (entry_spec w hl.1 f trivial fits.1 mem) fun y e => ⟨e, ?_⟩
  rw [← bytes_length, e, entry_length f trivial fits mem]; simp [plain, Field.entryOf]
include w sg
/-- The message of the next round leaves, with new weights, parts and check. -/
theorem went (hr : 19 ≤ r.round ∧ r.round ≤ 22) (hn : ChannelIs n { r.ch with dg := d }) {fi FI la LA se SE ro RO ma MA CO pg PG hg HG pv PV vf VF} (k : Usize) (hk : k.val = r.round + 1)
    (weights : Option.Rel Tie.FirstIs fi FI ∧ Option.Rel (Tie.SecondIs r.ask) se SE ∧ Rust.ints la.val = LA ∧ (21 ≤ r.round + 1 → LA.length = 12))
    (row : Option.Rel (Stores · (r.ch.place = 0) ·) ro RO) (held : r.round = 19 → List.Forall₂ (Option.Rel HeldIs) hg.val HG ∧ HG.length = r.ask.N - 1)
    (columns : List.Forall₂ (fun (t : samples.Toward) => Joined t.long.val t.joined.val) pv.val PV ∧ List.Forall₂ OnIs vf.val VF ∧ PV.length = r.ask.N - 1 ∧
      VF.length = if r.round + 1 < 21 then 0 else r.ask.N - 1)
    (mac : 22 ≤ r.round + 1 → MacIs r.ch (Shape.fields r.ask En 22) ma MA CO ∧ (r.round + 1 = 22 → CO = none)) (y : alloc.vec.Vec (alloc.vec.Vec U8)) {data}
    (hd : owned y.val = data) (sized : List.Forall₂ (Sized r.ch) (Shape.fields r.ask En k.val) data) :
    Runs (setup.Run.send I { c with channel := n, first := fi, lanes := la, second := se, row := ro, mac := ma, proving := pg, holding := hg, provers := pv, verifiers := vf } k y)
      (pure (Run.send calls En { r with
        ch := { r.ch with dg := d }, first := FI, lanes := LA, second := SE, row := RO, mac := MA, commits := CO, proving := PG, holding := HG, provers := PV,
        verifiers := VF } k.val data) : Go _).run (Went B c.request r.round) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.channel
  refine Glaze.Runs.some (spec_mono (send_spec' w B sg
    (c := { c with channel := n, first := fi, lanes := la, second := se, row := ro, mac := ma, proving := pg, holding := hg, provers := pv, verifiers := vf })
    h.request.1 h.prep.1 hn c2 c4 k y hd sized) ?_)
  rintro _ ⟨z, m, rfl, e1, e2, e3⟩
  refine ⟨⟨z, rfl, e1⟩, fun _ => hk ▸ message_length (ch := { r.ch with dg := d }) c2 sized, rfl, h.round.1, fun i hi => ⟨h.request, ⟨hi, by dsimp only; omega⟩, ⟨e2, c2, c3, c4, fun t => by have := c5 t; omega⟩,
    fun _ => ⟨e3, congrArg (Shape.fields r.ask En) hk⟩,
    h.pairs, ⟨h.coins.1, fun t => by simp at t, h.coins.2.2⟩, ?_, ⟨h.prep.1, fun t => by dsimp only at t; omega, fun t => by simp at t, fun t => by dsimp only at t; omega,
      fun t => by dsimp only at t; omega, fun t => by dsimp only at t; omega⟩, ⟨h.kept.1, row⟩, ⟨h.lifted.1, h.lifted.2.1, fun t => by dsimp only at t; omega⟩,
    ⟨h.share.1, fun _ => h.share.2.1 (by omega), h.share.2.2.1, h.share.2.2.2.1, fun t => by dsimp only at t; omega⟩,
    ⟨h.ends.1, fun t => by dsimp only at t; omega, fun t => by dsimp only at t; omega, fun t => by dsimp only at t; omega, fun t => held (by dsimp only at t; omega)⟩,
    ⟨columns.1, columns.2.1, columns.2.2.1.trans (if_neg (by dsimp only; omega)).symm, columns.2.2.2⟩, weights, mac⟩⟩
  obtain ⟨t1, t2, t3, t4, -⟩ := h.tosses
  rw [if_neg (by omega)] at t2 t3
  exact ⟨t1, by rw [if_neg (by simp)]; exact t2, by rw [if_neg (by dsimp only; omega)]; exact t3, t4, fun t => by dsimp only at t; omega⟩
omit sg in
theorem tossed_runs (hr : 11 ≤ r.round) (hn : ChannelIs n { r.ch with dg := d }) (i : U8) (hi : i.val = 4 ∨ i.val = 5) (hl : Heard r.ch [tossing' i.val .signers .signers] M l) :
    Runs (moulin_mpc.toss.Tosses.open c.tosses n M i) (Run.tossed calls { r with ch := { r.ch with dg := d } } l i.val).run fun x y => match y with
      | .ok t => ∃ k, x = .Ok k ∧ bytes k.sum.val = t | .error e => ∃ e', x = .Err e' ∧ e = .Engine e' := by
  obtain ⟨t1, -, t3, -⟩ := h.tosses
  rw [if_neg (by omega)] at t3
  obtain ⟨⟨l₀, i₀⟩, e, f⟩ := t3
  rw [show r.listed = _ from e] at t1
  have := tosses_open w (ch := { r.ch with dg := d }) hn t1 hl (f := tossing' i.val .signers .signers) rfl trivial (fun _ => .inl h.old)
    (fun f₀ m j hj => ⟨f f₀ m ▸ hj, entry_same ..⟩) (i := i) (by omega)
  unfold Run.tossed
  dsimp only at this ⊢
  rw [show r.listed = _ from e, owed_some]
  dsimp only
  generalize toss calls _ l₀ i₀ (i.val - 4) l 0 i.val = y at this ⊢
  cases y with
  | ok y => refine Glaze.Runs.some (y := Except.ok y.total) (spec_mono this fun x q => ?_); cases x; exacts [⟨_, rfl, congrArg Coin.total q⟩, q.elim]
  | error e => refine Glaze.Runs.some (y := Except.error (glaze_lasting.error.Abort.Engine e)) (spec_mono this fun x q => ?_); cases x; exacts [q.elim, ⟨_, rfl, congrArg _ (Eq.symm q)⟩]

variable (hn : ChannelIs n (r.ch.absorb calls l)) (hl : Heard r.ch (Shape.fields r.ask En r.round) M l)
include hn hl
omit w sg hl in
theorem RunIs.absorbed (hr : r.round ≠ 0) : ∃ d, r.ch.absorb calls l = { r.ch with dg := d } ∧ ChannelIs n { r.ch with dg := d } := by
  have t : r.ch.task = none := by by_contra t; exact hr (h.channel.2.2.2.2 t)
  have : r.ch.absorb calls l = { r.ch with dg := l.digest calls r.ch.dg } := by simp only [Chan.absorb, t]
  exact ⟨_, this, this ▸ hn⟩
theorem claim_runs (toss : Tie.Tossed) (hr : r.round = 19) : Runs (setup.Run.claim I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.claim calls En l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_pos (by omega)] at k3 k4
  obtain ⟨p1, p2⟩ := h.ends.2.2.2.1 (by omega)
  have hs := h.request.1
  have ⟨hf', _, hN, fit⟩ := hs
  have N := fit.2.2.2; have N4 := fit.2.2.1
  rw [hr] at hl
  rw [e]
  unfold setup.Run.claim Run.claim
  dsimp only
  refine Runs.go (tossed_runs w h (by omega) hn 4#u8 (.inl rfl) hl) ?_ ?_
  swap
  · rintro _ _ ⟨x, rfl, rfl⟩; simp only [berr, bind_tc_ok, from_engine]; exact (spec_ok _).2 rfl
  rintro _ _ ⟨k, rfl, rfl⟩
  simp only [bok, bind_tc_ok, moulin_mpc.toss.Coin.impl.sum, core.option.Option.as_ref]
  refine Runs.drawn (toss _ _ _ _ hs) fun f x _ hf => ?_
  obtain ⟨a1, b1⟩ | ⟨o, O, a1, b1, ho⟩ := rel_cases h.share.2.2.1
  · simp only [a1, b1, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  simp only [due_of a1, owed_of b1, bind_tc_ok, bok, Std.lift, secret_deref, alloc.vec.Vec.deref_mut, uncurry_apply_pair,
    room _ (List.length_eq_zero_iff.1 (k1.length_eq.trans k3))]
  refine step' (Tie.Weights.opens _ hf ⟨ho.1.1.1, fun i a => by have := ho.1.2 i a; rw [abs_le]; omega⟩ ho.2.1 ho.2.2.1) fun op ⟨o1, o2⟩ => ?_
  refine step' (Tie.Tests.write op (map_of o1.1) (fun y m => by obtain ⟨i, a, rfl⟩ := mem_listOf m; exact o1.2 i a) listOf_length (all_of o2) listOf_length) fun li e2 => ?_
  generalize hy : packWide _ ++ packZ _ = Y at e2 ⊢
  have lY : Y.length = 121 := by rw [← hy, List.length_append, Wide.Own.packWide_length, packZ_length, listOf_length, listOf_length]
  refine step' (Usize.sub_spec (x := c.request.shape.parties) (y := 1#usize) (by simp; omega)) fun _ _ => ?_
  unfold setup.shorten setup.shorten_loop
  refine step' (take_loop (R := PartIs) (Q := fun (t : samples.Toward) => Joined t.long.val t.joined.val) (fun q => Tie.packed (x.trees q.1.trees q.1.masks) (x.column q.1.table)) shrunk _ _ p1 _ _
    (List.length_eq_zero_iff.1 (k1.length_eq.trans k3)) rfl (fun i it it' s t z hi nx eu => ?_) (fun i it it' s t z hi u U nx hi' lt lz eu hu => ?_)
    fun it it' s t z nx => by simp only [setup.shorten_loop.body, nx, bind_tc_ok]; rfl) ?_
  · simp only [setup.shorten_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, e1, eb⟩
    simp only [e1, eu, core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, from_engine]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · simp only [setup.shorten_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, e1, eb⟩
    simp only [e1, eu, core.option.Option.take, uncurry_apply_pair, due_some, bind_tc_ok, bok]
    exact spec_bind (Tie.Weights.sums hf hu.1) fun a ea => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun z' ez => spec_bind (joined_of hu) fun j ej =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t' et => (spec_ok _).2 ⟨_, _, _, _, a, rfl, by rw [eb]; simp, et, ej, ez, ea⟩
  rintro ⟨o', s1, v1⟩ g
  dsimp only at g
  cases eP : r.proving.mapM id <;> simp only [eP] at g
  · simp only [g, uncurry_apply_pair, berr, bind_tc_ok, residual_err, owed_none]; exact Glaze.Runs.ok rfl
  next parts =>
  obtain ⟨z, rfl, z1, z2, z3⟩ := g
  replace z1 : z.val.map (text ·.val) = parts.map fun q => Tie.packed (x.trees q.trees q.masks) (x.column q.table) := by
    rw [z1]; conv_rhs => rw [← List.zipIdx_map_fst 0 parts, List.map_map]
    rfl
  simp only [uncurry_apply_pair, bok, bind_tc_ok, owed_some]
  have lv := ho.2.2.1.1
  have := tie_lanes_val
  refine step' (hf' ▸ keyed_spec) fun i4 h4 => Glaze.Runs.step ?_
  step as ⟨u, u1, u2⟩
  refine Glaze.Runs.step ?_
  step as ⟨i5, h5⟩
  refine Glaze.Runs.step ?_
  step as ⟨v, v1', v2⟩
  have hu : AreZ u.val (listOf 8192 O.values) := all_of ⟨by simpa [h4] using u2, fun i a => by simpa [u1, List.slice] using ho.2.2.1.2 i (by simp [u1, List.slice] at a; omega)⟩
  have hv : AreZ v.val (listOf 12 fun l => O.values (8192 + l)) := all_of ⟨by simp only [Slice.length] at v2; omega, fun i a => by
    simpa [v1', List.slice, h4] using ho.2.2.1.2 (8192 + i) (by simp only [Slice.length] at v2; omega)⟩
  refine Runs.drawn (Tie.Ties.claims _ u v hf h.pairs.1 hu listOf_length hv listOf_length) fun cl zz _ ⟨e3, l3⟩ =>
    step' (Arith.Laws.pack _ _ (by rw [deref_val]; exact e3) (by simp [e3.length_eq, l3]; omega)) fun cb e4 => ?_
  have lp : parts.length = r.ask.N - 1 := z3.trans p2
  refine step' (Tie.Tests.hashes _ _ li.deref z fit h.pairs.1 (by rw [Slice.length, deref_val, ← bytes_length, show bytes li.val = _ from e2, lY]; norm_num)
    ⟨z1, by simp [packed_length]⟩ (by simp [lp])) fun hb e5 => ?_
  rw [deref_val, show bytes li.val = Y from e2, show (UScalar.cast .U8 setup.shape.CLAIMS).val = 20 by rw [UScalar.cast_val_eq, claims_val]; rfl] at e5
  rw [← claims_val]
  refine went w sg h (by omega) hn _ (by rw [hr, claims_val]) ⟨.some hf, h.weights.2.1, h.weights.2.2.1, fun t => by omega⟩ h.kept.2 (fun _ => h.ends.2.2.2.2 (by omega))
    ⟨z2, k2, by simp [lp], k4.trans (if_pos (by omega)).symm⟩ (fun t => by omega) _ ?_ ?_
  · rw [listed_val]; simp only [owned, List.map_cons, List.map_nil, show bytes li.val = Y from e2, e4, show bytes hb.val = _ from e5, claims_val]; rfl
  rw [claims_val]
  refine .cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) .nil))
  · simp [plain, Field.sent, Field.entryOf, h.seen, lY]
  · simp [plain, Field.sent, Field.entryOf, h.seen, l3, Form.len]
  · simp [plain, Field.sent, Field.entryOf, h.seen, h.others, hashes_length, lp, len, Nat.mul_comm]
theorem claimed_runs (hr : r.round = 20) : Runs (setup.Run.claimed I { c with channel := n } c.request.shape c.channel.digest M)
    ({ r with ch := r.ch.absorb calls l }.claimed calls En r.ch.dg l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_neg (by omega)] at k3; rw [if_pos (by omega)] at k4
  obtain ⟨p1, p2⟩ := h.ends.2.2.2.2 (by omega)
  have ⟨_, _, hN, fit⟩ := h.request.1
  have N := fit.2.2.2; have N4 := fit.2.2.1
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  rw [hr] at hl
  obtain ⟨l0, l2⟩ := h.heard hl
  have l0 := l0 0 121 rfl
  have l2 := l2 2 96 rfl
  have three : l.fields.length = 3 := by rw [hl.2.2]; rfl
  rw [e, ← h.channel.1.dg]
  unfold setup.Run.claimed Run.claimed
  dsimp only
  obtain ⟨a1, b1⟩ | ⟨f, x, a1, b1, hf⟩ := rel_cases h.weights.1
  · simp only [a1, b1, core.option.Option.as_ref, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  simp only [core.option.Option.as_ref, due_of a1, bind_tc_ok, bok, owed_of b1, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair,
    room _ (List.length_eq_zero_iff.1 (k2.length_eq.trans k4))]
  have f0 : l.fields[(0#usize).val]? = some (plain .listed [.bytes 121] .signers .signers) := by rw [hl.2.2]; rfl
  unfold setup.openings setup.openings_loop
  refine step' (read_loop (R := fun (o : setup.tie.Opened) y => Tie.Residues o.own.val 4 (y.1[·]!) ∧ Tags.Holds IsZ o.columns.val 2 (y.2[·]!)) _ (fun j => Tie.opened (l.entry 0 j)) _ _ rfl
    (fun i it it' s hi nx ls => ?_) fun it it' s nx => by simp only [setup.openings_loop.body, nx, bind_tc_ok]; rfl) fun o ho => ?_
  · simp only [setup.openings_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (entry_at w h hl 0#usize f0 i (by omega)) fun y ⟨ey, ly⟩ => ?_
    refine spec_bind (Tie.Tests.read y (by simp [ly])) fun o ho => ?_
    rw [ey] at ho
    obtain ⟨a, b⟩ | ⟨u, U, a, b, q⟩ := rel_cases ho
    · simp only [a, core.option.Option.ok_or, bind_tc_ok, berr, residual_err, spec_ok]; rw [show Tie.opened (l.entry 0 i.val) = none from b]; trivial
    · simp only [a, core.option.Option.ok_or, bind_tc_ok, bok]
      rw [show Tie.opened (l.entry 0 i.val) = some U from b]
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun s' es => (spec_ok _).2 ⟨s', u, rfl, es, opened_is b q⟩
  rw [hN] at ho
  cases eA : (List.range r.ask.N).mapM fun j => Tie.opened (l.entry 0 j) <;> simp only [eA] at ho
  · simp only [ho, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  next all =>
  obtain ⟨ov, rfl, o1, o2⟩ := ho
  simp only [bok, bind_tc_ok]
  refine step' (private_spec w hl.1 (by simp [three])) fun z ez => ?_
  have lz : z.length = 96 * (r.ask.N - 1) := by rw [Slice.length, ← bytes_length, ez]; exact l2
  refine step' (Tie.Tests.tagged _ _ z fit h.pairs.1 lz) fun o ho => ?_
  rw [ez, show (UScalar.cast .U8 setup.shape.CLAIMS).val = 20 by rw [UScalar.cast_val_eq, claims_val]; rfl] at ho
  rw [show Tie.tagged r.ask r.π 20 _ (l.own.getD 2 []) = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  refine step' (Usize.sub_spec (x := c.request.shape.parties) (y := 1#usize) (by simp; omega)) fun _ _ => ?_
  unfold setup.shrink setup.shrink_loop
  refine step' (take_loop (R := HeldIs) (Q := OnIs) (fun (y, k) => let (own, u) := all[partner r.π.place k]!
      Tie.packed (fun j => (y.missing (j / 4) * own[j % 4]! - x.trees y.keys.trees y.keys.masks j) % Q2) fun j => x.column y.keys.table j - y.digits (j / 2) * u[j % 2]!)
    (fun y => (listOf 20 y.digits, shrunk y.keys)) _ _ p1 _ _ (List.length_eq_zero_iff.1 (k2.length_eq.trans k4)) rfl (fun i it it' s t z hi nx eu => ?_)
    (fun i it it' s t z hi u U nx hi' lt lz eu hu => ?_) fun it it' s t z nx => by simp only [setup.shrink_loop.body, nx, bind_tc_ok]; rfl) ?_
  · simp only [setup.shrink_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, e1, eb⟩
    simp only [e1, eu, core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, from_engine]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · simp only [setup.shrink_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, e1, eb⟩
    simp only [e1, eu, core.option.Option.take, uncurry_apply_pair, due_some, bind_tc_ok, bok]
    refine spec_bind (partner_spec _ i (by omega)) fun j ej => ?_
    have jl : j.val < r.ask.N := by rw [ej, partner]; split <;> omega
    have lo := o1.length_eq
    refine spec_bind (Slice.index_usize_spec _ j (by simp; omega)) fun op eo => ?_
    have q := forall_get o1 (i := j.val) (by omega)
    rw [← getElem!_pos all j.val (by omega), show ov.val[j.val]'_ = op by simp [eo], ej, pl] at q
    refine spec_bind (Tie.Weights.expected _ _ hf hu.1.1 hu.2.1.1 hu.2.1.2 ⟨hu.2.2.1, fun c a => by have := hu.2.2.2 c a; rw [abs_le]; omega⟩ q.1 q.2) fun a ea =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun z' ez => spec_bind (joined_of hu.1) fun j ej =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t' et => (spec_ok _).2 ⟨_, _, _, _, a, rfl, by rw [eb]; simp, et,
        ⟨ej, map_of hu.2.2.1, listOf_length, fit_of hu.2.2.2⟩, ez, ea⟩
  rintro ⟨o', s1, v1⟩ g
  dsimp only at g
  cases eP : r.holding.mapM id <;> simp only [eP] at g
  · simp only [g, uncurry_apply_pair, berr, bind_tc_ok, residual_err, owed_none]; exact Glaze.Runs.ok rfl
  next held =>
  obtain ⟨zs, rfl, z1, z2, z3⟩ := g
  have lp : held.length = r.ask.N - 1 := z3.trans p2
  simp only [uncurry_apply_pair, bok, bind_tc_ok, owed_some]
  refine step' (private_spec w hl.1 (by simp [three])) fun z' ez' => step' (Wire.common_spec w hl.1 (by simp [three])) fun y ey => ?_
  refine step' (Tie.Tests.test (n := 121) _ z' y zs fit h.pairs.1 (by rw [Slice.length, ← bytes_length, ez']; exact l2)
    (by rw [Slice.length, ← bytes_length, ey, Nat.mul_comm]; exact l0) (by norm_num) ⟨z1, fun y m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp only [packed_length]; norm_num⟩ (by simp [lp])) fun o ho => ?_
  rw [ez', ey] at ho
  rw [show Tie.test r.ask r.π 121 _ (l.own.getD 2 []) (l.common.getD 0 []) _ = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have f1 : l.fields[(1#usize).val]? = some (plain .summed [⟨36, 44, 0⟩] .signers .signers) := by rw [hl.2.2]; rfl
  have same : (plain .summed [⟨36, 44, 0⟩] .signers .signers).common r.ch.parties = [Form.summed ⟨36, 44, 0⟩ r.ask.N] := by simp [plain, Field.common, h.places]
  have fits := (hl.2.1.2 1 _ f1).1 fun _ => .inl h.old
  refine step' (MoulinUnaided.Engine.forms_spec hl.1 f1) fun fs hv => ?_
  rw [hl.2.1.1, same] at hv
  rw [same] at fits
  have len : fs.val.length = 1 := by simpa [formsOf] using congrArg List.length hv
  refine step' (GlazeJoined.Sign.vec_at _ _ (by simp [len])) fun u hu => step' (Wire.common_spec w hl.1 (by simp [three])) fun y1 ey1 => ?_
  have fu : formOf u = Form.summed ⟨36, 44, 0⟩ r.ask.N := by simpa [formsOf, hu] using List.getElem_of_eq hv (i := 0) (by simp [formsOf, len])
  have cl := clog_small N
  have bits : u.bits.val = 44 + Nat.clog 2 r.ask.N := congrArg Form.bits fu
  refine step' (read_words (v := u) (by rw [fu]; exact ⟨by simp only [Form.summed, if_true]; omega, by simp only [Form.summed, if_true]; omega, by simp [Form.summed]⟩) (by omega)
    (by have := fits.1; rw [fu, ← bytes_length, ey1]; simpa using this)) fun ws hw => ?_
  rw [fu, ey1] at hw
  refine step' (Tie.Tests.lanes _ h.request.1 (by simpa [Form.read, Form.summed, unpack] using congrArg List.length hw)) fun o ho => ?_
  rw [deref_val, hw] at ho
  rw [show lanes r.ask (Form.read _ (l.common.getD 1 [])) = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok la =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have two := h.tosses.2.1
  rw [if_neg (by omega)] at two
  refine step' (tosses_opening h.tosses.1 (i := 5#u8) (by simp [two])) fun op eo => ?_
  rw [← toss_b_val]
  refine went w sg h (by omega) hn _ (by rw [hr, toss_b_val]) ⟨h.weights.1, h.weights.2.1, rfl, fun _ => lanes_length ho.symm⟩ h.kept.2 (fun t => by omega)
    ⟨k1, z2, k3, by rw [if_neg (by omega)]; simp [lp]⟩ (fun t => by omega) _ (by rw [listed_val]; exact congrArg (· :: []) eo) ?_
  rw [toss_b_val]
  refine .cons (fun _ _ => ?_) .nil
  rw [h.tosses.1.2.2.2.1 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)]
  simp [tossing', plain, Field.entryOf]
theorem tie_runs (hr : r.round = 21) : Runs (setup.Run.tie I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.tie calls En l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_neg (by omega)] at k3 k4
  have fit := h.request.1.2.2.2
  have N := fit.2.2.2
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  rw [hr] at hl
  rw [e]
  unfold setup.Run.tie Run.tie
  dsimp only
  refine Runs.go (tossed_runs w h (by omega) hn 5#u8 (.inr rfl) hl) ?_ ?_
  swap
  · rintro _ _ ⟨x, rfl, rfl⟩; simp only [berr, bind_tc_ok, from_engine]; exact (spec_ok _).2 rfl
  rintro _ _ ⟨k, rfl, rfl⟩
  have ho := h.weights.1
  generalize c.first = o at ho ⊢
  generalize r.first = O at ho ⊢
  cases ho with
  | none => simp only [core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, bok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some f x hf =>
  simp only [core.option.Option.take, uncurry_apply_pair, due_some, bok, bind_tc_ok, moulin_mpc.toss.Coin.impl.sum, owed_some]
  refine Runs.drawn (Tie.Ties.second _ _ _ h.request.1 hf (by rw [deref_val, ← h.pairs.1.2, h.pairs.1.1.1])) fun se Y _ hs => ?_
  obtain ⟨a1, b1⟩ | ⟨o, O, a1, b1, ho⟩ := rel_cases h.share.2.2.1
  · simp only [a1, b1, core.option.Option.as_ref, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  simp only [core.option.Option.as_ref, due_of a1, owed_of b1, bind_tc_ok, bok, Std.lift, secret_deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, ct.open]
  refine step' (Tie.Ties.sum _ _ hs (pl ▸ h.place_lt) (by rw [deref_val]; exact all_of ho.2.2.1) (by rw [listOf_length]; norm_num)) fun z ez => step' (one_spec ez) fun z2 e2 =>
    step' (to_vec_spec _) fun li el => ?_
  rw [pl] at e2
  generalize hy : packZ [Y.sum r.π.place _] = y at e2 ⊢
  have ly : y.length = 17 := by rw [← hy]; simp
  replace el : bytes li.val = y := by rw [el, deref_val]; exact e2
  unfold setup.on_tags setup.on_tags_loop
  refine step' (string_loop _ _ (r.provers.map fun p : Side => packZ [Y.sum r.π.place p.joined]) (by simp [k1.length_eq]) id _ rfl (fun i it it' s hi nx ls => ?_)
    fun it it' s nx => by simp only [setup.on_tags_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.provers.val.length := by simpa [k1.length_eq] using hi
    have q := forall_get k1 hi'
    have : i.val < 32 := by have := k1.length_eq; omega
    simp only [setup.on_tags_loop.body, nx, bind_tc_ok, uncurry_apply_pair, secret_deref]
    refine spec_bind (Slice.index_usize_spec _ i (by simpa using hi')) fun p ep => ?_
    replace ep : p = c.provers.val[i.val] := by simp [ep]
    exact spec_bind (Tie.Ties.sum _ _ hs (pl ▸ h.place_lt) (by rw [deref_val, ep]; exact q.2.1) (by rw [q.2.2.2.2]; norm_num)) fun a ea => spec_bind (one_spec ea) fun b eb =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, b, rfl, ev, by simpa [pl] using eb⟩
  rintro s ⟨_, ⟨⟩, hs'⟩
  have hw := h.kept.2
  generalize c.row = o' at hw ⊢
  generalize r.row = O' at hw ⊢
  cases hw with
  | none => simp only [due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some ro S hw =>
  simp only [due_some, bind_tc_ok, bok, owed_some]
  have ll : c.lanes.val.length = 12 := by rw [← h.weights.2.2.2 (by omega), ← h.weights.2.2.1]; simp [Rust.ints]
  refine step' (Tie.Ties.element _ hs hf hw (by simpa using ll)) fun el' he => ?_
  rw [deref_val, h.weights.2.2.1] at he
  have cm := check_commit w (e := Array.make 2#usize [.KeyCommit, .KeyOpen]) (a := "key-commit") (b := "key-open") rfl rfl rfl (fun _ => ⟨by simp, by simp⟩) hn h.coins.1
    (sets := alloc.slice.Slice.into_vec (Array.make 1#usize [(el', alloc.vec.Vec.new U64)]).to_slice) (first := decide (r.ch.place = 0))
    (δ := [(S.held (r.ch.place = 0) 0).check ⟨Y.factor x, -Y.constant r.lanes⟩]) fun _ => by
      rw [listed_val]; exact .cons ⟨1, 8204, S, _, _, 0, he, .inr ⟨rfl, rfl⟩, by
        simp only [Finset.univ_unique, Finset.sum_singleton, MoulinUnaided.group, Pi.zero_apply, dite_eq_ite, ite_self]
        rw [show (fun _ : Fin 3 => (0 : Fp)) = 0 from rfl, map_zero, zero_sub]; rfl⟩ .nil
  rw [if_pos (show ({ r.ch with dg := bytes n.digest.val } : Chan).party = true from h.channel.2.1), List.sum_singleton, ← h.pairs.2.1] at cm
  refine step' cm fun o ho' => ?_
  generalize Checking.start calls _ "key-commit" "key-open" _ = y' at ho' ⊢
  match o, y', ho' with
  | .Err _, .error _, q => rw [q, engined_error]; simp only [berr, bind_tc_ok, from_engine]; exact Glaze.Runs.ok rfl
  | .Ok (ma, rd), .ok (V, R), ⟨⟨j1, j2, j3, j4, j5, _, j6⟩, ⟨_, q2, q3⟩, q4, q5⟩ =>
  dsimp only at j1 j2 j3 j4 j5 j6 q2 q3 q4 q5
  rw [q5] at q3
  obtain ⟨y0, eR, sz⟩ : ∃ y0, R.data = [y0] ∧ Sized r.ch (echo "key-commit" [.bytes 81] .signers .signers) y0 := by
    revert q3; generalize R.data = z; rintro (_ | ⟨a, _ | _⟩); exact ⟨_, rfl, a⟩
  obtain ⟨v0, ev, ey⟩ : ∃ v0, rd.data.val = [v0] ∧ bytes v0.val = y0 := by simpa [owned, eR] using q2
  simp only [bok, bind_tc_ok, engined_ok, eR, List.getD_cons_zero, uncurry_apply_pair, id]
  refine step' (Tie.Tests.hashes _ _ li.deref _ fit h.pairs.1 (by rw [Slice.length, deref_val, ← bytes_length, el, ly]; norm_num) ⟨hs', fun y m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp⟩ (by simp [k3])) fun hb e5 => ?_
  rw [deref_val, el, show (UScalar.cast .U8 setup.shape.TIED).val = 22 by rw [UScalar.cast_val_eq, tied_val]; rfl] at e5
  simp only [alloc.vec.Vec.remove, ev, show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, uncurry_apply_pair, bind_tc_ok]
  obtain ⟨rn, er⟩ := Option.isSome_iff_exists.1 (j4.trans h.channel.2.1)
  rw [← tied_val]
  refine went w sg h (by omega) hn _ (by rw [hr, tied_val]) ⟨.none, .some hs, h.weights.2.2.1, fun _ => h.weights.2.2.2 (by omega)⟩ .none (fun t => by omega)
    ⟨k1, k2, k3, k4.trans (if_neg (by omega)).symm⟩
    (fun _ => ⟨⟨key_open (q4 ▸ j1) j2, q4, ⟨rn, er, by rw [j3, er]; rfl, j5 rn er⟩, by revert j6; cases ma.commitments <;> simp⟩, fun _ => rfl⟩) _ ?_ ?_
  · rw [listed_val]; simp only [owned, List.map_cons, List.map_nil, ey, el, show bytes hb.val = _ from e5, tied_val]
  rw [tied_val]
  refine .cons sz (.cons (fun _ _ => ?_) (.cons (fun _ _ => ?_) .nil))
  · simp [plain, Field.sent, Field.entryOf, h.seen, ly]
  · simp [plain, Field.sent, Field.entryOf, h.seen, h.others, hashes_length, len, Nat.mul_comm]
theorem tied_runs (hr : r.round = 22) : Runs (setup.Run.tied I { c with channel := n } c.request.shape c.channel.digest M)
    ({ r with ch := r.ch.absorb calls l }.tied calls En r.ch.dg l).run (Went B c.request r.round) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_neg (by omega)] at k3 k4
  have ⟨_, _, hN, fit⟩ := h.request.1
  have N := fit.2.2.2
  have pl : c.pairs.place.val = r.π.place := by rw [h.pairs.1.1.1]
  rw [hr] at hl
  obtain ⟨l0, l2⟩ := h.heard hl
  have l0 := l0 1 17 rfl
  have l2 := l2 2 96 rfl
  have three : l.fields.length = 3 := by rw [hl.2.2]; rfl
  rw [e, ← h.channel.1.dg]
  unfold setup.Run.tied Run.tied
  dsimp only
  have ho := h.weights.2.1
  generalize c.second = o at ho ⊢
  generalize r.second = O at ho ⊢
  cases ho with
  | none => simp only [core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  | @some f x hf =>
  simp only [core.option.Option.take, uncurry_apply_pair, due_some, bind_tc_ok, bok, owed_some, Std.lift]
  have f1 : l.fields[(1#usize).val]? = some (plain .listed [.bytes 17] .signers .signers) := by rw [hl.2.2]; rfl
  unfold setup.residues setup.residues_loop
  refine step' (read_loop (R := IsZ) _ (fun j => (unpackZ 1 (l.entry 1 j)).map (·[0]!)) _ _ rfl
    (fun i it it' s hi nx ls => ?_) fun it it' s nx => by simp only [setup.residues_loop.body, nx, bind_tc_ok]; rfl) fun o ho => ?_
  · simp only [setup.residues_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (entry_at w h hl 1#usize f1 i (by omega)) fun y ⟨ey, _⟩ => spec_bind (Arith.Laws.unpack y 1#usize (by simp; omega)) fun o ho => ?_
    rw [ey] at ho
    obtain ⟨a, b⟩ | ⟨u, U, a, b, q⟩ := rel_cases ho
    · simp only [a, core.option.Option.ok_or, bind_tc_ok, berr, residual_err, spec_ok]; rw [show unpackZ 1 (l.entry 1 i.val) = none from b]; trivial
    · simp only [a, core.option.Option.ok_or, bind_tc_ok, bok]
      rw [show unpackZ 1 (l.entry 1 i.val) = some U from b]
      have lU : U.length = 1 := (unpackZ_length b).1
      have lu := q.length_eq
      refine spec_bind (GlazeJoined.Sign.vec_at _ _ (by simp; omega)) fun z ez => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun s' es => (spec_ok _).2 ⟨s', z, rfl, es, ?_⟩
      dsimp only
      rw [ez, getElem!_pos U 0 (by omega)]; exact forall_get q _
  rw [hN] at ho
  cases eA : (List.range r.ask.N).mapM fun j => (unpackZ 1 (l.entry 1 j)).map (·[0]!) <;> simp only [eA] at ho
  · simp only [ho, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  next rho =>
  obtain ⟨ov, rfl, o1, o2⟩ := ho
  simp only [bok, bind_tc_ok]
  refine step' (private_spec w hl.1 (by simp [three])) fun z ez => ?_
  refine step' (Tie.Tests.tagged _ _ z fit h.pairs.1 (by rw [Slice.length, ← bytes_length, ez]; exact l2)) fun o ho => ?_
  rw [ez, show (UScalar.cast .U8 setup.shape.TIED).val = 22 by rw [UScalar.cast_val_eq, tied_val]; rfl] at ho
  rw [show Tie.tagged r.ask r.π 22 _ (l.own.getD 2 []) = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  unfold setup.Run.tied_loop
  refine step' (string_loop _ _ (r.verifiers.zipIdx.map fun ((d, v), k) => let j := partner r.π.place k
      packZ [x.sum j v.joined - Tags.joinQ (fun c => d[c]!) * rho[j]!]) (by simp [k2.length_eq]) (c.pairs, ·) _ rfl (fun i it it' s hi nx ls => ?_)
    fun it it' s nx => by simp only [setup.Run.tied_loop.body, nx, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < c.verifiers.val.length := by simpa [k2.length_eq] using hi
    obtain ⟨q1, q2, q3, q4⟩ := forall_get k2 hi'
    have : i.val < r.ask.N - 1 := by have := k2.length_eq; omega
    simp only [setup.Run.tied_loop.body, nx, bind_tc_ok, uncurry_apply_pair, secret_deref]
    refine spec_bind (partner_spec _ i (by omega)) fun j ej => spec_bind (GlazeJoined.Sign.vec_at _ i hi') fun p ep => ?_
    have jl : j.val < r.ask.N := by rw [ej, partner]; split <;> omega
    have lo := o1.length_eq
    subst ep
    have dg : Tags.Smalls (alloc.vec.Vec.deref c.verifiers.val[i.val].digits).val ((r.verifiers[i.val]'(k2.length_eq ▸ hi')).1[·]!) (2 ^ 31) := by
      rw [deref_val]
      refine ⟨q3 ▸ holds_of (by rw [← q2, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ => rfl), fun t a => ?_⟩
      have := q4 _ (List.getElem_mem (n := t) (by omega))
      dsimp only
      rw [getElem!_pos _ t (by omega), abs_le]; omega
    exact spec_bind (Tie.Ties.sum j _ hf jl (by rw [deref_val]; exact q1.2.1) (by rw [q1.2.2.2.2]; norm_num)) fun a ea => spec_bind (Tags.Joins.digit_q _ dg) fun b eb =>
      spec_bind (GlazeJoined.Sign.vec_at _ j (by omega)) fun u eu => spec_bind (Arith.Laws.mul eb (eu ▸ forall_get o1 _)) fun m em => spec_bind (Arith.Laws.sub ea em) fun t et =>
      spec_bind (one_spec et) fun y ey => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, y, rfl, ev, by
        rw [ey, ← getElem!_pos rho j.val (by omega)]; simp [ej, pl]⟩
  rintro _ ⟨s, rfl, hs⟩
  simp only [uncurry_apply_pair]
  refine step' (private_spec w hl.1 (by simp [three])) fun z' ez' => step' (Wire.common_spec w hl.1 (by simp [three])) fun y ey => ?_
  refine step' (Tie.Tests.test (n := 17) _ z' y s fit h.pairs.1 (by rw [Slice.length, ← bytes_length, ez']; exact l2)
    (by rw [Slice.length, ← bytes_length, ey, Nat.mul_comm]; exact l0) (by norm_num) ⟨hs, fun y m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp⟩ (by simp [k4])) fun o ho => ?_
  rw [ez', ey] at ho
  rw [show Tie.test r.ask r.π 17 _ (l.own.getD 2 []) (l.common.getD 1 []) _ = _ from ho.symm]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  have ll : c.lanes.val.length = 12 := by rw [← h.weights.2.2.2 (by omega), ← h.weights.2.2.1]; simp [Rust.ints]
  refine step' (Tie.Tests.ties _ _ hf (by rw [deref_val]; exact o1) (by simpa using ll)) fun o ho => ?_
  rw [deref_val, h.weights.2.2.1] at ho
  rw [← ho]
  cases o with
  | Err z => simp only [outcome, tested_error, berr, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  | Ok =>
  simp only [outcome, tested_ok, bok, bind_tc_ok]
  obtain ⟨⟨m1, m2, ⟨rn, er, m3, m4⟩, -⟩, -⟩ := h.mac (by omega)
  refine step' (open_beside w m1 hn.fine) ?_
  rintro ⟨rd, _⟩ ⟨q1, rfl⟩
  rw [show 23 = setup.shape.LAST.val from last_val.symm]
  refine went w sg h (by omega) hn _ (by rw [hr, last_val]) (ma := { c.mac with commitments := some M })
    ⟨h.weights.1, .none, h.weights.2.2.1, fun _ => h.weights.2.2.2 (by omega)⟩ h.kept.2 (fun t => by omega) ⟨k1, k2, k3, k4.trans (if_neg (by omega)).symm⟩
    (fun _ => ⟨⟨m1, m2, ⟨rn, er, m3, m4⟩, .some hl⟩, fun t => by omega⟩) _ ?_ ?_
  · rw [q1, m3, show r.mac.rnd = _ from er]; rfl
  · rw [last_val, show r.mac.rnd = _ from er]; exact .cons (fun _ _ => by simp [echo, Field.entryOf, m4]) .nil
attribute [local irreducible] Keys.listOf in
theorem store_runs (hr : r.round = 23) : Runs (setup.Run.store I { c with channel := n } c.request.shape M)
    ({ r with ch := r.ch.absorb calls l }.store calls l).run fun x z => Alike (fun s σ => StepIs s (.done σ)) x.1 z := by
  obtain ⟨d, e, hn⟩ := h.absorbed hn (by omega)
  obtain rfl : d = bytes n.digest.val := hn.dg.symm
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  rw [if_neg (by omega)] at k3 k4
  obtain ⟨s1, s2, s3, fit⟩ := h.request.1
  obtain ⟨⟨m1, m2, ⟨rn, er, -⟩, m5⟩, -⟩ := h.mac (by omega)
  rw [hr] at hl
  rw [e]
  unfold setup.Run.store Run.store
  dsimp only
  generalize eC : c.mac.commitments = o at m5
  generalize r.commits = O at m5 ⊢
  cases m5 with
  | none =>
    simp only [moulin_mpc.check.MacCheck.settle, eC, core.option.Option.take, uncurry_apply_pair, due_none, bind_tc_ok, berr, owed_none, from_engine, uncurry_apply_pair, MoulinUnaided.Wire.residual_err]
    exact Glaze.Runs.ok rfl
  | @some M₀ l₀ m5 =>
  rw [owed_some]
  refine step' (settle_beside w (k := r.mac) hn (fun _ => h.channel.2.2.1.old.2.1) (by rw [m1, m2]; rfl) (by rw [m1]; nofun)
    (by rw [show r.mac.rnd = _ from er]; exact h.channel.2.1.symm) eC m5 (more := []) (by rw [m2]; exact hl)) ?_
  rintro ⟨o, mc⟩ ho
  dsimp only at ho
  generalize r.mac.settle calls r.ch.sid l₀ l = y at ho ⊢
  match o, y, ho with
  | .Err _, .error _, q => rw [q, engined_error]; simp only [uncurry_apply_pair, berr, bind_tc_ok, from_engine]; exact Glaze.Runs.ok rfl
  | .Ok _, .ok _, _ =>
  simp only [uncurry_apply_pair, bok, bind_tc_ok, engined_ok]
  refine step' (cut_loop h.request.1 _ _ k1 k2 (by omega)) ?_
  rintro ⟨pv, vf, _⟩ ⟨rfl, q1, q2⟩
  dsimp only at q1 q2
  simp only [uncurry_apply_pair, moulin_core.secret.Secret.new, core.mem.replace, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
    zeroize.Zeroizing.Insts.CoreCloneClone.clone, core.option.Option.take]
  obtain ⟨a1, b1⟩ | ⟨o, O, a1, b1, ho⟩ := rel_cases h.share.2.2.1
  · simp only [a1, b1, due_none, bind_tc_ok, berr, from_engine, owed_none]; exact Glaze.Runs.ok rfl
  simp only [due_of a1, owed_of b1, bind_tc_ok, bok, uncurry_apply_pair]
  rw [show core.array.CloneArray.clone core.clone.CloneU8 c.own_key.val = ok c.own_key.val by
    obtain ⟨a, e, q⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 c.own_key.val fun _ _ => rfl); rw [e, ← q]]
  simp only [bind_tc_ok]
  refine Glaze.Runs.ok ?_
  show IsStore _ _
  have l1 := k1.length_eq; have l2 := k2.length_eq; have l3 := q1.length_eq; have l4 := q2.length_eq
  refine ⟨⟨⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2, h.place_lt⟩, h.share.2.1 (by omega), ⟨listOf_length, fit_of ho.1.2⟩, by simp [k3, k4], fun p m => ?_⟩, s1,
    ⟨h.request.2, hn.dg, hn.sid, h.pairs.2.2⟩, ⟨by rw [h.pairs.1.1.1], s2⟩, h.share.1, map_of ho.1.1.1,
    List.forall₂_iff_get.2 ⟨by simp; omega, fun i a b => by simpa [IsToward] using forall_get q1 a⟩,
    List.forall₂_iff_get.2 ⟨by simp; omega, fun i a b => by simpa [IsOn] using forall_get q2 a⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  simp only [List.length_zipWith] at hi
  obtain ⟨-, -, a1, a2, a3⟩ := forall_get k1 (i := i) (by omega)
  obtain ⟨⟨-, -, b1, b2, b3⟩, -, b4⟩ := forall_get k2 (i := i) (by omega)
  rw [List.getElem_zipWith]
  exact ⟨⟨a1, a2, by simp [a3]⟩, b4, b1, b2, by simp [b3]⟩
end Refine.GlazeSamples.Setup
