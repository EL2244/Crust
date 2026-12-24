import Refine.GlazeSamples.Proof.Setup.Toward
/-! # The rounds on links -/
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

/-- The spans lie in the reply in order, and each is empty or holds a tag and the bytes of its round. -/
def Spanned (a : Ask) (round own : ℕ) (n : ℕ) (s : List (ℕ × ℕ)) : Prop := s.length = a.N - 1 ∧ ∀ k < a.N - 1, s[k]!.1 ≤ s[k]!.2 ∧ s[k]!.2 ≤ n ∧
  s[k]!.1 + Shape.linked round (partner own k) own ≤ s[k]!.2 ∧ s[k]!.2 ≤ s[k]!.1 + 2 ^ 20
section
variable [X : glaze_lasting_samples.Ext] [Links.Laws]
theorem opened_spec {a p π} (hp : Seats p π a) (fit : a.Fits) (round : Usize) (hr : round.val ≤ 18) (sid dg) (y : Slice U8) (s : Slice (Usize × Usize)) {S : List (ℕ × ℕ)}
    (hS : s.val.map (fun x => (x.1.val, x.2.val)) = S) (sp : Spanned a round.val π.place y.val.length S) (v) (hv : v.val = []) :
    setup.Run.linked_loop0 ⟨0#usize, s.len⟩ round sid p.set p.place p.keys dg y s v ⦃ o =>
      match (List.range (a.N - 1)).mapM fun k => if ((bytes y.val).take S[k]!.2).drop S[k]!.1 = [] then some [] else
        unsealed π (bytes sid.val) (bytes dg.val) (partner π.place k) round.val (((bytes y.val).take S[k]!.2).drop S[k]!.1) with
      | some x => o.val.map (bytes ·.val.val) = x ∧ x.length = a.N - 1 ∧ ∀ k < a.N - 1, inner round.val (partner π.place k) π.place ≤ x[k]!.length ∧ x[k]!.length < 2 ^ 40
      | none => o.val.length < a.N - 1 ⦄ := by
  have h32 : a.N ≤ 32 := fit.2.2.2
  have big := big32
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have pl : p.place.val = π.place := by rw [hp.1.1]
  have lt := hp.1.2.2.2.2.1
  have hn : s.len.val = a.N - 1 := by rw [← sp.1, ← hS]; simp
  generalize hf : (fun k : ℕ => if ((bytes y.val).take S[k]!.2).drop S[k]!.1 = [] then some [] else _) = g
  unfold setup.Run.linked_loop0
  rw [← hn]
  refine index_loop _ (fun k (q : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) => match (List.range k).mapM g with
      | some x => q.val.map (bytes ·.val.val) = x ∧ x.length = k ∧ ∀ i < k, inner round.val (partner π.place i) π.place ≤ x[i]!.length ∧ x[i]!.length < 2 ^ 40
      | none => q.val.length < k) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro k it it' o hk e h2
    have lo : o.val.length ≤ k.val := by
      split at h2
      · rw [← h2.2.1, ← h2.1, List.length_map]
      · omega
    have push (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (hz : g k.val = some (bytes z.val.val))
        (lz : inner round.val (partner π.place k.val) π.place ≤ z.val.val.length ∧ z.val.val.length < 2 ^ 40) :
        (do let o1 ← alloc.vec.Vec.push o z; ok (ControlFlow.cont (it', o1)) : Result (ControlFlow _ (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))))) ⦃ r => ∃ s', r = .cont (it', s') ∧
          match (List.range (k.val + 1)).mapM g with
          | some x => s'.val.map (bytes ·.val.val) = x ∧ x.length = k.val + 1 ∧ ∀ i < k.val + 1, inner round.val (partner π.place i) π.place ≤ x[i]!.length ∧ x[i]!.length < 2 ^ 40
          | none => s'.val.length < k.val + 1 ⦄ := by
      step as ⟨o1, e1⟩
      refine ⟨_, rfl, ?_⟩
      rw [mapM_succ, hz]
      cases e : (List.range k.val).mapM g <;> simp only [e] at h2
      · show o1.val.length < _
        simp [e1, h2]
      · next x =>
        refine ⟨by simp [e1, h2.1], by simp [h2.2.1], fun i hi => ?_⟩
        by_cases c : i = k.val
        · rw [getElem!_pos (x ++ _) i (by simp; omega), List.getElem_append_right (by omega)]; simpa [c] using lz
        · rw [getElem!_pos (x ++ _) i (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos x i (by omega)]; exact h2.2.2 i (by omega)
    have lk : k.val < s.val.length := by simpa using hk
    obtain ⟨s1, s2, s3, s4⟩ := sp.2 k.val (by omega)
    have sk : S[k.val]! = (s.val[k.val].1.val, s.val[k.val].2.val) := by rw [← hS, getElem!_pos _ _ (by simpa using lk), List.getElem_map]
    simp only [setup.Run.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.new]
    step as ⟨i0, i0', h0⟩
    step as ⟨i1', i1, h1⟩
    have e0 : S[k.val]!.1 = i0.val := by rw [sk, ← h0]
    have e1 : S[k.val]!.2 = i1.val := by rw [sk, ← h1]
    rw [e0, e1] at s1 s3 s4; rw [e1] at s2
    step as ⟨m, m1, m2⟩
    have em : ((bytes y.val).take S[k.val]!.2).drop S[k.val]!.1 = bytes m.val := by rw [e0, e1, m1, List.slice, bytes_take, bytes_drop, List.drop_take]
    have le := linked_eq round.val (partner π.place k.val) π.place
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    split
    · next c =>
      have z0 : m.val = [] := by simpa using c
      refine push _ (by rw [← hf]; dsimp only; rw [em, z0]; rfl) ?_
      simp only [Slice.length, z0, List.length_nil] at m2
      show _ ≤ 0 ∧ 0 < _
      split at le <;> omega
    · next c =>
      have z0 : bytes m.val ≠ [] := by simpa [bytes] using c
      refine spec_bind (partner_spec _ k (by omega)) fun j hj => ?_
      rw [pl] at hj
      refine spec_bind (Links.Laws.unclose sid dg j _ m hp.1 (by rw [hj, partner]; split <;> omega) (by omega)) fun x ⟨x1, x2⟩ => ?_
      have gk : g k.val = x.map (bytes ·.val.val) := by
        rw [← hf, x1, hj, show (UScalar.cast .U8 round).val = round.val by scalar_tac]
        dsimp only; rw [em]; exact if_neg z0
      cases x with
      | none =>
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [mapM_succ, gk]
        cases (List.range k.val).mapM g <;> exact Nat.lt_succ_of_le lo
      | some x =>
        refine push x gk ?_
        have := x2 x rfl
        simp only [alloc.vec.Vec.length] at this
        split at le <;> omega
  · rintro it it' o e h
    simp only [setup.Run.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨o, rfl, h⟩

variable {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Packed.Laws] [Keys.Laws K] {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {c : setup.Run E} {r : Run ε ω}
theorem each_answer (w : Wide) (h : Mid c r) {s} (hs : ShapeIs s r.ask) {n : Usize} (hn : n.val = r.ask.N - 1) (rd : c.round.val = r.round)
    (hr : 11 ≤ r.round ∧ r.round ≤ 18) {o : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))} {x} (ho : o.val.map (bytes ·.val.val) = x) (lx : x.length = r.ask.N - 1)
    (hx : ∀ k < r.ask.N - 1, inner r.round (partner r.π.place k) r.π.place ≤ x[k]!.length ∧ x[k]!.length < 2 ^ 40) (sm : 13 ≤ r.round → r.samples.length = 151830 * r.ask.N)
    (out : alloc.vec.Vec U8) (lo : out.val.length ≤ 2 ^ 30) :
    Runs (setup.Run.linked_loop2 I ⟨0#usize, n⟩ c s o out (.Ok ())) (r.each (text out) fun r k => r.answer G K k x[k]!).run fun y z => match z with
      | .ok z => y.2.2 = .Ok () ∧ text y.2.1 = z.1 ∧ Same c y.1 r z.2 ∧ Mid y.1 z.2
      | .error e => y.2.2 = .Err e := by
  have h32 : r.ask.N ≤ 32 := hs.2.2.2.2.2.2
  unfold setup.Run.linked_loop2 Run.each
  rw [fold_run, List.range_eq_range', ← hn]
  refine Glaze.Runs.index_loop _ _ (fun k (q : setup.Run E × alloc.vec.Vec U8 × core.result.Result Unit glaze_lasting.error.Abort) z => match z with
    | .ok z => q.2.2 = .Ok () ∧ text q.2.1 = z.1 ∧ q.2.1.val.length ≤ 2 ^ 30 + k * 2 ^ 20 ∧ Same c q.1 r z.2 ∧ Mid q.1 z.2
    | .error e => q.2.2 = .Err e) _ 0#usize n _ _ (by simp) ⟨rfl, rfl, by simpa using lo, ⟨rfl, rfl⟩, h⟩ ?_ ?_
  · rintro k it it' ⟨c1, out, p⟩ (e | ⟨y, r1⟩) - hk e1 g <;> simp only [setup.Run.linked_loop2.body, e1, bind_tc_ok, uncurry_apply_pair]
    · obtain rfl : p = .Err e := g
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact Glaze.Runs.ok ⟨_, rfl, rfl⟩
    obtain ⟨rfl, h1, h2, h3, h4⟩ := g
    dsimp only at h1 h2 h3 h4
    have ask : r1.ask = r.ask ∧ r1.round = r.round ∧ r1.π = r.π ∧ c1.round = c.round ∧ r1.samples = r.samples := by rw [h3.2, h3.1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have lo : k.val < o.val.length := by rw [← ho, List.length_map] at lx; omega
    have ek : bytes o.val[k.val].val.val = x[k.val]! := by rw [← ho, getElem!_pos (List.map _ _) _ (by simpa using lo), List.getElem_map]
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, map_run]
    refine Glaze.Runs.step ?_
    step as ⟨z, hz⟩
    have := answer_runs (I := I) (G := G) (K := K) h4 w (ask.1 ▸ hs) k z.val.deref out (by rw [ask.1]; omega) (by rw [ask.2.1, ask.2.2.2.1, rd]) (ask.2.1 ▸ hr)
      (by rw [ask.2.1, ask.2.2.1, deref_val, hz, ← bytes_length, ek]; exact hx _ (by omega)) (by omega) (by rw [ask.2.1, ask.1, ask.2.2.2.2]; exact sm)
    rw [deref_val, hz, ek] at this
    rw [hz]
    refine Runs.go this ?_ ?_
    · rintro ⟨_, c2, o2⟩ ⟨v, r2⟩ ⟨rfl, v1, v2, s1, s2⟩
      dsimp only at v1 v2
      refine Glaze.Runs.ok ⟨_, rfl, rfl, by rw [← h1]; exact v1, ?_, h3.trans s1, s2⟩
      have := congrArg List.length v1
      simp only [text, List.length_append, bytes_length] at this ⊢
      omega
    · rintro ⟨_, c2, o2⟩ x rfl
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨c1, out, p⟩ (e | z) e1 g <;> simp only [setup.Run.linked_loop2.body, e1, bind_tc_ok, uncurry_apply_pair]
    · exact (spec_ok _).2 ⟨_, rfl, g⟩
    · exact (spec_ok _).2 ⟨_, rfl, g.1, g.2.1, g.2.2.2⟩
end

variable [X : glaze_lasting_samples.Ext] [Arith.Laws] [Streams.Laws] [Links.Laws] {G : Trees.Grown} {K : Keys.Fns} [Transfers.Laws G] [Packed.Laws] [Share.Laws] [Keys.Laws K]
  {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {L} {B : Box I L En σ} {c : setup.Run E} {r : Run ε ω}
/-- What the rounds on links keep of the reading of a run, whose channel and samples may have moved on. -/
structure Linked (B : Box I L En σ) (c : setup.Run E) (r : Run ε ω) : Prop where
  is : RunIs B { c with round := setup.shape.DEAL } { r with round := 11 }
  round : c.round.val = r.round ∧ 11 ≤ r.round ∧ r.round < 19
  samples : 12 ≤ r.round → r.samples.length = 151830 * r.ask.N
  waits : r.round = 11 → Awaits c.channel r.ch r.waiting ∧ r.waiting.fields = Shape.fields r.ask En 12
variable (w : Wide) (sg : σ.signers = r.ask.indices)
include w sg
/-- The answers to all partners, and in round 18 the opening of toss A. -/
theorem tail_runs (H : Linked B c r) {o : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))} {x} {n : Usize} (hn : n.val = r.ask.N - 1)
    (ho : o.val.map (bytes ·.val.val) = x) (lx : x.length = r.ask.N - 1)
    (hx : ∀ k < r.ask.N - 1, inner r.round (partner r.π.place k) r.π.place ≤ x[k]!.length ∧ x[k]!.length < 2 ^ 40) (out : alloc.vec.Vec U8) (lo : out.val.length ≤ 2 ^ 30) :
    Runs (do
      let (self1, out, passed) ← setup.Run.linked_loop2 I { start := 0#usize, «end» := n } c c.request.shape o out (core.result.Result.Ok ())
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch passed
      match cf1 with
      | .Continue _ =>
        let i4 ← c.round + 1#usize
        if i4 < setup.shape.TOSS then
          ct.open_slice core.marker.CopyU8 out.deref
          ok (core.result.Result.Ok out, self1)
        else
          let v ← moulin_mpc.toss.Tosses.opening self1.tosses 4#u8
          setup.Run.send I { self1 with listed := alloc.vec.Vec.new U8, ends := alloc.vec.Vec.new glaze_lasting.setup.transfers.Pair } setup.shape.TOSS
            (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v])))
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r1, self1))
      (do let (out, r) ← r.each (text out) fun r k => r.answer G K k x[k]!
          pure (if r.round < 18 then (out, r) else { r with ends := [], samples := [] }.send calls En 19 [r.rnds.getD 0 []]) : Go _).run
      (Went B c.request r.round) := by
  obtain ⟨h, ⟨rd, hr⟩, sm, wt⟩ := H
  have hs : ShapeIs c.request.shape r.ask := h.request.1
  have ⟨_, _, hN, _, _, h4, h32⟩ := hs
  have big := big32
  obtain ⟨n1, -, n3, n4, n5⟩ := h.ends
  have mid : Mid c r := ⟨h.pairs.1, ⟨h.channel.1.sid, h.channel.1.dg⟩, h.coins.2.2.2, h.share.2.2.1, n1, (n4 (by simp)).1, (n5 (by simp)).1, h.share.2.2.2.1, n3 (by simp),
    (n4 (by simp)).2, (n5 (by simp)).2⟩
  obtain ⟨t1, t2, t3, t4, -⟩ := h.tosses
  obtain ⟨k1, k2, k3, k4⟩ := h.columns
  have nt : r.ch.task ≠ none → False := fun t => by simpa using h.channel.2.2.2.2 t
  refine Runs.go (each_answer w mid hs hn rd (by omega) ho lx hx (fun x => sm (by omega)) out lo) ?_ ?_
  swap
  · rintro ⟨c1, out, _⟩ e rfl
    simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok]
    exact (spec_ok _).2 rfl
  rintro ⟨c1, out, _⟩ ⟨z, r1⟩ ⟨rfl, o1, same, m⟩
  obtain ⟨e, p, q, rfl⟩ : ∃ e p q, c1 = { c with ends := e, proving := p, holding := q } := ⟨_, _, _, same.1⟩
  obtain ⟨e', p', q', rfl⟩ : ∃ e p q, r1 = { r with ends := e, proving := p, holding := q } := ⟨_, _, _, same.2⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ct.open_slice]
  have add : c.round + 1#usize ⦃ i => i.val = r.round + 1 ⦄ := by step*
  refine Glaze.Runs.step (spec_mono add fun i4 h5 => ?_)
  by_cases d : r.round < 18
  · rw [if_pos (by simp [h5, toss_val]; omega), if_pos d]
    refine Glaze.Runs.ok ⟨⟨_, rfl, o1⟩, fun x => by omega, rfl, rd, fun i hi => ?_⟩
    exact {
      request := h.request, round := ⟨hi, by dsimp only; omega⟩
      channel := ⟨h.channel.1, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun t => (nt t).elim⟩
      waiting := fun x => by dsimp only at x ⊢; rw [show r.round + 1 = 12 by omega]; exact wt (by omega)
      pairs := h.pairs, coins := ⟨h.coins.1, nofun, h.coins.2.2⟩
      tosses := ⟨t1, (if_neg nofun).mpr t2, (if_neg (by dsimp only; omega)).mpr t3, t4, fun x => by dsimp only at x; omega⟩
      prep := ⟨h.prep.1, fun x => by dsimp only at x; omega, nofun, fun x => by dsimp only at x; omega, fun x => by dsimp only at x; omega,
        fun x => by dsimp only at x; omega⟩
      kept := h.kept, lifted := ⟨h.lifted.1, h.lifted.2.1, fun x => by dsimp only at x; omega⟩
      share := ⟨h.share.1, fun _ => h.share.2.1 le_rfl, h.share.2.2.1, h.share.2.2.2.1, fun x => sm (by dsimp only at x; omega)⟩
      ends := ⟨m.ends, fun x => by dsimp only at x; omega, fun _ => m.who, fun _ => ⟨m.proving, m.counts.1⟩, fun _ => ⟨m.holding, m.counts.2⟩⟩
      columns := ⟨k1, k2, k3.trans (if_pos (by dsimp only; omega)).symm, k4.trans (if_pos (by dsimp only; omega)).symm⟩
      weights := ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, fun x => by dsimp only at x; omega⟩
      mac := fun x => by dsimp only at x; omega }
  rw [if_neg (by simp [h5, toss_val]; omega), if_neg d]
  replace t2 : r.rnds.length = 2 := t2
  refine Glaze.Runs.step (spec_mono (tosses_opening t1 (i := 4#u8) (by simp; omega)) fun v hv => ?_)
  have f19 : Shape.fields r.ask En 19 = [tossing' 4 .signers .signers] := by simp [Shape.fields, Ask.fields]
  have sized : List.Forall₂ (Sized r.ch) (Shape.fields r.ask En 19) [r.rnds.getD 0 []] := by
    rw [f19]
    refine .cons (fun _ _ => ?_) .nil
    rw [List.getD_eq_getElem _ _ (by omega), t1.2.2.2.1 _ (List.getElem_mem _)]
    simp [tossing', plain, Field.entryOf, len, Form.len, Form.bytes]
  refine spec_mono (send_spec' w B sg (c := { c with listed := alloc.vec.Vec.new _, ends := alloc.vec.Vec.new _, proving := p, holding := q }) hs h.prep.1
    h.channel.1 h.channel.2.1 h.channel.2.2.2.1 _ _ (data := [r.rnds.getD 0 []]) (by simpa [alloc.slice.Slice.into_vec, owned, Array.make] using hv) (toss_val ▸ sized)) ?_
  rintro _ ⟨y, n, rfl, y1, y2, y3⟩
  rw [toss_val] at y1 y3
  have r18 : r.round + 1 = 19 := by omega
  refine ⟨⟨_, rfl, y1⟩, fun _ => by rw [r18]; exact message_length h.channel.2.1 sized, rfl, rd, fun i hi => ?_⟩
  rw [r18] at hi ⊢
  exact {
    request := h.request, round := ⟨hi, by simp⟩
    channel := ⟨y2, h.channel.2.1, h.channel.2.2.1, h.channel.2.2.2.1, fun t => (nt t).elim⟩
    waiting := fun _ => ⟨y3, rfl⟩
    pairs := h.pairs, coins := ⟨h.coins.1, nofun, h.coins.2.2⟩
    tosses := ⟨t1, t2, t3, t4, fun x => by simp at x⟩
    prep := ⟨h.prep.1, fun x => by simp at x, nofun, fun x => by simp at x, nofun, fun x => by simp at x⟩
    kept := h.kept, lifted := ⟨h.lifted.1, h.lifted.2.1, nofun⟩
    share := ⟨h.share.1, fun _ => h.share.2.1 le_rfl, h.share.2.2.1, rfl, fun x => by simp at x⟩
    ends := ⟨.nil, fun x => by simp at x, fun x => by simp at x, fun _ => ⟨m.proving, m.counts.1⟩, fun _ => ⟨m.holding, m.counts.2⟩⟩
    columns := ⟨k1, k2, k3, k4⟩
    weights := ⟨h.weights.1, h.weights.2.1, h.weights.2.2.1, fun x => by simp at x⟩
    mac := fun x => by simp at x }

theorem links_runs (h : RunIs B { c with round := setup.shape.DEAL } { r with round := 11 }) (rd : c.round.val = r.round) (hr : 11 ≤ r.round ∧ r.round < 19)
    (sm : 12 ≤ r.round → r.samples.length = 151830 * r.ask.N) (dg) (y : Slice U8) (s : Slice (Usize × Usize)) {S : List (ℕ × ℕ)}
    (hS : s.val.map (fun x => (x.1.val, x.2.val)) = S) (sp : Spanned r.ask r.round r.π.place y.val.length S) (le : r.ask.summed r.round r.π.place ≤ y.val.length) :
    Runs (setup.Run.linked I c c.request.shape dg y s) (r.onLinks calls En G K (bytes dg.val) (bytes y.val) S).run (Went B c.request r.round) := by
  have hs : ShapeIs c.request.shape r.ask := h.request.1
  have ⟨hf, _, hN, fit⟩ := hs
  have h4 : 4 ≤ r.ask.N := fit.2.2.1
  have pl : c.pairs.place.val = r.π.place := by have := h.pairs.1.1.1; dsimp only at this; rw [this]
  have hn : s.len.val = r.ask.N - 1 := by rw [← sp.1, ← hS]; simp
  have sum : setup.summed c.request.shape c.round c.pairs.place ⦃ i => i.val = r.ask.summed r.round r.π.place ⦄ := rd ▸ pl ▸ summed_spec hs _ _
  unfold setup.Run.linked Run.onLinks
  simp only [Std.lift, bind_tc_ok, uncurry_apply_pair, check_eq]
  refine Glaze.Runs.step (spec_mono (opened_spec (a := r.ask) (π := r.π) h.pairs.1 fit c.round (by omega) c.channel.sid dg y s hS (rd ▸ sp) _ rfl) fun o ho => ?_)
  rw [show bytes c.channel.sid.val = r.ch.sid from h.channel.1.sid, rd] at ho
  split at ho
  swap
  · next e =>
    rw [e, if_neg (by simp [eq_iff_val] at hn ⊢; omega)]
    simp only [branch_err, from_same, bind_tc_ok]
    exact Glaze.Runs.ok rfl
  next x e =>
  obtain ⟨o1, o2, o3⟩ := ho
  rw [e, if_pos (by rw [← o1, List.length_map] at o2; simp [eq_iff_val] at hn ⊢; omega)]
  simp only [branch_ok, bind_tc_ok]
  by_cases d : r.round = 11
  swap
  · rw [if_neg (by simp [eq_iff_val, deal_val]; omega), if_neg d]
    exact tail_runs w sg ⟨h, ⟨rd, hr⟩, sm, fun x => absurd x d⟩ hn o1 o2 o3 (alloc.vec.Vec.new U8) (by simp)
  rw [if_pos (by simp [eq_iff_val, deal_val]; omega), if_pos d]
  refine Glaze.Runs.step (spec_mono sum fun s' es' => Glaze.Runs.step ?_)
  step as ⟨u, u1, u2⟩
  rw [show (bytes y.val).take (r.ask.summed 11 r.π.place) = bytes u.val by rw [u1, ← d, ← es', ← bytes_take]; simp [List.slice]]
  unfold setup.Run.list Run.list
  simp only [Std.lift, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    core.option.Option.as_ref, uncurry_apply_pair, alloc.vec.Vec.deref_mut, bind_assoc]
  have l0 : r.share.length = 143360 := h.share.2.1 le_rfl
  refine Glaze.Runs.step (spec_mono (Share.Laws.dealt _ u hs h.share.1 l0) ?_)
  rintro ⟨z, s2⟩ g
  have keeps {v} (hv : dealt r.ask r.share (bytes u.val) = .ok v) : v.length = 143360 := by
    unfold GlazeLasting.Setup.dealt at hv
    split at hv
    · cases hv; rw [addAt_length, l0]
    · cases hv
  generalize dealt r.ask r.share (bytes u.val) = t at *
  rcases t with t | t <;> obtain ⟨rfl, g⟩ := g
  · simp only [uncurry_apply_pair, branch_err, from_same, bind_tc_ok, tested_error]; exact Glaze.Runs.ok rfl
  have lt := keeps rfl
  have ls : s2.val.length = 143360 := g.length.trans lt
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, tested_ok]
  obtain ⟨a1, b1⟩ | ⟨dr, key, a1, b1, hd⟩ := rel_cases (show Option.Rel DrawsIs c.draws r.key from h.coins.2.2.2)
  · simp only [a1, b1, due_none, bind_tc_ok, branch_err, from_engine, from_same, owed_none, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  obtain ⟨a2, b2⟩ | ⟨R, row, a2, b2, hR⟩ := rel_cases (show Option.Rel (Stores · (r.ch.place = 0) ·) c.row r.row from h.kept.2)
  · simp only [a1, b1, a2, b2, due_some, due_none, bind_tc_ok, branch_ok, branch_err, from_engine, from_same, owed_none, owed_some, uncurry_apply_pair]; exact Glaze.Runs.ok rfl
  simp only [due_of a1, owed_of b1, due_of a2, owed_of b2, bind_tc_ok, branch_ok, bind_assoc, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (hf ▸ keyed_spec) fun i4 h5 => Glaze.Runs.step ?_)
  have lv : (⟨s2⟩ : alloc.vec.Vec glaze_lasting.zq.Zq).val.length = 143360 := ls
  step as ⟨a, ha, _⟩
  replace ha : a.val = s2.val.take 8192 := by rw [ha, h5]; simp [List.slice]
  have V := Keys.Laws.values (K := K) c.channel.digest a h.pairs.1.1 hd (ha ▸ g.take _) (by simp [lt]) hR
  rw [show bytes c.channel.digest.val = r.ch.dg from h.channel.1.dg] at V
  refine Runs.drawn V fun v vs _ hv => ?_
  have O := Keys.Laws.own (K := K) c.channel.sid c.pairs.place v hs hd hv.1 hv.2
  rw [show bytes c.channel.sid.val = r.ch.sid from h.channel.1.sid, pl] at O
  refine Runs.drawn O ?_
  rintro ⟨m, li⟩ ⟨mine, z⟩ - ⟨hm, e1, e2⟩
  dsimp only at hm e1 e2
  have seen : r.ch.place ∈ r.ch.parties.places .signers := by
    have a := h.channel.2.2.2.1; have b := h.pairs.2.1; have := h.pairs.1.1.2.2.2.2.1; have e := h.pairs.1.2
    dsimp only at a b this e
    rw [a, show Parties.places ⟨false, r.ask.indices, 0⟩ .signers = _ from (places_eq r.ask).1, ← b, List.mem_range]; rwa [e, List.length_range] at this
  have sized : List.Forall₂ (Sized r.ch) (Shape.fields r.ask En 12) [z] := .cons (fun _ _ => by simp [plain, Field.sent, Field.entryOf, seen, e2]) .nil
  simp only [uncurry_apply_pair, pure_bind]
  refine Glaze.Runs.step (spec_mono (send_spec' w B sg (c := { c with share := ⟨s2⟩, own := some m }) hs h.prep.1 h.channel.1 h.channel.2.1 h.channel.2.2.2.1 _ _ (data := [z])
    (by rw [listed_val, ← e1]; rfl) (lists_val ▸ sized)) ?_)
  rintro _ ⟨out, n, rfl, y1, y2, y3⟩
  rw [lists_val] at y1 y3
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have lo : out.val.length ≤ 2 ^ 30 := by
    rw [← bytes_length, show bytes out.val = _ from y1, message_length h.channel.2.1 sized]; simp [Shape.fields, plain, Field.sent, Field.entryOf, seen, len]
  have := tail_runs (G := G) (K := K) (B := B) (c := { c with channel := n, share := ⟨s2⟩, own := some m })
    (r := { r with ch := r.ch.sent, waiting := ⟨Shape.fields r.ask En 12, [z]⟩, share := t, mine := some mine }) w sg
    ⟨{ h with
        channel := ⟨y2, h.channel.2⟩, waiting := fun x => by simp at x
        prep := ⟨h.prep.1, fun x => by simp at x, nofun, fun x => by simp at x, nofun, fun x => by simp at x⟩
        share := ⟨g, fun _ => lt, .some hm, h.share.2.2.2.1, fun x => by simp at x⟩ }, ⟨rd, hr⟩, sm, fun _ => ⟨y3, rfl⟩⟩ hn o1 o2 o3 out lo
  rw [y1] at this
  exact this
end Refine.GlazeSamples.Setup
