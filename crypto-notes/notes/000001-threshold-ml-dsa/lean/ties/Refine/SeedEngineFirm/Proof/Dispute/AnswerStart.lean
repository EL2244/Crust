import Refine.SeedEngineFirm.Proof.Dispute.Mine
import Refine.SeedEngineFirm.Proof.Dispute.Rows
import Refine.SeedEngineFirm.Proof.Dispute.Curves
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # A preparer's terms, first answer and factors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : answer.Own T} {o : Own R} {known : asks.Public T} {H : Type} {J : Held H} {held : H}

theorem line_ring (h : On C I u b) {k} (hk : k < b.P.lines.val.length) (hr : classOf (line b.P k).ring = C.cls) :
    (line b.P k).ring = C.whole ∨ C.narrow (line b.P k).ring :=
  have f := h.laws.classes _ (h.facts.lines k hk).2.1 hr
  (Classical.em _).imp f.1 f.2
theorem term_spec (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen) (k i : Usize) (hk : k.val < v.P.lines.val.length)
    (hr : classOf (line v.P k.val).ring = C.cls) (hi : i.val < (line v.P k.val).count.val) {r} (hd : IsReads v.P (line v.P k.val) i.val r)
    {c : Slice (sums.Value T)} {y} (hy : List.Forall₂ (IsValue C (IsWhole (line v.P k.val).ring)) c.val y)
    (hl : y.length = (reads v.P (line v.P k.val) i.val).length) : answer.term I (u, cache) (k, i) r c ⦃ x =>
      List.Forall₂ (IsValue C (IsWhole (line v.P k.val).ring)) x.val
        ((List.range v.P.terms.slots.val).map (formOf C v (line v.P k.val) i.val y)) ⦄ := by
  have F := h.framed
  have f := h.facts.lines _ hk
  obtain ⟨-, -, s3, -, s5, -⟩ := line_sizes F f.1
  obtain ⟨z, hz, zero⟩ := value_default h.laws
  have pl : u.plan = v.P := h.sees.1
  simp only [answer.term, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, h.laws.rings.1, bind_tc_ok, pl, hz, lift]
  refine spec_bind (h.laws.base F.terms _ rfl) fun base hb => spec_bind (line_at k hk) ?_
  rintro _ rfl
  refine spec_bind (parts_on h.words h.laws F f.1 hd hy hl) fun x hx => ?_
  refine spec_bind (Pₘ := fun p => p.map (fun a => (a.1.val, a.2.val)) = (line v.P k.val).wire.bind fun a => shownOf v.P a.val) ?_ fun p ep => ?_
  · unfold answer.shown
    cases e : (line v.P k.val).wire with
    | none => exact (spec_ok _).2 rfl
    | some w =>
      have hw := (s5 w e).1
      have l : cache.shown.val.length = v.P.nodes.val.length := by simpa using congrArg List.length hc.1
      refine spec_mono (vec_get _ w (by omega)) fun o e => ?_
      have := congrArg (·[w.val]?) hc.1
      simpa [e, hw, l] using this
  rcases p with _ | ⟨m, p⟩
  · exact (spec_ok _).2 (Vals.rel (by unfold formOf; simpa [← ep] using hx))
  obtain ⟨w, ew, es⟩ := Option.bind_eq_some_iff.1 ep.symm
  obtain ⟨ring, count, -, k2, k3⟩ := given_facts F (shownOf_mem es)
  have g := s5 w ew
  have lp : p.val < u.store.publics.val.length := h.sees.2.2.2.1 ▸ k3.1
  have v2 := (h.sees.2.2.2.2 _ lp).resolve_right fun e => k3.2.2.2 e.1
  dsimp only at k2 k3
  rw [k3.2.1, k3.2.2.1, ← k2.2.1, ← k2.2.2, g.2.1, g.2.2] at v2
  simp only [uncurry_apply_pair]
  refine spec_bind (Batch.Proof.public_spec _ p lp) fun d e => spec_bind (e ▸ value_of h.laws F.terms hb (line_ring h hk hr) (.inl rfl) v2
    (h.facts.shown _ k3.1) (value_bits v2 f.2.1 h.facts.wires.1) hi) fun reply h1 => ?_
  generalize es' : core.option.Option.unwrap_or (line v.P k.val).slot 0#usize = s
  have es' : s.val = (line v.P k.val).slot.elim 0 (·.val) := es' ▸ unwrap_val _
  have := hx.1
  step as ⟨x1, e1⟩
  refine spec_bind (value_minus h.laws F.terms hb (zero _) h1) fun x3 h3 =>
    spec_bind (value_minus h.laws F.terms hb (e1 ▸ hx.2 s.val (by omega)) h3) fun x4 h4 => ?_
  step as ⟨x5, bk, _, hbk⟩
  subst hbk
  simp only [alloc.vec.Vec.set_val_eq]
  exact Vals.rel (hx.set (by simpa [formOf, ← es', ← ep] using h4) fun j n => by simp [formOf, ← es', Ne.symm n])

/-- The bytes r are the whole values y. -/
def Put (C : Dead R T) (r : alloc.vec.Vec U8) (y : List R) : Prop := bytes r.val = y.flatMap (C.put True) ∧ r.val.length ≤ 1312 * y.length
theorem put_new : Put C (alloc.vec.Vec.new U8) [] := ⟨rfl, le_rfl⟩
theorem Put.one {P : Plan} (L : Laws C P I) {r y} (h : Put C r y) (hl : y.length < 2 ^ 40) {c x} (hc : C.Is c x) : I.put c r ⦃ r' => Put C r' (y ++ [x]) ⦄ := by
  have := h.2
  refine spec_mono (L.put c r hc.1 (by omega)) fun r' ⟨e1, e2⟩ => ⟨by rw [e1, h.1, hc.2]; simp, ?_⟩
  have := size_le L True
  rw [← bytes_length, e1, List.length_append, e2, bytes_length, List.length_append, List.length_singleton]; omega
theorem Put.all {P : Plan} (L : Laws C P I) {r y} (h : Put C r y) (hl : y.length < 2 ^ 40) {c : Slice T} {x} (hc : C.Are c.val x) (hx : x.length < 2 ^ 40) :
    answer.put_all I c r ⦃ r' => Put C r' (y ++ x) ⦄ := by
  have := h.2
  refine spec_mono (put_all_spec L hc hx r (by omega)) fun r' ⟨e1, e2⟩ => ⟨by rw [e1, h.1, List.flatMap_append], ?_⟩
  have := Nat.mul_le_mul_left x.length (size_le L True)
  rw [e2, List.length_append]; omega
theorem flat_most {α β : Type} (l : List α) (f : α → List β) {n : ℕ} (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  rw [List.length_flatMap, mul_comm, ← List.length_map (f := fun a => (f a).length)]
  exact List.sum_le_card_nsmul _ _ (by simpa using h)
theorem head_at (h : Mine C I u v a o) {w : Wire} (hw : IsWire v.P w.val C.whole 1) (t : (v.x.points w.val).There) {β} {k : T → Result β} {post}
    (hk : ∀ c, C.Is c (Slots.head C.toField v.x w) → k c ⦃ post ⦄) : (do
      let d ← store.Store.point u.store w
      let s ← I.checkBigInst.WholeInst.of d
      let c ← Slice.index_usize s 0#usize
      k c) ⦃ post ⦄ :=
  spec_bind (Slots.whole_of h.laws.toLevels h.stored.1 hw t) fun _ hd => spec_bind hd fun _ hs => spec_bind (slice_is hs.1 _ (by simp [hs.2])) hk
theorem Mine.slots (h : Mine C I u v a o) : v.P.terms.slots.val ≤ 16 ∧ v.t.rows.val.length ≤ v.P.terms.slots.val ∧ v.t.gap.val.length ≤ 16 := by
  have := h.framed.slots_bounds.2
  have g := h.test.test.2.1.blinds
  rcases (g v.t.rows.val (by simp)).1 with e | e <;> rcases (g v.t.gap.val (by simp)).1 with e' | e' <;> simp [e, e', this]
/-- A loop that puts each blind of a list, and after it the values f of its slot. -/
theorem blinds_loop (h : Mine C I u v a o) (l : alloc.vec.Vec (Option Wire)) (hl : l.val ∈ [v.t.rows.val, v.t.gap.val]) (f : ℕ → List R)
    (more : Usize → alloc.vec.Vec U8 → Span → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8))) (hf : ∀ s, (f s).length ≤ 1)
    (hm : ∀ (s : Usize) r y it, s.val < l.val.length → Put C r y → y.length < 2 ^ 40 → more s r it ⦃ x => ∃ r', x = cont (it, r') ∧ Put C r' (y ++ f s.val) ⦄)
    {r y} (hr : Put C r y) (hy : y.length < 2 ^ 39) : loop (fun (it, r) => do
      let (e, it') ← nextOf it
      match e with
      | none => ok (done r)
      | some s =>
        let b ← l.index_usize s
        match b with
        | none => ok (cont (it', r))
        | some b =>
          let d ← store.Store.point u.store b
          let s1 ← I.checkBigInst.WholeInst.of d
          let t ← Slice.index_usize s1 0#usize
          let r1 ← I.put t r
          more s r1 it') (⟨0#usize, l.len⟩, r) ⦃ r' =>
      Put C r' (y ++ l.val.zipIdx.flatMap fun a => a.1.toList.flatMap fun b => Slots.head C.toField v.x b :: f a.2) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := h.slots
  have len : l.val.length ≤ 16 := by rcases List.mem_pair.1 hl with e | e <;> rw [e] <;> omega
  refine Batch.Proof.list_loop l.val _ (fun m r => Put C r (y ++ m.zipIdx.flatMap fun a => a.1.toList.flatMap fun b =>
    Slots.head C.toField v.x b :: f a.2)) _ _ r (by simp) (by simpa using hr) ?_ ?_
  · intro i it it' r hi e g _
    have le := flat_most (l.val.take i.val).zipIdx (fun a => a.1.toList.flatMap fun b => Slots.head C.toField v.x b :: f a.2) (n := 2) fun a _ => by
      cases a.1 <;> simp [hf]
    simp only [List.length_zipIdx, List.length_take] at le
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_get l i hi) fun c ec => ?_
    rw [List.zipIdx_append, List.flatMap_append, ← List.append_assoc, ← ec]
    rcases c with _ | c
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
    have m : some c ∈ l.val := ec ▸ List.getElem_mem hi
    refine head_at h ((h.test.test.2.1.blinds _ hl).2 c m) (h.kept.2.2.2 c (by rcases List.mem_pair.1 hl with e | e <;> simp [← e, m])) fun t ht => ?_
    refine spec_bind (g.one h.laws (by rw [List.length_append]; omega) ht) fun r1 g1 => ?_
    refine spec_mono (hm i r1 _ it' hi g1 (by simp only [List.length_append, List.length_singleton]; omega)) ?_
    rintro _ ⟨r', rfl, g2⟩
    exact ⟨_, rfl, by simpa [Nat.min_eq_left hi.le] using g2⟩
  · intro it it' r e g
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem start_spec (h : Mine C I u v a o) : answer.Own.start I a u.store v.t ⦃ r => bytes r.val = (onStart C v o).flatMap (C.put True) ⦄ := by
  obtain ⟨⟨-, vx, -, -, vr, vt⟩, vw, vg⟩ := h.own.values
  obtain ⟨sh, st, -⟩ := h.own.shape
  obtain ⟨s1, s2, s3⟩ := h.slots
  have L := h.laws
  have ht := h.test.test.2.1
  have ll := ht.lasts_le
  rw [cap_eq] at st
  unfold answer.Own.start
  refine spec_bind (put_new.one L (by simp) vw) fun r0 g0 => spec_bind (Slots.holds_of L.toLevels (.inl vt)) fun s hs => ?_
  refine spec_bind (g0.all L (by simp) hs (by omega)) fun r1 g1 => ?_
  refine spec_bind (Batch.Proof.list_loop v.t.lasts.val _ (fun m r => Put C r ([] ++ [o.word] ++ o.replay.terms ++ m.flatMap fun a =>
    [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind])) (fun r => Put C r ([] ++ [o.word] ++ o.replay.terms ++
    v.t.lasts.val.flatMap fun a => [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind])) _ r1 (by simp) (by simpa using g1) ?_ ?_)
    fun r2 g2 => ?_
  · intro i it it' r hi e g _
    have m := List.getElem_mem hi
    have k := ht.lasts.2.2.2 _ m
    have le := flat_most (v.t.lasts.val.take i.val) (fun a => [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind]) (n := 2) (by simp)
    simp only [List.length_take] at le
    simp only [answer.Own.start_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Slots.holds_of L.toLevels (.inl vx)) fun s hs => spec_bind (vec_get _ i hi) ?_
    rintro _ rfl
    refine spec_bind (slice_is hs _ (by rw [hs.length, sh _ (by simp)]; exact k.1)) fun t g1 => ?_
    refine spec_bind (g.one L (by simp only [List.length_append]; simp; omega) g1) fun r1 g2 => spec_bind (vec_get _ i hi) ?_
    rintro _ rfl
    refine head_at h k.2.2.1 (h.kept.2.2.1 _ m).2 fun t1 g3 => ?_
    refine spec_bind (g2.one L (by simp only [List.length_append]; simp; omega) g3) fun r2 g4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    rwa [List.append_assoc _ [_]] at g4
  · intro it it' r e g
    simp only [answer.Own.start_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  have l2 := flat_most v.t.lasts.val (fun a => [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind]) (n := 2) (by simp)
  refine spec_bind (blinds_loop h v.t.rows (by simp) (fun s => if v.t.levels.val = [] then [] else [o.replay.rows.getD s 0]) (fun s r it => do
      let b1 ← alloc.vec.Vec.is_empty Global v.t.levels
      if b1 then ok (cont (it, r)) else
        let s2 ← I.checkBigInst.WholeInst.of a.replay.rows
        let t1 ← Slice.index_usize s2 s
        let out2 ← I.put t1 r
        ok (cont (it, out2))) (fun s => by split <;> simp) ?_ g2 (by simp only [List.length_append]; simp; omega)) fun r3 g3 => ?_
  · intro s r y it hs g hy
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
    refine spec_bind (Slots.holds_of L.toLevels (.inl vr)) fun c hc => spec_bind (slice_is hc _ (by rw [hc.length, sh _ (by simp)]; omega)) fun t g1 => ?_
    exact spec_bind (g.one L hy g1) fun _ g2 => (spec_ok _).2 ⟨_, rfl, g2⟩
  have l3 := flat_most v.t.rows.val.zipIdx (fun a => a.1.toList.flatMap fun b => Slots.head C.toField v.x b ::
    if v.t.levels.val = [] then [] else [o.replay.rows.getD a.2 0]) (n := 2) fun a _ => by cases a.1 <;> simp; split <;> simp
  refine spec_mono (blinds_loop h v.t.gap (by simp) (fun s => [o.gap.getD s 0]) (fun s r it => do
      let t1 ← answer.or_zero I a.gap s
      let out2 ← I.put t1 r
      ok (cont (it, out2))) (by simp) ?_ g3 (by simp only [List.length_append] at l3 ⊢; simp at l3 ⊢; omega)) fun r g => g.1.trans (by simp [onStart])
  intro s r y it hs g hy
  refine spec_bind (Pₘ := fun t => C.Is t (o.gap.getD s.val 0)) ?_ fun t g1 => spec_bind (g.one L hy g1) fun _ g2 => (spec_ok _).2 ⟨_, rfl, g2⟩
  unfold answer.or_zero
  dsimp only
  split
  · exact slice_is vg s (by scalar_tac)
  · obtain ⟨z, hz, zero⟩ := L.whole.zero
    rw [hz, getD_past (by rw [← Are.length vg]; scalar_tac)]
    exact (spec_ok _).2 zero

theorem Mine.me_lt (h : Mine C I u v a o) : a.me.val < v.P.terms.n.val := by
  have m := (mem_members.1 h.own.names.2.1).2
  rw [h.own.names.1]
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.test.test.2.1.plan.2.1.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at m
  cases m
theorem factors_spec (h : Mine C I u v a o) : answer.Own.factors I a u v.t ⦃ r => C.Are r.val (factors C v o) ⦄ := by
  have pl : u.plan = v.P := h.sees.1
  have L := h.laws
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold answer.Own.factors
  rw [pl]
  refine spec_bind (at_slots_spec L h.framed.terms _ a.me h.test.test.2.1.plan.2.1 h.me_lt) fun r hr => ?_
  rw [h.own.names.1] at hr
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff, factors, lift, alloc.vec.Vec.deref_mut]
  split
  swap
  · simp only [mul_one]; exact (spec_ok _).2 hr
  have : Inhabited T := ⟨z⟩
  have len : r.val.length = v.P.terms.slots.val := by simpa using Are.length hr
  refine spec_bind (Proof.set_loop (·.val) _ (fun j c => C.Is c (C.weight v.P.terms (preparers v.P) o.me j *
    (v.t.rows.val.getD j none).elim 0 (Slots.head C.toField v.x))) (fun _ => True) _ _ r.slice (by simp) (by simp) trivial ?_ ?_)
    fun r' ⟨g1, _, g2, _⟩ => (spec_ok _).2 ?_
  · intro i it it' x _ hi e l _ eq
    have hi : i.val < r.val.length := (show i.val < r.slice.val.length by simpa using hi)
    have l : x.val.length = r.val.length := l
    simp only [answer.blind_loop.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec x i (by omega)) fun t et => ?_
    have ht : C.Is t (C.weight v.P.terms (preparers v.P) o.me i.val) := by
      have := Are.get hr hi
      rw [getD_range_map, if_pos (len ▸ hi), ← getElem!_pos r.val _ hi] at this
      exact et ▸ eq ▸ this
    refine spec_bind (Pₘ := fun c => C.Is c (C.weight v.P.terms (preparers v.P) o.me i.val *
      (v.t.rows.val.getD i.val none).elim 0 (Slots.head C.toField v.x))) ?_ fun c hc =>
      spec_bind (Slice.update_spec x i c (by show _ < x.val.length; omega)) fun y ey => (spec_ok _).2 ⟨y, c, rfl, by rw [ey, Slice.set_val_eq], hc, trivial⟩
    unfold answer.blinded
    refine spec_bind (Pₘ := fun b => b = v.t.rows.val.getD i.val none) ?_ fun c ec => ?_
    · split
      · next k => exact spec_mono (Slice.index_usize_spec _ i k) fun _ e => by rw [e, List.getD_eq_getElem _ _ (by simpa using k)]; simp
      · next k => rw [List.getD_eq_default _ _ (by simpa using k)]; exact (spec_ok _).2 rfl
    rw [← ec]
    rcases c with _ | c
    · simpa [hz, Field.Is, Is] using zero
    have m : some c ∈ v.t.rows.val := by
      rw [List.getD_eq_getElem?_getD] at ec
      cases k : v.t.rows.val[i.val]? <;> rw [k] at ec <;> cases ec
      exact List.mem_of_getElem? k
    exact head_at h ((h.test.test.2.1.blinds _ (by simp)).2 c m) (h.kept.2.2.2 c (by simp [m])) fun t1 g => L.whole.times' ht g
  · intro it it' x e
    simp only [answer.blind_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · have g1 : r'.val.length = v.P.terms.slots.val := g1.trans len
    have g (j) (hj : j < v.P.terms.slots.val) := g2 j (by simp) (by simpa using (show j < r.slice.val.length from hj.trans_eq len.symm))
    refine ⟨fun c m => ?_, Proof.map_of_get g1 fun j hj => (g j hj).2⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    exact getElem!_pos r'.val j hj ▸ (g j (g1 ▸ hj)).1

end Refine.SeedEngineFirm.Dispute
