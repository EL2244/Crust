import Refine.SeedEngineFirm.Proof.Dispute.Moves
/-! # The moves that put the next question or end the search -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O}

theorem kinds : asks.START.val = 0 ∧ asks.LEVELS.val = 1 ∧ asks.CUT.val = 2 ∧ asks.ROWS.val = 3 ∧ asks.ROW.val = 4 ∧ asks.PADS.val = 5 ∧
    asks.TIES.val = 6 ∧ asks.PAIR.val = 7 ∧ asks.CLAIM.val = 8 ∧ asks.LANE.val = 3 ∧ asks.PARTS.val = 81 := by
  unfold asks.START asks.LEVELS asks.CUT asks.ROWS asks.ROW asks.PADS asks.TIES asks.PAIR asks.CLAIM asks.LANE asks.PARTS; simp
theorem cut_move [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen)
    (n : Array Usize 3#usize) {k i j} (hn : nats n.val = [k, i, j]) {x : Slice T} {y} (hx : C.Are x.val y) (hy : ByRank v.P y) :
    walk.Walk.cut I J a u cache o n x ⦃ r a1 c1 => Moves C v (cut C v W k i j y) r a1 c1 ⦄ := by
  have L := h.laws
  have lx : x.val.length = y.length := Are.length hx
  have few := h.few
  have l32 := listed_le (preparers v.P)
  unfold walk.Walk.cut cut
  refine spec_bind (public_sum A h ha.1.1 hc ho n) ?_
  rintro ⟨r, p, c⟩ ⟨h1, h2, h3, h4⟩
  simp only [hn, List.getElem!_cons_zero, List.getElem!_cons_succ] at h1 h2
  have ha' := ha.known h3
  cases e : sumOf C v k i j with
  | none => rw [e] at h1; cases h1; exact (spec_ok _).2 (ha'.stuck h4)
  | some S =>
    have ok := h2 S e
    rw [e] at h1
    obtain ⟨s, rfl, hs⟩ : ∃ s, r = some s ∧ IsSum C s S := by cases h1; exact ⟨_, rfl, ‹_›⟩
    simp only [Option.elim_some]
    refine spec_bind (sum_len h.words L hs ok.1) fun len el => ?_
    unfold walk.Walk.cut_loop
    refine spec_bind (index_loop _ (fun q (z : alloc.vec.Vec T × U32) => C.Are z.1.val ((y.take q).map (· - S.constant)) ∧
      z.2.val = namesTo (preparers v.P) ((y.map (· - S.constant)).getD · 0 ≠ 0) q) (fun z => C.Are z.1.val (y.map (· - S.constant)) ∧
      z.2.val = names (preparers v.P) ((y.map (· - S.constant)).getD · 0 ≠ 0)) _ _ _ (by simp) ⟨are_nil, rfl⟩ ?_ ?_) ?_
    · rintro q it it' ⟨rest, bad⟩ hq e' ⟨g1, g2⟩
      have hq : q.val < y.length := by simpa [lx] using hq
      have lr : rest.val.length = q.val := by rw [Are.length g1]; simp; omega
      have hy' := hy
      unfold ByRank at hy'
      simp only [walk.Walk.cut_loop.body, e', bind_tc_ok, lift]
      refine spec_bind (slice_is hx q (by omega)) fun t ht => spec_bind (L.whole.minus' ht hs.2.2.2.1) fun t1 h1 => ?_
      step as ⟨r1, er⟩
      step as ⟨t2, e2⟩
      obtain rfl : t2 = t1 := by simp [e2, er, ← lr]
      refine spec_bind (L.is_zero _ h1.1) fun z hz => spec_bind (listed_at ha.all q (by omega)) fun j' ej => ?_
      refine spec_bind (mark (by omega) _ ?_ j' ej bad g2) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, hw⟩
      · rw [h1.2] at hz; simpa [List.getD_eq_getElem _ _ hq, hq] using not_congr hz
      · rw [er, List.take_succ_eq_append_getElem hq, List.map_append]
        exact Are.push g1 (by rwa [List.getD_eq_getElem _ _ hq] at h1)
    · rintro it it' ⟨rest, bad⟩ e' ⟨g1, g2⟩
      simp only [walk.Walk.cut_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lx] using g1, g2.trans (namesTo_all _ (by simp [lx, few, show y.length = _ from hy]))⟩
    rintro ⟨rest, bad⟩ ⟨g1, g2⟩
    dsimp only at g1 g2 ⊢
    split
    · next z =>
      rw [if_pos (List.eq_nil_of_length_eq_zero (by rw [← el, z]; rfl))]
      exact (spec_ok _).2 (ha'.stop h4 g2)
    next z =>
    have z : 0 < S.terms.length := by rw [← el]; scalar_tac
    rw [if_neg (List.ne_nil_of_length_pos z)]
    refine spec_bind (everyone_spec ha'.all) fun U eU => ?_
    obtain ⟨i0, i1, i2, en⟩ : ∃ i0 i1 i2, n.val = [i0, i1, i2] := List.length_eq_three.1 n.property
    obtain ⟨rfl, rfl, rfl⟩ : i0.val = k ∧ i1.val = i ∧ i2.val = j := by simpa [en, nats] using hn
    step as ⟨j0, e0⟩
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    refine spec_bind (put_spec ha' h4 U _ _ eU kinds.2.2.1 (l := [i0.val, i1.val, i2.val, 0, S.terms.length]) (y := .sum _) (by simp [e0, e1, e2, en, el, nats]) g1
      (ha'.ok (by simp) (Nat.and_self _) (.inl ⟨rfl, rfl, by simpa [ByRank] using hy, S, by simp [put, e], by simpa [put] using z, by simp [put]⟩))) ?_
    rintro ⟨r, a2⟩ hm
    exact (spec_ok _).2 hm
theorem rests_spec (h : On C I u b) {base} (hb : IsBase C b.P base) {ring} (hr : ring = C.whole ∨ C.narrow ring) {forms}
    {c : Slice (alloc.vec.Vec (sums.Value T))} {y} (hy : AreClaims C forms c.val y) (hl : y.length ≤ 32) (i : Usize) (hi : i.val < forms.length)
    (hf : forms.getD i.val True ↔ IsWhole ring) {less z} (hz : IsValue C (IsWhole ring) less z) :
    walk.rests I base ring c i less ⦃ r => List.Forall₂ (C.IsLane (deg b.P) ring) r.val ((column y i.val).map (· - z)) ⦄ := by
  have lc := hy.length_eq
  unfold walk.rests walk.rests_loop
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j d => C.IsLane (deg b.P) ring d (cell y j i.val - z)) (fun _ _ => True) _ _ _
    (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < c.val.length := by simpa using hj
    obtain ⟨l, -, hv⟩ := hy.at hj
    simp only [walk.rests_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    subst eq
    step as ⟨w, ew⟩
    refine spec_bind (value_minus h.laws h.valid hb (propext hf ▸ ew ▸ hv _ _) hz) fun d hd => spec_bind (value_data h.laws h.valid hb hr hd) fun e he => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, he⟩
  · intro it it' out e
    simp [walk.rests_loop.body, e]
  rintro r ⟨-, l, e, hl⟩
  rw [e, column_eq, List.map_map, List.forall₂_map_right_iff, ← lc]
  simpa [List.range_eq_range'] using hl
theorem value_zero (h : On C I u b) (w : Prop) : sums.Value.Insts.CoreDefaultDefault.default
    I.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst ⦃ r => IsValue C w r 0 ⦄ := by
  obtain ⟨z, hz, zero⟩ := h.laws.whole.zero
  have := h.laws.shape.2.1
  unfold sums.Value.Insts.CoreDefaultDefault.default
  simp only [hz, bind_tc_ok]
  simp only [core.default.DefaultArray.default, bind_tc_ok]
  refine (spec_ok _).2 ⟨zero, ?_⟩
  generalize es : Array.repeat 8#usize (_ : U64) = s
  have : nats s.val = List.replicate 8 0 := by simp [← es, nats]; rfl
  split
  exacts [this, ⟨_, h.laws.zero.1, by rw [this, ← List.replicate_add]; congr 1; omega⟩]
theorem ring_of (h : On C I u b) {w} (hw : w < b.P.nodes.val.length) (hr : classOf (node b.P w).ring = C.cls) :
    (node b.P w).ring = C.whole ∨ C.narrow (node b.P w).ring := by
  have := h.laws.classes _ (h.facts.wires.2.2.2 (node b.P w) (by rw [node, getElem!_pos b.P.nodes.val _ hw]; exact List.getElem_mem _)) hr
  exact (Classical.em _).imp this.1 this.2
theorem descend_move [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen)
    (k : Read) (hk : Named C v.toSeen (atOf k)) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {y} (hy : AreClaims C forms c.val y) (hr : ByRank v.P y)
    (i : Usize) (hi : i.val < forms.length) (hf : forms.getD i.val True ↔ WholeAt v.P (atOf k)) :
    walk.Walk.descend I J a u cache o k (c, i) ⦃ r a1 c1 => Moves C v (descend C v W (atOf k) (column y i.val)) r a1 c1 ⦄ := by
  have L := h.laws
  have l32 : y.length ≤ 32 := hr ▸ members_le _
  have stop : ∀ {row d x ring ys}, rowOf row = x → List.Forall₂ (C.IsLane (deg v.P) ring) d.val ys → walk.Walk.accounts I a row d ⦃ r a' =>
      Moves C v (Dispute.stop W (.accounts x ring ys)) r a' cache ⦄ := fun e f =>
    (spec_ok _).2 ⟨⟨e, f⟩, ⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, ha.1.2.2.2.2.1, ha.1.2.2.2.2.2.1, trivial⟩, ha.2, hc⟩
  unfold walk.Walk.descend
  simp only [L.rings.1, L.rings.2, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind h.base' fun base hb => ?_
  cases k with
  | Carried n =>
    have ns : C.narrow C.small := small_narrow L
    refine spec_bind (value_zero h.toOn (IsWhole C.small)) fun z hz => ?_
    refine spec_bind (rests_spec h.toOn hb (.inr ns) hy l32 i hi (hf.trans ⟨False.elim, (L.narrow _ ns).1⟩) hz) fun d hd => ?_
    exact spec_bind (stop rfl (by simpa using hd)) fun ⟨_, _⟩ hm => (spec_ok _).2 hm
  | Lane w lane =>
    obtain ⟨k1, k2, k3⟩ := hk
    have rg := ring_of h.toOn k1 k3
    have lc : cache.shown.val.length = v.P.nodes.val.length := by simpa using congrArg List.length hc.1
    unfold walk.basic_row
    simp only [L.rings.1, bind_tc_ok, bind_assoc, h.plan, atOf, descend]
    refine spec_bind (node_at w k1) ?_
    rintro _ rfl
    refine spec_bind (h.plan ▸ h.base') fun base' hb' => ?_
    step as ⟨s, es⟩
    have es : s.map (fun a => (a.1.val, a.2.val)) = shownOf v.P w.val := by
      have := congrArg (·[w.val]?) hc.1
      simpa [es, List.getElem?_eq_getElem (lc ▸ k1), k1] using this
    cases s with
    | none =>
      simp only [← es, Option.map_none, bind_assoc]
      refine spec_bind (basic_spec h.framed w k1) fun bs hbs => ?_
      split
      · next t =>
        simp only [if_pos (hbs.1 t), bind_assoc, bind_tc_ok]
        refine spec_bind (value_zero h.toOn (IsWhole (node v.P w.val).ring)) fun z hz => spec_bind (rests_spec h.toOn hb rg hy l32 i hi hf hz) fun d hd => ?_
        exact spec_bind (stop rfl (by simpa using hd)) fun ⟨_, _⟩ hm => (spec_ok _).2 hm
      · next t =>
        simp only [if_neg (mt hbs.2 t), bind_tc_ok]
        exact spec_bind (column_spec hy i hi) fun q hq => cut_move A h ha hc ho _ (by simp [nats, kinds.2.2.2.2.2.2.2.2.2.1])
          (x := q.deref) (by simpa using hq) (by simpa [ByRank, column_length] using hr)
    | some m =>
      obtain ⟨mask, p⟩ := m
      obtain ⟨ring, count, -, w2, w3⟩ := given_facts h.framed (shownOf_mem es.symm)
      have sh := h.sees.2.2.2
      simp only [← es, Option.map_some, bind_assoc, uncurry_apply_pair]
      refine spec_bind (public_spec u.store p (sh.1 ▸ w3.1)) fun d ed => ?_
      have hd := sh.at w3.1 w3.2.2.2
      rw [getElem!_pos u.store.publics.val _ (sh.1 ▸ w3.1), ← ed, w3.2.1, w3.2.2.1, ← w2.2.1, ← w2.2.2] at hd
      refine spec_bind (value_of L h.valid hb' rg (.inl rfl) hd (h.facts.shown _ w3.1) (value_bits hd (h.facts.wires.2.2.2 _ (by
        rw [node, getElem!_pos v.P.nodes.val _ k1]; exact List.getElem_mem _)) h.facts.wires.1) k2) fun z hz => ?_
      simp only [bind_tc_ok]
      exact spec_bind (rests_spec h.toOn hb rg hy l32 i hi hf hz) fun d hd => spec_bind (stop rfl hd) fun ⟨_, _⟩ hm => (spec_ok _).2 hm
theorem rows_mem {k : ℕ} (hk : k < (rows v).length) : (rows v)[k]!.1 < (Slots.order v.t).length ∧
    (rows v)[k]!.2 < (line v.P (Slots.order v.t)[(rows v)[k]!.1]!).count.val := by
  have m : (rows v)[k]! ∈ rows v := by rw [getElem!_pos (rows v) k hk]; exact List.getElem_mem hk
  generalize (rows v)[k]! = a at m
  obtain ⟨⟨i, j⟩, mi, m⟩ := List.mem_flatMap.1 m
  obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m
  obtain ⟨h1, h2⟩ := List.mem_zipIdx' mi
  exact ⟨h1, by rw [getElem!_pos (Slots.order v.t) _ h1, ← h2]; simpa using ml⟩
theorem rows_move (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (x z : Usize) (hx : x.val < z.val) (hz : z.val ≤ (rows v).length)
    {c : alloc.vec.Vec T} {y} (hy : C.Are c.val y) (hr : ByRank v.P y) :
    walk.Walk.rows I a x z c ⦃ r a' => Moves C v (onRows v W x.val z.val y) r a' cache ⦄ := by
  unfold walk.Walk.rows onRows
  refine spec_bind (total_spec h.laws (x := c.deref) (by simpa using hy)) fun t ht => spec_bind (h.laws.is_zero _ ht.1) fun e he => ?_
  rw [ht.2] at he
  split
  · next k => rw [if_pos (he.1 k)]; exact (spec_ok _).2 (ha.stuck hc)
  next k =>
  rw [if_neg (mt he.2 k)]
  step as ⟨i, ei⟩
  split
  · next g =>
    rw [if_pos (by scalar_tac)]
    exact spec_bind (everyone_spec ha.all) fun U eU => put_spec ha hc U _ _ eU kinds.2.2.2.1 (by simp [nats]) hy
      (ha.ok (by simp) (Nat.and_self _) (.inr (.inl ⟨rfl, rfl, hr, by simpa [put] using hx, by simpa [put] using hz⟩)))
  next g =>
  rw [if_neg (by scalar_tac)]
  obtain ⟨m1, m2⟩ := rows_mem (v := v) (k := x.val) (by omega)
  refine spec_bind (rows_find h ha.1.1 x (by omega)) ?_
  rintro ⟨p, lane⟩ e
  rw [← show (p.val, lane.val) = _ from e] at m1 m2 ⊢
  have el : nats a.public.rows.lines.val = Slots.order v.t := ha.1.1.2.1
  have ll : a.public.rows.lines.val.length = (Slots.order v.t).length := by rw [← el]; simp
  refine spec_bind (everyone_spec ha.all) fun U eU => ?_
  step as ⟨q, eq⟩
  have eq : q.val = (Slots.order v.t)[p.val]! := by rw [getElem!_pos (Slots.order v.t) _ m1]; simp [eq, ← el, nats]
  exact put_spec ha hc U _ _ eU kinds.2.2.2.2.1 (by simp [nats, eq]) hy (ha.ok (by simp) (Nat.and_self _)
    ⟨rfl, hr, by simp [put, List.getElem?_eq_getElem m1], by simpa [put] using m2⟩)
theorem pads_move (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (p i : Usize) (hp : p.val < v.P.steps.val.length)
    (hi : i.val < (step v.P p.val).count.val) (hr : classOf (step v.P p.val).ring = C.cls) {c : alloc.vec.Vec (sums.Value T)} {y}
    (hy : List.Forall₂ (IsValue C (IsWhole (step v.P p.val).ring)) c.val y) (hl : ByRank v.P y) :
    walk.Walk.pads I a v.P p i c ⦃ r a' => Moves C v (toPads v W p.val i.val y) r a' cache ⦄ := by
  unfold walk.Walk.pads toPads
  refine spec_bind (step_at p hp) ?_
  rintro _ rfl
  exact put_spec ha hc _ _ _ rfl kinds.2.2.2.2.2.1 (by simp [nats]) (by simpa [nats, IsWait] using hy) (ha.ok (by simp)
    (h.framed.steps _ hp).2.2.2.2.2.2.1 ⟨hl, by simpa [put] using hp, by simp [put], by simpa [put] using hi, by simpa [put] using hr⟩)
theorem quarrel_move (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (n : Array Usize 3#usize) {p i B}
    (en : nats n.val = [p, i, B]) (hn : ∀ k ∈ n.val, k.val < 2 ^ 32) (two : U32) (h2 : (members two.val).card = 2 ∧ two.val &&& preparers v.P = two.val)
    (x y : alloc.vec.Vec U8) (hx : x.val.length < 2 ^ 56 ∧ y.val.length < 2 ^ 56) : walk.Walk.quarrel I a u n two (x, y) ⦃ r a' =>
      Moves C v (toKey v W p i B two.val (bytes x.val) (bytes y.val)) r a' cache ⦄ := by
  obtain ⟨i0, i1, i2, e⟩ : ∃ i0 i1 i2, n.val = [i0, i1, i2] := List.length_eq_three.1 n.property
  obtain ⟨rfl, rfl, rfl⟩ : i0.val = p ∧ i1.val = i ∧ i2.val = B := by simpa [e, nats] using en
  have b2 := hn i2 (by simp [e])
  unfold walk.Walk.quarrel toKey
  step as ⟨j, ej⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (quarrel_spec h.words h.sees h.facts _ n hn) fun r hr => ?_
  have : (UScalar.cast .U32 j).val = i2.val := by rw [UScalar.cast_val_eq, ej]; simp [e]; omega
  rw [show nats (Array.make 1#usize [UScalar.cast .U32 j]).to_slice.val = [i2.val] by simp [nats, this], en] at hr
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hr
  rw [← hr]
  cases r with
  | none => exact (spec_ok _).2 (ha.stuck hc)
  | some q =>
    have bd : Bounded (siteIn q) := by
      have := hr.symm
      unfold quarrel at this
      split at this
      · next pd =>
        obtain ⟨c, ec, e'⟩ := Option.bind_eq_some_iff.1 this
        exact Option.some.inj (Option.ite_none_right_eq_some.1 e').2 ▸ h.facts.sites _ _ _ pd c ec
      · cases this
    step as ⟨j0, e0⟩
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    exact put_spec ha hc two _ _ rfl kinds.2.2.2.2.2.2.2.2.1 (by simp [e0, e1, e2, e, nats]) ⟨rfl, rfl, rfl⟩
      (ha.ok (by simp) h2.2 ⟨h2.1, bd, by simpa [bytes] using hx.1, by simpa [bytes] using hx.2⟩)
theorem agree_spec {P base} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) {x y p q} (hx : Near C x p) (hy : Near C y q) (n : Usize)
    (hn : n.val ≤ 22) : walk.agree base x y n ⦃ r => (r = true ↔ C.Agree n.val p q) ⦄ := by
  have S := L.smalls hP _ hb
  unfold walk.agree
  refine spec_bind (S.sub _ _ _ _ hx hy) fun d hd => spec_bind (S.agree _ _ n hd hn) fun e he => ?_
  refine spec_mono (array_eq_spec e _) fun r hr => hr.trans (Iff.trans ?_ (he.trans (by simp [Dead.Agree])))
  exact ⟨fun k => by simp [k, nats], fun k => Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (by simpa [nats] using k))⟩
theorem walk_new (h : OnTest C I u v) (hc : IsCache cache v.toSeen) (k : Usize) (hk : k.val = v.test) :
    walk.Walk.new I u k ⦃ a r => Moves C v (begin C v) r a cache ⦄ := by
  have few := h.few
  have l32 := listed_le (preparers v.P)
  unfold walk.Walk.new walk.Walk.new_loop
  simp only [h.plan]
  refine spec_bind (members_spec _) fun all ea => ?_
  have la : all.val.length = (listed (preparers v.P)).length := by rw [← show nats all.val = listed (preparers v.P) from ea]; simp
  refine spec_bind (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j (d : alloc.vec.Vec T) => C.Are d.val ((List.range v.P.terms.slots.val).map
    (C.weight v.P.terms (preparers v.P) (listed (preparers v.P))[j]!))) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < (listed (preparers v.P)).length := by simpa [la] using hj
    simp only [walk.Walk.new_loop.body, e, bind_tc_ok]
    refine spec_bind (listed_at ea j hj) fun i ei => ?_
    refine spec_bind (at_slots_spec h.laws h.valid _ i h.staffed.2.2.2.1 (ei ▸ h.member (List.getElem_mem hj))) fun d hd => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, by rw [getElem!_pos (listed (preparers v.P)) _ hj]; exact ei ▸ hd⟩
  · intro it it' out e
    simp [walk.Walk.new_loop.body, e]
  rintro f ⟨-, l, e, hl⟩
  refine spec_bind (public_new h k hk) fun p hp => spec_bind (curve_new h.laws h.valid h.staffed) fun c hc' => ?_
  refine spec_bind (Pₘ := fun _ => True) (by unfold firm.rule.FIT_ALL; step*) fun _ _ => ?_
  step as ⟨off, eo⟩
  simp only [eo, Bool.false_eq_true, if_false, bind_tc_ok]
  have eq : askOf ⟨asks.START, k, Array.repeat 5#usize 0#usize⟩ = ⟨0, v.test, [] ++ .replicate 5 0⟩ := by simp [askOf, kinds.1, hk, nats]
  refine spec_bind (encode_spec _) fun r hr => (spec_ok _).2 ⟨⟨rfl, hr.trans (congrArg _ eq)⟩, ⟨hp, hc', ea, ?_, eq, rfl, trivial⟩,
    ⟨⟨by simp [begin, put, ByRank, few], by simp [begin, put]⟩, ⟨rfl, rfl, Nat.and_self _⟩, rfl⟩, hc⟩
  simp only [AllAre, begin, put, e, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.2 ⟨by simpa [la] using hl.length_eq, fun j h1 h2 => ?_⟩
  have := (List.forall₂_iff_get.1 hl).2 j (by simpa using h1) (by simpa [la] using h2)
  simp only [List.get_eq_getElem, List.getElem_range', one_mul] at this
  rw [show (0#usize).val + j = j by simp, getElem!_pos (listed (preparers v.P)) j h2] at this
  simpa using this

/-- What a step of the coordinator starts from. -/
structure Turn (C : Dead R T) (I : field.Whole T) (d : walk.Desk) (v : View R) (a : walk.Walk T) (W : Walk R) (cache : sums.Cache)
    (x : Slice (Option (alloc.vec.Vec U8))) (y : List Bytes) : Prop extends OnTest C I d.v v where
  idle : Idle C a v W
  ok : Walk.Ok C v W
  cache : IsCache cache v.toSeen
  answers : Answered x y ∧ y.length = (members W.asked).card
  log : Full v.P ⟨d.log⟩

end Refine.SeedEngineFirm.Dispute
