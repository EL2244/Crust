import Refine.GyreHelpedBatch.Proof.EngineEcho
/-! # The shows of a fold -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem sched_facts {S : List ℕ} {f fuel len : ℕ} (h : S.drop f = scheduleTo (fuel + 1) len) (hf : len ≤ 16 ^ (fuel + 1)) :
    f < S.length ∧ S[f]? = some (chunksOf len) ∧ (f + 1 = S.length ↔ ¬ 16 < len) ∧
    (16 < len → 1 ≤ fuel ∧ S.drop (f + 1) = scheduleTo fuel ((len + 15) / 16) ∧ (len + 15) / 16 ≤ 16 ^ fuel ∧
      keptBy (scheduleTo (fuel + 1) len) = shownOf len + keptBy (scheduleTo fuel ((len + 15) / 16)) ∧
      (scheduleTo (fuel + 1) len).length = (scheduleTo fuel ((len + 15) / 16)).length + 1 ∧ 1 ≤ (scheduleTo fuel ((len + 15) / 16)).length) ∧
    (¬ 16 < len → keptBy (scheduleTo (fuel + 1) len) = shownOf len ∧ (scheduleTo (fuel + 1) len).length = 1) := by
  have hl := congrArg List.length h
  have h0 : S[f]? = (scheduleTo (fuel + 1) len)[0]? := by rw [← h, List.getElem?_drop]; rfl
  rw [List.length_drop] at hl
  by_cases c : 16 < len
  · obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by rcases fuel with _ | n <;> omega⟩
    have ne := List.length_pos_iff.2 (schedule_ne n ((len + 15) / 16))
    rw [schedule_open c] at h hl h0 ⊢
    simp only [List.length_cons] at hl
    refine ⟨by omega, by simp [h0, chunksOf, c], by omega, fun _ => ⟨by omega, ?_, ?_, ?_, rfl, ne⟩, fun h => absurd c h⟩
    · rw [← List.drop_drop, h]; rfl
    · rw [pow_succ] at hf; omega
    · rw [keptBy_cons (schedule_ne _ _)]; simp [shownOf, chunksOf, loOf, c]
  · rw [schedule_last c] at h hl h0 ⊢
    simp only [List.length_singleton] at hl
    exact ⟨by omega, by simp [h0, chunksOf, c], by omega, fun h => absurd h c, fun _ => ⟨by simp [keptBy, shownOf, chunksOf, loOf, c], rfl⟩⟩
theorem shownOf_le (len : ℕ) : shownOf len ≤ 32 := by have := chunks_range len; unfold shownOf; omega
theorem inners_congr {K lo len : ℕ} {u v : ℕ → Ext Fq} {a b a' b' : Ext Fq} (ha : lo = 0 → a = a') (hb : lo = 0 → b = b') :
    inners K lo len (((List.range len).map u).getD · 0) (((List.range len).map v).getD · 0) a b = inners K lo len u v a' b' := by
  unfold inners
  refine List.map_congr_left fun c _ => Finset.sum_congr rfl fun p _ => ?_
  rw [atNode_congr (fun i hi => getD_range u hi) ha, atNode_congr (fun i hi => getD_range v hi) hb]
theorem atCoin_congr {K lo len : ℕ} {u : ℕ → Ext Fq} {a r : Ext Fq} :
    atCoin K lo len (((List.range len).map u).getD · 0) a r = (List.range (entries K lo len)).map (atNode K lo len u a r) :=
  List.map_congr_left fun _ _ => atNode_congr (fun _ hi => getD_range u hi) (fun _ => rfl) _ _
theorem mapIdx_value {V : List (Show Fq)} {n j : ℕ} {F cv : ℕ → Fq} (h : V.map Show.value = (List.range n).map F) :
    (V.mapIdx fun i s => s.value - cv (j + i)) = (List.range n).map fun t => F t - cv (j + t) := by
  have hl : V.length = n := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have := congrArg (·[i]?) h
  simp only [List.length_mapIdx] at h1
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_range (hl ▸ h1), Option.map_some, Option.some.injEq] at this
  simp [this]
theorem read_range (τ : ℕ → Fq) (i n k : ℕ) (h : k + 16 ≤ n) :
    Ext.read (((List.range n).map fun t => τ (i + t)).getD · 0) k = Ext.read τ (i + k) := by
  funext c
  have := c.2
  simp only [Ext.read]
  rw [getD_range _ (by omega), add_assoc]

variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
variable {τ τ' cv : ℕ → Fq} {l : List (Show Fq × Fq)} {a : α} {c : Claim}
theorem Holding.room (h : Holding x g.κ l c) : c.start + 16 * shownOf c.len + coinShares g.κ + 16 ≤ (second g.κ l).random ∧
    c.j + 16 * shownOf c.len ≤ (second g.κ l).cover ∧ c.f < 8 ∧
    (¬ 16 < c.len → c.start + 16 * shownOf c.len + coinShares g.κ + 16 = (second g.κ l).random) := by
  obtain ⟨f1, -, -, f4, f5⟩ := sched_facts h.sched h.fuel
  have := (schedule_most 8 (pairsOf l)).1
  have r := h.random; have s := h.cover
  unfold Claim.start
  by_cases k : 16 < c.len
  · obtain ⟨-, -, -, g1, g2, g3⟩ := f4 k
    rw [g1, g2, Nat.succ_mul] at r; rw [g1] at s
    simp only [k, if_true, not_true, false_imp_iff, and_true]; omega
  · obtain ⟨g1, g2⟩ := f5 k
    rw [g1, g2] at r; rw [g1] at s
    simp only [k, if_false]; omega
/-- The fold that the helper builds. -/
theorem fold_of (hC : Checks) (hk : Ended Y x l a) (hh : Holding x g.κ l c) (f : Usize) (hf : f.val = c.f)
    {β : Type} (k : Usize → check.Fold → Result β) (post : β → Prop)
    (h : ∀ i F, i.val = f.val + 1 → (i = x.plan.len ↔ ¬ 16 < c.len) → IsFold (chunksOf c.len) (loOf c.len) c.len F → k i F ⦃ post ⦄) :
    (do
      let i ← f + 1#usize
      let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) x.plan f
      let i3 ← engine.Helper.length I x f
      let F ← check.Fold.new i2 i3 (decide (i = x.plan.len))
      k i F) ⦃ post ⦄ := by
  obtain ⟨f1, f2, f3, -⟩ := sched_facts hh.sched hh.fuel
  obtain ⟨k1, k2, k3⟩ := chunks_range c.len
  have := Wide.max
  have f8 := hh.room.2.2.1
  have lp : x.plan.val.length = (scheduleTo 8 (pairsOf l)).length := by simpa [nats] using congrArg List.length hk.plan
  step as ⟨i, hi⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = chunksOf c.len := by
    rw [← hk.plan, ← hf] at f2
    simpa [nats, h2, List.getElem?_eq_getElem (show f.val < x.plan.val.length by omega)] using f2
  have hl : engine.Helper.length I x f ⦃ n => n.val = c.len ⦄ := by
    unfold engine.Helper.length
    split
    · have := hk.shows; have := hk.pairs
      rw [hh.first (by rw [← hf]; scalar_tac)]
      exact ((hC ‹_›).2.1.2 _ _ hk.log (by omega) (by omega)).1
    · rw [WP.spec_ok]
      simpa using (hh.vecs fun e => ‹¬ _› (by have := e.1; scalar_tac)).1.length
  step with hl as ⟨i3, h3⟩
  have e : i = x.plan.len ↔ ¬ 16 < c.len := by rw [← f3, ← lp, ← hf]; scalar_tac
  step with ((hC ‹_›).2.2.1 _ (loOf c.len) _).1 i2 i3 (decide (i = x.plan.len)) e2 h3 k1 k2 hh.len
    (by unfold loOf; by_cases k : 16 < c.len <;> simp [e, k]) as ⟨F, hF⟩
  exact h i F hi e hF

theorem fold_shows_spec (hC : Checks) (hk : Checking O w Y x y τ τ' cv l a) (hh' : Holding x g.κ l c) (hz : Coins x.chunk.val [0, 0])
    (hi : x.at_random.val = c.i) (hj : x.at_cover.val = c.j) (hu : coversUsed y.view = c.j) (he : echoesIn y.view = 2 + c.f)
    (hnode : y.node O w = c.plan w.pub τ' (w.last τ τ' a)) (f : Usize) (hf : f.val = c.f) :
    x.fold_shows I f ⦃ r x' => Agrees O w I Y x' r (y.speak O w) ⦄ := by
  obtain ⟨V, eV, hV⟩ := c.plan_eq w.pub τ' (w.last τ τ' a)
  obtain ⟨r1, r2, r3, -⟩ := hh'.room
  obtain ⟨k1, k2, k3⟩ := chunks_range c.len
  obtain ⟨b1, b2⟩ := checkCounts_le hk.core.valid.bounds.1 (pairsOf l)
  replace b1 : (second g.κ l).random ≤ 2 ^ 13 := b1
  replace b2 : (second g.κ l).cover ≤ 2 ^ 13 := b2
  have := Wide.max
  have := shownOf_le c.len
  rw [Helper.speak, hnode, eV]
  unfold engine.Helper.fold_shows
  refine fold_of hC hk.toEnded hh' f hf _ _ fun i F _ e hF => ?_
  have hFo := ((hC ‹_›).2.2.1 _ _ _).2 F hF _ _ coin_zero
  split
  · have k := e.1 ‹_›
    have st : c.start = c.i + 32 := if_neg k
    refine WP.spec_bind (take_randoms_spec I x 32#usize hk.randoms (by rw [hi]; show c.i + 32 ≤ _; omega) (by omega)) ?_
    rintro ⟨_, _⟩ ⟨m, i', rfl, hm, hi', rfl⟩
    replace hi' : i'.val = c.start := by rw [hi', hi, st]; rfl
    simp only [uncurry, branch_Ok, bind_tc_ok]
    step with coin_at m.deref 0#usize (by rw [deref_val]; exact hm) (by simp) as ⟨e0, h0⟩
    step with coin_at m.deref 16#usize (by rw [deref_val]; exact hm) (by simp) as ⟨e1, h1⟩
    rw [read_range _ _ _ _ (by simp), hi] at h0 h1
    replace h0 : IsCoin e0 (c.a τ') := by rw [Claim.a, if_neg k]; exact h0
    replace h1 : IsCoin e1 (c.b τ') := by rw [Claim.b, if_neg k]; exact h1
    have hch : Coins (Array.make 2#usize [e0, e1]).val [c.a τ', c.b τ'] := by
      rw [made]; exact .cons h0 (.cons h1 .nil)
    obtain ⟨hu', hv'⟩ := hh'.vecs fun e => k e.2
    simp only [wipe32, bind_tc_ok, ite_self]
    step as ⟨e2, h2⟩
    step as ⟨e3, h3⟩
    obtain rfl : e2 = e0 := by simpa [made] using h2
    obtain rfl : e3 = e1 := by simpa [made] using h3
    step with (hFo.2.2.2 x.u.deref _ e2 _ (by rw [deref_val]; exact hu') (by simp) h0).2 x.v.deref _ e3 _
      (by rw [deref_val]; exact hv') (by simp) h1 as ⟨h, hh⟩
    rw [inners_congr (fun _ => rfl) (fun _ => rfl)] at hh
    have lh : h.val.length = shownOf c.len := by rw [hh.length, inners, List.length_map, shownNodes_count k1 k3]; rfl
    have lH : (inners (chunksOf c.len) (loOf c.len) c.len c.u c.v (c.a τ') (c.b τ')).length = shownOf c.len := by rw [← hh.length, lh]
    have lh' : h.len.val = shownOf c.len := by simpa using lh
    have lr := hk.randoms.length; have lc := hk.covers.length
    simp only [List.length_map, List.length_range] at lr lc
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    step as ⟨i13, h13⟩
    simp only [wipe32, wipeCoins, bind_tc_ok]
    step as ⟨i15, h15⟩
    refine WP.spec_bind (fold_shows_loop0_spec I { x with at_random := i' } (Array.make 2#usize [e2, e3]) _ h _ h.len hk.randoms hk.covers hh (by simp [lh, lH])
      (by simp only [lH]; omega) (by simp only [lH]; omega) (by omega) (by omega) rfl rfl) ?_
    rintro _ ⟨ar, ac, hm, vals, rfl, e1, e2, e3, e4⟩
    simp only [lH] at e1 e2 e3 e4
    simp only [uncurry, Std.lift, bind_tc_ok]
    step with shown_spec vals.deref (by rw [deref_val]; exact e4) (by simp [GyreHelped.Small]; omega) as ⟨rep, hrep⟩
    refine ⟨_, rfl, ?_, ⟨τ, τ', cv, l, a, c, ⟨{ hk with core := { hk.core with }, named := { hk.named with } }, { hh' with }, hch,
      by simp only; omega⟩, ?_, he, hu, by simp only; omega, ?_, hnode⟩, by simp⟩
    · rw [mapIdx_value hV, hk.takes, hk.held, hu]
      simpa only [hi', hj] using hrep
    · simp only [UScalar.cast_val_eq, hf]; exact Nat.mod_eq_of_lt (by simp; omega)
    · simpa only [hi'] using e3
  · have k : 16 < c.len := not_not.1 fun k => ‹¬ _› (e.2 k)
    have st : c.start = c.i := if_pos k
    have hi' : x.at_random.val = c.start := by rw [hi, st]
    have hch : Coins x.chunk.val [c.a τ', c.b τ'] := by rw [Claim.a, Claim.b, if_pos k, if_pos k]; exact hz
    have prods : (if f = 0#usize then check.first_products F x.log x.gamma else do
        let e ← Array.index_usize x.chunk 0#usize
        let e1 ← Array.index_usize x.chunk 1#usize
        check.products extension.Ext16.Insts.Gyre_helpedCheckEntry extension.Ext16.Insts.Gyre_helpedCheckEntry F x.u.deref x.v.deref (e, e1))
        ⦃ h => Coins h.val (inners (chunksOf c.len) (loOf c.len) c.len c.u c.v (c.a τ') (c.b τ')) ⦄ := by
      split
      · have f0 : c.f = 0 := by rw [← hf]; scalar_tac
        obtain ⟨γ, g1, g2, g3⟩ := hh'.read f0 k
        have lo : loOf c.len = 1 := if_pos k
        rw [g2, g3, Claim.a, Claim.b, if_pos k, if_pos k, lo]
        rw [lo] at hF
        generalize chunksOf c.len = K at hF ⊢
        rw [hh'.first f0] at hF ⊢
        exact ((((hC ‹_›).2.2.2 _ _ hk.log hk.shows hk.pairs _ _ g1).2.2 _ F hF).1)
      · obtain ⟨hu', hv'⟩ := hh'.vecs fun e => ‹¬ _› (by have := e.1; scalar_tac)
        step as ⟨e2, h2⟩
        step as ⟨e3, h3⟩
        have h0 : IsCoin e2 (c.a τ') := by have := hch.getD (i := 0) (by simp); rwa [getElem!_pos x.chunk.val _ (by simp), ← h2] at this
        have h1 : IsCoin e3 (c.b τ') := by have := hch.getD (i := 1) (by simp); rwa [getElem!_pos x.chunk.val _ (by simp), ← h3] at this
        refine WP.spec_mono ((hFo.2.2.2 x.u.deref _ e2 _ (by rw [deref_val]; exact hu') (by simp) h0).2 x.v.deref _ e3 _
          (by rw [deref_val]; exact hv') (by simp) h1) fun h hh => ?_
        rwa [inners_congr (fun _ => rfl) (fun _ => rfl)] at hh
    step with prods as ⟨h, hh⟩
    have lh : h.val.length = shownOf c.len := by rw [hh.length, inners, List.length_map, shownNodes_count k1 k3]; rfl
    have lH : (inners (chunksOf c.len) (loOf c.len) c.len c.u c.v (c.a τ') (c.b τ')).length = shownOf c.len := by rw [← hh.length, lh]
    have lh' : h.len.val = shownOf c.len := by simpa using lh
    have lr := hk.randoms.length; have lc := hk.covers.length
    simp only [List.length_map, List.length_range] at lr lc
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    step as ⟨i13, h13⟩
    simp only [wipe32, wipeCoins, bind_tc_ok]
    step as ⟨i15, h15⟩
    refine WP.spec_bind (fold_shows_loop1_spec I x x.chunk _ h _ h.len hk.randoms hk.covers hh (by simp [lh, lH])
      (by simp only [lH]; omega) (by simp only [lH]; omega) (by omega) (by omega) rfl rfl) ?_
    rintro _ ⟨ar, ac, hm, vals, rfl, e1, e2, e3, e4⟩
    simp only [lH] at e1 e2 e3 e4
    simp only [uncurry, Std.lift, bind_tc_ok]
    step with shown_spec vals.deref (by rw [deref_val]; exact e4) (by simp [GyreHelped.Small]; omega) as ⟨rep, hrep⟩
    refine ⟨_, rfl, ?_, ⟨τ, τ', cv, l, a, c, ⟨{ hk with core := { hk.core with }, named := { hk.named with } }, { hh' with }, hch,
      by simp only; omega⟩, ?_, he, hu, by simp only; omega, ?_, hnode⟩, by simp⟩
    · rw [mapIdx_value hV, hk.takes, hk.held, hu]
      simpa only [hi', hj] using hrep
    · simp only [UScalar.cast_val_eq, hf]; exact Nat.mod_eq_of_lt (by simp; omega)
    · simpa only [hi'] using e3
end Refine.GyreHelpedBatch
