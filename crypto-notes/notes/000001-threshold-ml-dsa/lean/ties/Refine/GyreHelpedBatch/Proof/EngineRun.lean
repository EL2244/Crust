import Refine.GyreHelpedBatch.Proof.EngineFold
import Refine.GyreHelpedBatch.Proof.DealParts
/-! # Dealings, the program's rounds and the first echo -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem sent_le {g : Geometry} (hv : Valid g) (c : Deal.Count) (st) (i j : Fin g.M) : (Deal.sent g c st i j).length ≤ c.random + c.cover := by
  have := dealings_le hv c.random; have := dealings_le hv c.cover
  unfold Deal.sent
  split_ifs <;> simp <;> omega
theorem shift_one [Wide] (s : I32) (k : ℕ) (hs : s.val = k) (hk : k < 64) : (1#usize <<< s : Result Usize) ⦃ m => m.val = 2 ^ k ⦄ := by
  have := Wide.max
  have nb : System.Platform.numBits = 64 := by
    rcases System.Platform.numBits_eq with e | e
    · simp [Usize.max, Usize.numBits, e] at this
    · exact e
  step as ⟨m, h2, h1⟩
  rw [h2, hs, Int.toNat_natCast, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq, nb]; exact Nat.pow_lt_pow_right (by omega) hk)
theorem Logged.grow {κ : ℕ} {pub : (Fin κ → Fq) →ₗ[Fq] Fq} {l' xs o} (h : Logged pub l' (List.zip xs o)) (ho : o.length = xs.length) :
    l'.map (·.1.pairs) = xs.map (·.pairs) := by
  obtain ⟨hl, h⟩ := List.forall₂_iff_get.1 h
  simp only [List.length_zip, ho, min_self] at hl
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have := (h i (by simpa using h1) (by simp [ho]; simpa using h2)).1
  simpa using this
variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
variable {τ cv : ℕ → Fq} {l : List (Show Fq × Fq)} {lg : List (Show Fq × (Fin g.κ → Fq))} {a : α}
theorem Running.node {cur} (h : Running O w x y τ cv l lg cur) : y.node O w = cur.plan (w.ending τ (y.held O w 1).1) lg := by
  rw [node_eq, h.held, h.plan]
include hX
theorem dealing (hD : Deals) (hg : IsGeometry geo g) (hc : Core O w x) (c : Deal.Count) (rid : Array U8 64#usize) (hr : bytes rid.val = y.rid)
    (k : ℕ) (ph : U8) (hp : ph.val = k + 1) (nr nc : Usize) (e1 : nr.val = c.random) (e2 : nc.val = c.cover) (b1 : c.random ≤ 2 ^ 24)
    (b2 : c.cover ≤ 2 ^ 24) : deal.dealings geo nr ⦃ r => r.val = Deal.dealings g c.random ⦄ ∧
      deal.dealings geo nc ⦃ r => r.val = Deal.dealings g c.cover ⦄ ∧
      (∀ dr dc : Usize, dr.val = Deal.dealings g c.random → dc.val = Deal.dealings g c.cover →
        (∀ (a : Fin g.M) (a' : Usize), a'.val = a → deal.sent geo a' x.id dr dc ⦃ r => r.val = sentCount c a w.me ⦄) ∧
        deal.deal geo x.id x.keys.deref rid ph dr dc ⦃ out own =>
          Rows out.val (ofFn (Deal.sent g c (y.streams O w k) w.me)) ∧ IsOwn own c (y.streams O w k) w.me ⦄) ∧
      ∀ (incoming : Slice (alloc.vec.Vec U32)) got own, Rows incoming.val (ofFn got) → (∀ a, (got a).length = sentCount c a w.me) →
        IsOwn own c (y.streams O w k) w.me → deal.receive geo x.id x.keys.deref rid ph incoming own (nr, nc) ⦃ r s =>
          Holds r.val ((List.range c.random).map (Deal.tape g (y.streams O w k) got w.me)) ∧
          Holds s.val ((List.range c.cover).map (Deal.covers g c (y.streams O w k) got w.me)) ⦄ := by
  obtain ⟨r, s⟩ := c
  obtain rfl : r = nr.val := e1.symm
  obtain rfl : s = nc.val := e2.symm
  have hk : Strings x.keys.deref.val (ofFn w.key) := by rw [deref_val]; exact hc.keys
  have e : y.streams O w k = streams O w.me w.key (bytes rid.val) ph.val := by rw [hr, hp]; rfl
  rw [e]
  have D := hD ‹_› X O hX geo g hg w.me x.id x.keys.deref w.key rid ph
  exact ⟨(D nr nc nr nc hc.id hk b1 b2).1, (D nc nc nr nc hc.id hk b2 b2).1, fun dr dc h1 h2 => (D nr nc dr dc hc.id hk b1 b2).2.1 h1 h2,
    (D nr nc nr nc hc.id hk b1 b2).2.2⟩

theorem begin_check_spec (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (h : Running O w x y τ cv l lg (.ret a)) (ha : Y x.program a) :
    x.begin_check I geo ⦃ r x' => Agrees O w I Y x' r (y.speak O w) ⦄ := by
  obtain ⟨k1, k2, -⟩ := h.core.valid.bounds
  have cap := h.cap; have few := h.few
  have := Wide.max
  have pl := pairsOf_le h.small
  have bd : l.length * 2 ^ 32 ≤ 2 ^ 24 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  have hp := (((hC ‹_›).2.1.2 _ _ h.log (by omega) (by omega)).1)
  have ends (τ') : (Circ.ret a).plan (w.ending τ τ') lg = _ := check_eq τ' h.logged w.z.randoms τ (.pass a) (by omega)
  have most : engine.MOST_PAIRS ⦃ m => m.val = 2 ^ 28 ⦄ := by
    unfold engine.MOST_PAIRS
    exact shift_one 28#i32 28 rfl (by omega)
  unfold engine.Helper.begin_check
  step with hp as ⟨n, hn⟩
  step with most as ⟨m, hm⟩
  rw [Helper.speak, h.node, ends]
  split
  · have big : 2 ^ 28 < pairsOf l := by rw [← hn, ← hm]; assumption
    rw [WP.spec_ok]
    by_cases huge : 16 ^ 8 < pairsOf l
    · simp only [if_pos huge]
      refine ⟨?_, h.core.keeps⟩
      have := h.tail
      cases e : y.view.getLast? with
      | none => rfl
      | some i => obtain rfl | ⟨o, rfl⟩ := this i e <;> rfl
    · simp only [if_neg huge, h.pairs, if_pos big]; exact ⟨rfl, h.core.keeps⟩
  have small : pairsOf l ≤ 2 ^ 28 := by rw [← hn, ← hm]; exact not_lt.1 ‹_›
  simp only [if_neg (show ¬ 16 ^ 8 < pairsOf l by omega)] at ends ⊢
  simp only [h.pairs, if_neg (not_lt.2 small), h.counts, List.length_singleton]
  step with hp as ⟨n2, hn2⟩
  step with ((hC ‹_›).1 n2 (by omega)).1 as ⟨pl', hpl⟩
  step with hp as ⟨n3, hn3⟩
  have gk := hg.sizes.2.2.1
  step with (((hC ‹_›).1 n3 (by omega)).2 geo.k (by omega) (by omega)).2 as ⟨nr, nc, hcn⟩
  rw [gk, hn3] at hcn
  obtain ⟨b1, b2⟩ := checkCounts_le k1 (pairsOf l)
  obtain ⟨d1, d2, d3, -⟩ := dealing hX hD hg h.core (second g.κ l) x.rid h.named.rid 1 engine.SECOND_PHASE (by simp [engine.SECOND_PHASE])
    nr nc (congrArg Prod.fst hcn) (congrArg Prod.snd hcn) (by simp only [second]; omega) (by simp only [second]; omega)
  step with d1 as ⟨dr, hr⟩
  step with d2 as ⟨dc, hc⟩
  step with (d3 dr dc hr hc).2 as ⟨o, own, ho, hown⟩
  step with macs_spec I hX _ 0#u32 (show Core O w { x with step := .Echo, own := own, plan := pl' } from { h.core with })
    (show Named y _ from { h.named with }) as ⟨t, ht⟩
  step with route_reply h.core.valid ho (fun j => by
    have := sent_le h.core.valid (second g.κ l) (y.streams O w 1) w.me j
    simp only [second] at this; unfold GyreHelped.Small; simp only [second]; omega) ht as ⟨rep, hrep⟩
  have tk : takesIn (y.view ++ [.dealt]) = 1 := by rw [takesIn_append, h.takes]; rfl
  refine ⟨_, rfl, hrep, ⟨τ, cv, l, a, { h.toRan with core := { h.core with }, named := { h.named with }, takes := tk, echoes := ?_, held := ?_ },
    ⟨h.log, by omega, small, by rw [hpl, hn2, schedule_to 8 _ (by omega) (by omega)], ha⟩, rfl, hown, fun τ' => ?_⟩, by simp⟩
  · simp only [Helper.after, echoes_after, h.echoes]; rfl
  · rw [← h.held]
    simp only [Helper.held, Helper.after, tk, h.takes, h.counts, Helper.streams]; rfl
  · simp only [Helper.after, run_append, h.plan, ends]; rfl

theorem ask_spec (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) {cur i} (h : Running O w x y τ cv l lg cur)
    (hr : Runs w.pub I w.z Y τ cur x.program x.fresh i l.length) (hi : x.at_random.val = i) (hj : x.at_cover.val = l.length) :
    x.ask I geo ⦃ r x' => Agrees O w I Y x' r (y.speak O w) ⦄ := by
  have cap := h.cap
  have := Wide.max
  unfold engine.Helper.ask
  cases cur with
  | ret a =>
    refine WP.spec_bind hr ?_
    rintro ⟨v, p, f⟩ ⟨hv, ⟨h1, h2⟩, ha⟩
    simp only [uncurry, shows.Fresh.taken, bind_tc_ok]
    step with h2 as ⟨n, hn⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv]; omega)]
    step as ⟨e, he⟩
    rw [if_pos (by simp [he, hv])]
    exact begin_check_spec hX hD hC hg { h with core := { h.core with }, named := { h.named with } } ha
  | ask xs k =>
    refine WP.spec_bind hr ?_
    rintro ⟨v, p, f⟩ ⟨ne, ⟨h1, h2⟩, ha, b1, b2, hk⟩
    have lx := ha.length
    have lv : v.len.val = xs.length := by simp [lx]
    have lr := h.randoms.length; have lc := h.covers.length
    simp only [List.length_map, List.length_range] at lr lc
    simp only [uncurry, shows.Fresh.taken, bind_tc_ok]
    step with h2 as ⟨n, hn⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv]; omega)]
    step as ⟨e, he⟩
    rw [if_neg (by rw [he, List.isEmpty_iff]; intro e; exact ne (List.eq_nil_of_length_eq_zero (by rw [lx, e]; rfl)))]
    step with ask_loop0_spec v as ⟨kp, hkp⟩
    step as ⟨i4, h4⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    step as ⟨i6, h6⟩
    rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    refine WP.spec_bind (ask_loop1_spec I { x with program := p, fresh := f } v _ _ h.randoms h.covers (by simp only; omega)
      (by simp only; omega) (by omega) (by omega) (by simpa only [hi] using ha) rfl rfl) ?_
    rintro ⟨_, vals, ms⟩ ⟨ar, ac, rfl, e1, e2, e3, e4⟩
    simp only [hi, hj] at e1 e2 e3 e4
    simp only [uncurry, wipe32, bind_tc_ok]
    step with shown_spec vals.deref (by rw [deref_val]; exact e3) (by simp [GyreHelped.Small]; omega) as ⟨rep, hrep⟩
    rw [Helper.speak, h.node, Circ.plan]
    refine ⟨_, rfl, by rw [h.takes, h.held, h.used]; exact hrep, ?_, by simp [h.step]⟩
    rw [Inv]
    simp only [h.step]
    exact ⟨τ, cv, l, lg, xs, k, i, { h with core := { h.core with }, named := { h.named with }, step := rfl },
      ⟨ha, e4, e1, by simp only; omega, b2, hk⟩⟩

theorem run_spec (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (hs : x.step = .Run) (h : Inv O w I Y x y) (b : Slice U8)
    (hb : Small b.val) : x.run I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, cv, l, lg, xs, k, i, h, hp⟩ := h
  have hc := h.core; have hn := h.named
  obtain ⟨k1, k2, -⟩ := hc.valid.bounds
  have cap := h.cap; have wi := hp.within; have lx := hp.asks.length
  have lv : x.pending.len.val = xs.length := by simp [lx]
  have := Wide.max
  have gk := hg.sizes.2.2.1
  have bd : geo.k.val * x.pending.len.val ≤ 128 * 2 ^ 24 := Nat.mul_le_mul (by omega) (by omega)
  have hnode := h.node
  rw [Circ.plan] at hnode
  unfold engine.Helper.run out Helper.hear
  simp only [hnode]
  step as ⟨r, hr⟩
  step as ⟨n, en⟩
  step with lanes_whole (κ := g.κ) (n := xs.length) r n hr (by rw [en, gk, lv]) k1 (by omega) as ⟨r1, r2, h1⟩
  cases r1 with
  | Err e => obtain ⟨rfl, h1⟩ := h1; simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; rw [h1]; exact ⟨rfl, hc.keeps⟩
  | Ok lanes =>
    obtain ⟨o, rest, lo, ho, ha2, h1⟩ := h1
    simp only [branch_Ok, bind_tc_ok]
    step with end_spec r2 ha2 as ⟨z, hz⟩
    rw [hz, h1]
    split_ifs with h0
    swap
    · simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    simp only [branch_Ok, bind_tc_ok, Except.bind]
    refine WP.spec_bind (absorb_spec I hX x b hb) ?_
    rintro _ ⟨dg, rfl, hdg⟩
    have pl := pairsOf_le h.small
    have bd : l.length * 2 ^ 32 ≤ 2 ^ 24 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    have sm (t : ℕ) (ht : t < xs.length) : Small xs[t].pairs ∧ x.pending.val[t].pairs.val.length = xs[t].pairs.length :=
      ⟨(hp.asks.get (by omega) ht).2, (hp.asks.get (by omega) ht).1.length⟩
    step with ((hC ‹_›).2.1.2 _ _ h.log (by omega) (by omega)).2.1 x.pending.deref (by simp; omega) (fun s hs => by
      rw [deref_val] at hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs
      have := sm t (by omega)
      unfold GyreHelped.Small at *; omega) as ⟨lg0, e0⟩
    subst e0
    refine WP.spec_bind (run_loop_spec (hC ‹_›).2.1 geo x.view x.pending x.pending_masks lanes x.log _ gk k2 hc.view hp.asks hp.masks h.log
      (by omega) ho (by omega) h.small rfl) ?_
    rintro ⟨lg1, outs⟩ ⟨hans, l', hl1, hl2⟩
    simp only [uncurry, wipe32, bind_tc_ok]
    step with hp.next o outs.deref lo (by rw [deref_val]; exact hans) as ⟨p, hrun⟩
    simp only [shows.wipe_whole, bind_tc_ok]
    have gr := hl2.grow lo
    have ll : l'.length = xs.length := by simpa using congrArg List.length gr
    generalize hy : ({ (y.absorb O (bytes b.val)).after [.shown o] with pairs := y.pairs + (xs.map (·.pairs.length)).sum } : Helper g) = y1
    have s1 : Same y y1 := by subst hy; exact { same_heard O y (bytes b.val) (l := [.shown o]) rfl with }
    have v1 : y1.view = y.view ++ [.shown o] := by subst hy; rfl
    have R : Running O w { x with dg := dg, program := p, pending := alloc.vec.Vec.new _, pending_masks := alloc.vec.Vec.new _, log := lg1 }
        y1 τ cv (l ++ l') (lg ++ xs.zip o) (k o) :=
      { h with
        core := { hc with }
        named := ⟨hn.rid.trans s1.rid.symm, by subst hy; rw [hdg, hn.dg]; rfl⟩
        stage := by subst hy; exact h.stage
        takes := s1.takes.trans h.takes
        echoes := by rw [v1, echoes_after, h.echoes]; rfl
        got := by rw [s1.got, h.got]
        held := (s1.held 0).trans h.held
        log := hl1
        small := fun s hs => (List.mem_append.1 hs).elim (h.small s) fun hs => by
          obtain ⟨y', hy', e⟩ := List.mem_map.1 (gr ▸ List.mem_map_of_mem (f := fun s : Show Fq × Fq => s.1.pairs) hs)
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy'
          exact e ▸ (sm t ht).1
        counts := s1.counts.trans h.counts
        logged := List.rel_append h.logged hl2
        pairs := by
          subst hy
          have := congrArg (fun s => (s.map List.length).sum) gr
          simp only [List.map_map, Function.comp_def] at this
          simp only [h.pairs, pairsOf, List.map_append, List.sum_append, this]
        used := by rw [v1, coversUsed_shown, h.used, List.length_append, lo, ll]
        few := by rw [List.length_append]; omega
        tail := by rw [v1]; simp
        plan := fun τ' => by rw [v1, run_append, h.plan]; simp only [Circ.plan, Plan.run, List.foldl, Plan.after, lo, if_true] }
    have tt : y1.toss O w = y1 := toss_eq fun t' k' e => by
      rw [R.node] at e
      cases hk : k o with
      | ret a => rw [hk, Circ.plan, Part.ending, check] at e; split_ifs at e
      | ask _ _ => rw [hk, Circ.plan] at e; cases e
    rw [tt]
    exact ask_spec hX hD hC hg R (by rw [List.length_append, ll]; exact hrun) hp.random (by rw [List.length_append, ll]; exact hp.cover)
end Refine.GyreHelpedBatch
