import Refine.GyreHelpedBatch.Proof.EngineEcho
/-! # The last opening and the end of a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
include hX
theorem last_echo_spec (hs : x.step = .Last) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) :
    x.last_echo I b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨hc, hn, st, a, ha, hnode⟩ := h
  unfold engine.Helper.last_echo
  step with no_counts x.m hc.m as ⟨cs, hcs⟩
  step with echo_read hX hc hn hnode (by simp) b hb cs.deref (by rwa [deref_val]) as ⟨r, hr⟩
  cases r with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hc.keeps⟩
  | Ok v =>
    obtain ⟨v, macs⟩ := v
    simp only [branch_Ok, bind_tc_ok]
    step with hr core.num.U32.MAX last_stage as ⟨r', hr'⟩
    cases r' with
    | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr']; exact ⟨rfl, hc.keeps⟩
    | Ok u =>
      simp only [branch_Ok, bind_tc_ok]
      rw [hr']
      have n1 : (y.after [.echoed]).node O w = .pass a := by rw [(same_after y rfl).node rfl, hnode]; rfl
      rw [toss_eq (by simp [n1]), Helper.speak, n1, WP.spec_ok]
      exact ⟨_, rfl, rfl, ⟨hc.keeps, ⟨hn.rid, hn.dg⟩, rfl, a, ha, n1⟩, by simp⟩

theorem last_opening_spec (hR : Reads) (hg : IsGeometry geo g) (hs : x.step = .Final) (h : Inv O w I Y x y) (b : Slice U8)
    (hb : Small b.val) : x.last_opening I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨hc, hn, st, a, vs, ha, hv, hl, hnode⟩ := h
  obtain ⟨k1, k2, m1, m2, -⟩ := hc.valid.bounds
  unfold engine.Helper.last_opening out
  rw [hear_list hnode, hl]
  step as ⟨r, hr⟩
  step with lists_whole r x.m 64#usize hr hc.m m2 (by simp) as ⟨r1, r2, h1⟩
  cases r1 with
  | Err e =>
    obtain ⟨rfl, h1⟩ := h1
    simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]
    rw [show readLists g.M 64 (bytes b.val) = none from h1]; exact ⟨rfl, hc.keeps⟩
  | Ok all =>
    obtain ⟨L, rest, hL, hlen, ha2, h1⟩ := h1
    replace h1 : readLists g.M 64 (bytes b.val) = _ := h1
    simp only [branch_Ok, bind_tc_ok]
    step with end_spec r2 ha2 as ⟨z, hz⟩
    rw [hz, h1]
    split_ifs with h0
    swap
    · simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    simp only [branch_Ok, bind_tc_ok]
    have hme : x.id.val < all.val.length := by rw [hL.length, List.length_ofFn, hc.id]; exact w.me.2
    step as ⟨mine, hmine⟩
    have own : Holds mine.val (L w.me) := by
      have := hL.ofFn_get w.me
      rwa [← hc.id, getElem!_pos all.val _ hme, ← hmine] at this
    step with vec_ne_holds mine x.sent own hv as ⟨d, hd⟩
    split
    · rw [if_pos (hd.1 ‹_›), WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    rw [if_neg (fun e => ‹¬ _› (hd.2 e))]
    step with opened_lanes_spec hR hg all.deref 64#usize (by rwa [deref_val]) hlen (by simp) as ⟨lanes, fits, e1, e2⟩
    replace e2 : fits = true ↔ ∀ i < 64, _ := e2
    split
    swap
    · rw [if_neg (fun e => ‹¬ _› (e2.2 e)), WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    rw [if_pos (e2.1 ‹_›)]
    have n1 := (same_heard O y (bytes b.val) (l := [.listed (polysOf g.M 64 L)]) rfl).node (O := O) (w := w) rfl
    rw [hnode] at n1
    simp only [Plan.run, List.foldl, Plan.after, List.length_map, hl, polysOf_length, if_true] at n1
    step with last_opening_loop_spec geo.k lanes hg.sizes.2.2.1 k2 (by simp [polysOf]) e1 as ⟨holds, hh⟩
    simp only [Except.bind]
    split
    swap
    · rw [if_neg (fun e => ‹¬ _› (hh.2 e))] at n1
      rw [toss_eq (by simp [n1]), Helper.speak, WP.spec_ok, n1]
      simp only [Helper.after, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      exact ⟨rfl, hc.keeps⟩
    rw [if_pos (hh.1 ‹_›)] at n1
    refine WP.spec_bind (absorb_spec I hX x b hb) ?_
    rintro _ ⟨dg, rfl, hdg⟩
    step with no_lists x.m hc.m as ⟨e, he⟩
    have hn' : Named ((y.absorb O (bytes b.val)).after [.listed (polysOf g.M 64 L)]) { x with dg := dg, step := .Last } :=
      ⟨hn.rid, by rw [hdg, hn.dg]; rfl⟩
    step with macs_spec I hX _ core.num.U32.MAX (show Core O w { x with dg := dg, step := .Last } from { hc with }) hn' as ⟨t, ht⟩
    step with route_reply hc.valid he small_nil ht as ⟨rep, hrep⟩
    rw [toss_eq (by simp [n1]), speak_echo n1]
    rw [show U32.rMax = 2 ^ 32 - 1 by simp [U32.rMax]] at hrep
    exact ⟨_, rfl, hrep, ⟨{ hc with }, hn', st, a, ha, n1⟩, by simp⟩

theorem sealed_spec (hv : 1 ≤ g.κ) (hs : x.step = .Sealed) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) :
    x.sealed I b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, F, G, H, ρ, hk, hu, hv', hz, hi, hρ, hlast, hnode⟩ := h
  have hc := hk.core; have hn := hk.named
  unfold engine.Helper.sealed
  step with no_counts x.m hc.m as ⟨cs, hcs⟩
  step with echo_read hX hc hn hnode (by simp) b hb cs.deref (by rwa [deref_val]) as ⟨r, hr⟩
  cases r with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hc.keeps⟩
  | Ok v =>
    obtain ⟨v, macs⟩ := v
    simp only [branch_Ok, bind_tc_ok]
    step with sealed_stage as ⟨s, hs⟩
    step with hr s hs as ⟨r', hr'⟩
    cases r' with
    | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr']; exact ⟨rfl, hc.keeps⟩
    | Ok u =>
      simp only [branch_Ok, bind_tc_ok]
      rw [hr']
      have n1 := (same_after y (l := [.echoed]) rfl).node (O := O) (w := w) rfl
      rw [hnode] at n1
      replace n1 : _ = Plan.coin .degree _ := n1
      rw [Helper.toss, n1]
      have n2 := (same_after (y.after [.echoed]) (l := [.coin ((y.after [.echoed]).coin O .degree)]) rfl).node (O := O) (w := w) rfl
      rw [n1] at n2
      replace n2 : _ = Plan.list _ _ := n2
      simp only []
      rw [speak_list n2]
      unfold engine.Helper.last_points hash.stream
      simp only [Std.lift, bind_tc_ok]
      step with bytes_of_spec x.last_coin.to_slice (x := ofFn ρ) (by rwa [to_slice_val]) (by simp [GyreHelped.Small]) as ⟨bs, hbs⟩
      have hbl : bs.val.length = 48 := by rw [← bytes_length, hbs, three_length, List.length_ofFn]
      refine WP.spec_bind (hX.stream _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]; omega⟩) fun st hst => ?_
      step with coin_loop' hst as ⟨δ, hδ⟩
      have hδ' : IsCoin δ ((y.after [.echoed]).coin O .degree) := by
        have e : lastCoin (y.after [.echoed]).view = ofFn ρ := by rw [← hlast]; simp [lastCoin, Helper.after, List.filterMap_append]
        rw [coin_degree, e]
        simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, hbs, hn.dg] at hδ
        exact hδ
      have hle := (checkCounts_le hv (pairsOf l)).1
      refine WP.spec_bind (take_randoms_spec I x 16#usize hk.randoms hi.le (by simp only [second]; omega)) ?_
      rintro ⟨_, _⟩ ⟨m, i, rfl, hm, -, rfl⟩
      simp only [uncurry, branch_Ok, bind_tc_ok]
      step with coin_at m.deref 0#usize (by rwa [deref_val]) (by simp) as ⟨sum, hsum⟩
      have hsum' : IsCoin sum (Ext.read τ' x.at_random.val) := by
        convert hsum using 1
        funext c
        simp only [Ext.read]
        rw [getD_range _ (by simp)]; simp
      simp only [wipe32, bind_tc_ok]
      step with last_points_loop1_spec x.tested δ sum hk.tested hδ' hsum' as ⟨tot, htot⟩
      have := Wide.max
      have lu := hu.length; have lv := hv'.length
      step as ⟨f, hf⟩
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) (alloc.vec.Vec.with_capacity U32 64#usize) f.to_slice (by simp; omega) as ⟨p1, h1⟩
      step as ⟨g', hg'⟩
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) p1 g'.to_slice (by simp [h1]; omega) as ⟨p2, h2⟩
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) p2 x.z.to_slice (by simp [h1, h2]; omega) as ⟨p3, h3⟩
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) p3 tot.to_slice (by simp [h1, h2, h3]; omega) as ⟨p4, h4⟩
      have hF : IsCoin f F := by have := hu.getD (i := 0) (by simp [lu]); rwa [getElem!_pos _ _ (by simp [lu]), ← hf] at this
      have hG : IsCoin g' G := by have := hv'.getD (i := 0) (by simp [lv]); rwa [getElem!_pos _ _ (by simp [lv]), ← hg'] at this
      have all : Holds p4.val (ofFn F ++ ofFn G ++ ofFn H ++ ofFn (combine (Ext.read τ' x.at_random.val) τ w.z.randoms
          ((y.after [.echoed]).coin O .degree))) := by
        rw [h4, h3, h2, h1]
        simp only [to_slice_val]
        exact (((show Holds [] [] from rfl).append hF).append hG |>.append hz).append htot
      step with opened_spec p4.deref (by rw [deref_val]; exact all) (by simp [GyreHelped.Small]) as ⟨rep, hrep⟩
      refine ⟨_, rfl, ?_, ⟨{ hc with }, ⟨hn.rid, hn.dg⟩, hk.stage, a, _, hk.result, all, by simp, n2⟩, by simp⟩
      simpa only [List.map_map, Function.comp_def, List.map_id'] using hrep
end Refine.GyreHelpedBatch
