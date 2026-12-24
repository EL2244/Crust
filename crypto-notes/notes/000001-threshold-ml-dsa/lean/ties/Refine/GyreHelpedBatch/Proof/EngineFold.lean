import Refine.GyreHelpedBatch.Proof.EngineShows
/-! # Coins and folds -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem coinPlan_eq {g : Geometry} {α : Type} (τ' : ℕ → Fq) (i : ℕ) (t : Tag) (k : Ext Fq → Plan g.κ Fq α) : coinPlan g τ' i t k =
    .list (((List.range (coinShares g.κ)).map fun j => τ' (i + j)).map (·, g.D₀)) fun _ => .coin t k := by
  rw [coinPlan, List.map_map]; rfl
theorem echoes_after {κ : ℕ} (V W : List (Input κ)) : echoesIn (V ++ W) = echoesIn V + echoesIn W := List.countP_append
variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
variable {τ τ' cv : ℕ → Fq} {l : List (Show Fq × Fq)} {a : α} {c : Claim}
theorem Checking.move {y' : Helper g} (hk : Checking O w Y x y τ τ' cv l a) (hs : Same y y') (st : y'.stage = y.stage) (dg)
    (hn : Named y' { x with dg := dg }) : Checking O w Y { x with dg := dg } y' τ τ' cv l a :=
  { hk with core := { hk.core with }, named := hn, stage := st.trans hk.stage, takes := hs.takes.trans hk.takes,
            held := (hs.held 1).trans hk.held }
theorem Checking.room (hk : Checking O w Y x y τ τ' cv l a) : (second g.κ l).random ≤ 2 ^ 13 := (checkCounts_le hk.core.valid.bounds.1 _).1
theorem coin_points_spec (hC : Checks) {nr : ℕ} (hv : Valid g) (k : Usize) (hk : k.val = g.κ) (h : Holds x.randoms.val ((List.range nr).map τ'))
    (hn : x.at_random.val + coinShares g.κ ≤ nr) (hr : nr < 2 ^ 32) : x.coin_points I k ⦃ r x' => ∃ v m i, r = .Ok v ∧
      x' = { x with at_random := i, sent := m } ∧ i.val = x.at_random.val + coinShares g.κ ∧
      Holds m.val ((List.range (coinShares g.κ)).map fun t => τ' (x.at_random.val + t)) ∧
      Sent v (4 :: wire ((List.range (coinShares g.κ)).map fun t => τ' (x.at_random.val + t))) ⦄ := by
  obtain ⟨k1, k2, -⟩ := hv.bounds
  have := coinShares_le k1
  unfold engine.Helper.coin_points
  step with (((hC ‹_›).1 0#usize (by simp)).2 k (by omega) (by omega)).1 as ⟨n, e⟩
  rw [hk] at e
  refine WP.spec_bind (take_randoms_spec I x n h (by omega) hr) ?_
  rintro ⟨_, _⟩ ⟨m, i, rfl, hm, hi, rfl⟩
  rw [e] at hm hi
  simp only [uncurry, branch_Ok, bind_tc_ok]
  step with opened_spec m.deref (by rw [deref_val]; exact hm) (by simp [GyreHelped.Small]; omega) as ⟨v, hv⟩
  exact ⟨v, m, i, rfl, rfl, hi, hm, hv⟩
theorem speak_coin {i t k} (h : y.node O w = coinPlan g τ' i t k) :
    (y.toss O w).speak O w = .ok (4 :: wire ((List.range (coinShares g.κ)).map fun j => τ' (i + j)), y) := by
  rw [coinPlan_eq] at h
  rw [toss_eq (by simp [h]), speak_list h]
  simp only [List.map_map, Function.comp_def]

include hX
theorem coin_read (hR : Reads) (hC : Checks) (hg : IsGeometry geo g) {i n k} (hc : Core O w x) (hn : Named y x)
    (h : y.node O w = coinPlan g τ' i (.coin n) k) (hv : Holds x.sent.val ((List.range (coinShares g.κ)).map fun t => τ' (i + t)))
    (b : Slice U8) (hb : Small b.val) (j : U32) (hj : j.val = n) : x.read_coin I geo b j ⦃ r x' => match r with
      | .Err e => out O w y (bytes b.val) = .error e ∧ x' = x
      | .Ok c => ∃ dg y' ρ, x' = { x with dg := dg } ∧ IsCoin c ρ ∧ out O w y (bytes b.val) = Helper.speak O w y' ∧ Same y y' ∧
        Named y' x' ∧ y'.stage = y.stage ∧ y'.node O w = k ρ ∧ echoesIn y'.view = echoesIn y.view ∧
        coversUsed y'.view = coversUsed y.view ∧ lastCoin y'.view = ofFn ρ ∧ y'.view.getLast? = some (.coin ρ) ⦄ := by
  rw [coinPlan_eq] at h
  refine WP.spec_mono (read_coin_spec I hX hR (hC ‹_›).1 hg x b j hc hv (by simp) hb) ?_
  rintro ⟨r, x'⟩ hr
  unfold out
  rw [hear_list h]
  generalize (List.range (coinShares g.κ)).map (fun t => τ' (i + t)) = v at *
  cases e : readLists g.M v.length (bytes b.val) with
  | none => rw [e] at hr; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩
  | some L =>
    rw [e] at hr
    simp only [] at hr ⊢
    split_ifs at hr ⊢
    · obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩
    swap
    · obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩
    obtain ⟨dg, c, rfl, rfl, hdg, hcoin⟩ := hr
    have s1 := same_heard O y (bytes b.val) (l := [.listed (polysOf g.M v.length L)]) rfl
    have n1 := s1.node (O := O) (w := w) rfl
    rw [h] at n1
    simp only [Plan.run, List.foldl, Plan.after, List.length_map, polysOf_length, if_true] at n1
    rw [hn.dg] at hdg
    generalize hy : (y.absorb O (bytes b.val)).after [.listed (polysOf g.M v.length L)] = y1 at s1 n1
    have s2 := same_after y1 (l := [.coin (y1.coin O (.coin n))]) rfl
    have n2 := s2.node (O := O) (w := w) rfl
    rw [n1] at n2
    refine ⟨dg, y1.after [.coin (y1.coin O (.coin n))], y1.coin O (.coin n), rfl, ?_, by simp only [Except.bind, Helper.toss, n1],
      ⟨s2.rid.trans s1.rid, s2.got.trans s1.got, s2.counts.trans s1.counts, s2.takes.trans s1.takes⟩, ⟨?_, ?_⟩, ?_, n2, ?_, ?_, ?_, ?_⟩
    · rw [hdg, hj] at hcoin
      subst hy
      simpa only [Helper.coin, Helper.after, Helper.absorb, List.getLast?_append, List.getLast?_singleton, Option.some_or] using hcoin
    · exact hn.rid.trans (s2.rid.trans s1.rid).symm
    · subst hy; exact hdg
    · subst hy; rfl
    · subst hy; simp only [Helper.after, Helper.absorb, echoes_after]; rfl
    · subst hy; simp only [Helper.after, Helper.absorb, coversUsed_coin, coversUsed_listed]
    · simp [lastCoin, Helper.after, List.filterMap_append]
    · simp [Helper.after]

theorem dealt_spec (hC : Checks) (hg : IsGeometry geo g) (hs : x.step = .Dealt) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) :
    x.dealt I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, hk, hz, he, hu, h1, h2, hnode⟩ := h
  have hc := hk.core; have hn := hk.named
  have := hk.room
  unfold engine.Helper.dealt
  step with no_counts x.m hc.m as ⟨cs, hcs⟩
  step with echo_read hX hc hn hnode (by simp [opening, coinPlan]) b hb cs.deref (by rwa [deref_val]) as ⟨r, hr⟩
  cases r with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hc.keeps⟩
  | Ok v =>
    obtain ⟨v, macs⟩ := v
    simp only [branch_Ok, bind_tc_ok]
    step with dealt_stage as ⟨s, hs⟩
    step with hr s (by rw [hs]; exact (stage_list.trans (if_pos he)).symm) as ⟨r', hr'⟩
    cases r' with
    | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr']; exact ⟨rfl, hc.keeps⟩
    | Ok u =>
      simp only [branch_Ok, bind_tc_ok]
      rw [hr']
      have s1 := same_after y (l := [.echoed]) rfl
      have n1 := s1.node (O := O) (w := w) rfl
      rw [hnode] at n1
      rw [speak_coin n1]
      refine WP.spec_mono (coin_points_spec hC hc.valid geo.k hg.sizes.2.2.1 hk.randoms
        (by simp only [h2, second, checkCounts_eq, Nat.succ_mul]; omega) (by omega)) ?_
      rintro ⟨_, _⟩ ⟨v, m, i, rfl, rfl, hi, hm, hv⟩
      simp only [h2] at hi hm hv
      have hk' := hk.move s1 rfl x.dg ⟨hn.rid, hn.dg⟩
      refine ⟨_, rfl, hv, ?_, by simp⟩
      rw [Inv]
      exact (if_pos rfl).mpr ⟨τ, τ', cv, l, a, { hk' with core := { hc with }, named := { hk'.named with } }, hz,
        by simp only [Helper.after, echoes_after, he]; rfl, by simp only [Helper.after, coversUsed_echoed, hu], h1, by simpa using hi, hm, n1⟩

theorem fold_echo_spec (hC : Checks) {f} (hs : x.step = .FoldEcho f) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val)
    (f' : Usize) (hf' : f'.val = f.val) : x.fold_echo I b f' ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, c, hl, hk, hf, he, hu, h2, hm', hl', hnode⟩ := h
  have hc := hk.core; have hn := hk.named
  have := hk.toChecking.room
  obtain ⟨r1, -, r3, -⟩ := hk.toHolding.room
  have c32 : (UScalar.cast .U32 f').val = c.f := by rw [UScalar.cast_val_eq, hf', hf]; exact Nat.mod_eq_of_lt (by simp; omega)
  have c8 : (UScalar.cast .U8 f').val = c.f := by rw [UScalar.cast_val_eq, hf', hf]; exact Nat.mod_eq_of_lt (by simp; omega)
  unfold engine.Helper.fold_echo
  step with no_counts x.m hc.m as ⟨cs, hcs⟩
  step with echo_read hX hc hn hnode (by simp [Claim.opens, coinPlan]) b hb cs.deref (by rwa [deref_val]) as ⟨r, hr⟩
  cases r with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hc.keeps⟩
  | Ok v =>
    obtain ⟨v, macs⟩ := v
    simp only [branch_Ok, bind_tc_ok]
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s, hs⟩
    step with hr s (by rw [hs, c32]; refine (stage_list.trans ?_).symm; rw [he, if_neg (by omega)]; omega) as ⟨r', hr'⟩
    cases r' with
    | Err e => simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr']; exact ⟨rfl, hc.keeps⟩
    | Ok u =>
      simp only [branch_Ok, bind_tc_ok]
      rw [hr']
      have s1 := same_after y (l := [.echoed]) rfl
      have n1 := s1.node (O := O) (w := w) rfl
      rw [hnode] at n1
      rw [speak_coin n1]
      step as ⟨f1, h1⟩
      simp only [shows.View.lanes, bind_tc_ok]
      refine WP.spec_mono (coin_points_spec hC hc.valid _ (by simpa using hc.view.length) hk.randoms
        (by simp only [h2]; omega) (by omega)) ?_
      rintro ⟨_, _⟩ ⟨v, m, i, rfl, rfl, hi, hm, hv⟩
      simp only [h2] at hi hm hv
      have hk' := hk.toChecking.move s1 rfl x.dg ⟨hn.rid, hn.dg⟩
      refine ⟨_, rfl, hv, ?_, by simp⟩
      rw [Inv]
      exact (if_neg (by omega)).mpr ⟨τ, τ', cv, l, a, c, hl, ⟨{ hk' with core := { hc with }, named := { hk'.named with } },
        { hk.toHolding with }, hk.chunk, hk.at_cover⟩, by omega, by simp only [Helper.after, echoes_after, he]; show _ + 1 = _; omega,
        by simp only [Helper.after, coversUsed_echoed, hu], hi, hm', hl', hm, n1⟩

theorem folded_spec (hg : IsGeometry geo g) {f} (hs : x.step = .Folded f) (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val)
    (f' : Usize) (hf' : f'.val = f.val) : x.folded I geo b f' ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, c, hk, hf, he, hu, h2, hm, hnode⟩ := h
  have hc := hk.core; have hn := hk.named
  obtain ⟨k1, k2, -⟩ := hc.valid.bounds
  obtain ⟨-, -, r3, -⟩ := hk.toHolding.room
  have c32 : (UScalar.cast .U32 f').val = c.f := by rw [UScalar.cast_val_eq, hf', hf]; exact Nat.mod_eq_of_lt (by simp; omega)
  have c8 : (UScalar.cast .U8 f').val = c.f := by rw [UScalar.cast_val_eq, hf', hf]; exact Nat.mod_eq_of_lt (by simp; omega)
  obtain ⟨V, eV, hV⟩ := c.plan_eq w.pub τ' (w.last τ τ' a)
  have lV : V.length = 16 * shownOf c.len := by simpa using congrArg List.length hV
  have lm : x.h_masks.len.val = 16 * shownOf c.len := by simpa using hm.length
  have := shownOf_le c.len
  have := Wide.max
  have gk := hg.sizes.2.2.1
  have bd : geo.k.val * x.h_masks.len.val ≤ 128 * 512 := Nat.mul_le_mul (by omega) (by omega)
  rw [eV] at hnode
  unfold engine.Helper.folded out Helper.hear
  simp only [hnode, lV]
  step as ⟨r, hr⟩
  step as ⟨n, en⟩
  step with lanes_whole (κ := g.κ) (n := 16 * shownOf c.len) r n hr (by rw [en, gk, lm]) k1 (by omega) as ⟨r1, r2, h1⟩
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
    refine WP.spec_bind (folded_loop_spec geo { x with dg := dg } x.h_masks.len lanes _ gk k2 hc.view hm (by simp [lm])
      (by simp [lo]) (by simp; omega) ho rfl) ?_
    rintro ⟨_, kp⟩ ⟨rfl, hkp⟩
    simp only [uncurry, wipe32, Std.lift, bind_tc_ok]
    generalize hy : ({ (y.absorb O (bytes b.val)).after [.shown o] with pairs := y.pairs + (V.map (·.pairs.length)).sum } : Helper g) = y1
    have s1 : Same y y1 := by subst hy; exact { same_heard O y (bytes b.val) (l := [.shown o]) rfl with }
    have v1 : y1.view = y.view ++ [.shown o] := by subst hy; rfl
    have n1 := s1.node (O := O) (w := w) v1
    rw [hnode] at n1
    simp only [Plan.run, List.foldl, Plan.after, lV, lo, if_true] at n1
    have hn' : Named y1 { x with dg := dg } := ⟨hn.rid.trans s1.rid.symm, by subst hy; rw [hdg, hn.dg]; rfl⟩
    have hk' := hk.toChecking.move s1 (by subst hy; rfl) dg hn'
    have e1 : echoesIn y1.view = 2 + c.f := by rw [v1, echoes_after, he]; rfl
    step with no_lists x.m hc.m as ⟨e, hel⟩
    step as ⟨s, hs⟩
    step with macs_spec I hX _ s (show Core O w { x with dg := dg, step := .FoldEcho (UScalar.cast .U8 f'), h_masks := kp } from
      { hc with }) { hn' with } as ⟨t, ht⟩
    step with route_reply hc.valid hel small_nil ht as ⟨rep, hrep⟩
    rw [toss_eq (by simp [n1]), speak_echo n1]
    have st : y1.echoStage (.echo (c.opens w.pub τ' (w.last τ τ' a) (coinsOf (shownOf c.len) (c.keptOf w.pub τ' o)))) = s.val := by
      refine stage_list.trans ?_
      rw [e1, if_neg (by omega)]; omega
    refine ⟨_, rfl, by rw [st]; exact hrep, ⟨τ, τ', cv, l, a, c, c.keptOf w.pub τ' o, ⟨{ hk' with core := { hc with }, named := { hn' with } },
      { hk.toHolding with }, hk.chunk, hk.at_cover⟩, c8, e1, by rw [v1, coversUsed_shown, hu, lo], h2, ?_, by simp [Claim.keptOf], n1⟩, by simp⟩
    simp only [List.length_map, List.length_range] at hkp
    rw [Claim.keptOf]
    convert hkp using 1
    exact List.map_congr_left fun t ht => by rw [getD_range _ (List.mem_range.1 ht)]

theorem first_coin_spec (hR : Reads) (hC : Checks) (hg : IsGeometry geo g) {f} (hs : x.step = .Coin f) (hf : f.val = 0)
    (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) :
    x.first_coin I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, hk, hz, he, hu, h1, h2, hm, hnode⟩ := (if_pos hf).mp h
  unfold engine.Helper.first_coin
  refine WP.spec_bind (coin_read hX hR hC hg hk.core hk.named hnode hm b hb 0#u32 rfl) ?_
  rintro ⟨γ' | e, x'⟩ hr
  swap
  · obtain ⟨hr, rfl⟩ := hr
    simp only [uncurry, branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hk.core.keeps⟩
  obtain ⟨dg, y', γ, rfl, hγ, hout, s1, hn', st, n1, e1, u1, -⟩ := hr
  have hk' := hk.move s1 st dg hn'
  have hJ := (hC ‹_›).2.2.2 _ _ hk.log hk.shows hk.pairs _ _ hγ
  have hp := hk.pairs
  simp only [uncurry, branch_Ok, bind_tc_ok, hout]
  step with hJ.1 as ⟨z, hz'⟩
  have lp : x.plan.len.val = (scheduleTo 8 (pairsOf l)).length := by simpa [nats] using congrArg List.length hk.plan
  have one := (sched_facts (S := scheduleTo 8 (pairsOf l)) (f := 0) (fuel := 7) rfl (by omega)).2.2.1
  split
  · have k : ¬ 16 < pairsOf l := one.1 (by rw [← lp]; scalar_tac)
    step with hJ.2.1 as ⟨u, hu'⟩
    simp only [check.first_right, bind_tc_ok]
    refine WP.spec_bind (first_coin_loop_spec x.log.ys.deref _ (by rw [deref_val]; exact hk.log.ys) rfl) fun v hv' => ?_
    rw [← rights_as] at hv'
    have back (s : List (Ext Fq)) : (List.range s.length).map (s.getD · 0) = s :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
    refine fold_shows_spec (x := { x with dg := dg, u := u, v := v, z := z, gamma := γ' }) (cv := cv) (c := ⟨7, 0, coinShares g.κ, 0, pairsOf l, ((lefts l γ).getD · 0), ((rights l).getD · 0), total l γ⟩) hC ?_ ⟨by simp only; omega, hp, rfl, ?_, ?_, fun _ => rfl,
      fun _ h => absurd h k, fun _ => ⟨?_, ?_⟩, hz'⟩ hz h2 h1 (u1.trans hu) (e1.trans he) n1 0#usize rfl
    · exact { hk' with core := { hk.core with }, named := { hn' with } }
    · simp only [second, checkCounts_eq, Nat.succ_mul, Nat.reduceAdd]; omega
    · simp only [second, checkCounts_eq, Nat.reduceAdd]; omega
    · simp only [← lefts_count l γ, back]; exact hu'
    · simp only [← rights_length l, back]; exact hv'
  · have k : 16 < pairsOf l := not_not.1 fun k => ‹¬ _› (by have := one.2 k; scalar_tac)
    refine fold_shows_spec (x := { x with dg := dg, z := z, gamma := γ' }) (cv := cv) (c := ⟨7, 0, coinShares g.κ, 0, pairsOf l, ((lefts l γ).getD · 0), ((rights l).getD · 0), total l γ⟩) hC ?_ ⟨by simp only; omega, hp, rfl, ?_, ?_, fun _ => rfl,
      fun _ _ => ⟨γ, hγ, rfl, rfl⟩, fun h => absurd ⟨rfl, k⟩ h, hz'⟩ hz h2 h1 (u1.trans hu) (e1.trans he) n1 0#usize rfl
    · exact { hk' with core := { hk.core with }, named := { hn' with } }
    · simp only [second, checkCounts_eq, Nat.succ_mul, Nat.reduceAdd]; omega
    · simp only [second, checkCounts_eq, Nat.reduceAdd]; omega

theorem fold_coin_spec (hR : Reads) (hC : Checks) (hg : IsGeometry geo g) {f} (hs : x.step = .Coin f) (hf0 : f.val ≠ 0)
    (h : Inv O w I Y x y) (b : Slice U8) (hb : Small b.val) (f' : Usize) (hf' : f'.val + 1 = f.val) :
    x.fold_coin I geo b f' ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, τ', cv, l, a, c, hl, hk, hf, he, hu, h2, hm, hl', hsent, hnode⟩ := (if_neg hf0).mp h
  obtain ⟨r1, r2, r3, r4⟩ := hk.toHolding.room
  obtain ⟨k1, k2, k3⟩ := chunks_range c.len
  have ef : f'.val = c.f := by omega
  have c32 : (UScalar.cast .U32 f').val = c.f := by rw [UScalar.cast_val_eq, ef]; exact Nat.mod_eq_of_lt (by simp; omega)
  have := Wide.max
  unfold engine.Helper.fold_coin
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j, hj⟩
  refine WP.spec_bind (coin_read hX hR hC hg hk.core hk.named hnode hsent b hb j (by omega)) ?_
  rintro ⟨ρ' | e, x'⟩ hr
  swap
  · obtain ⟨hr, rfl⟩ := hr
    simp only [uncurry, branch_Err, bind_tc_ok, residual_Err, WP.spec_ok, hr]; exact ⟨rfl, hk.core.keeps⟩
  obtain ⟨dg, y', ρ, rfl, hρ, hout, s1, hn', st, n1, e1, u1, lc, ll⟩ := hr
  have hk' := hk.toChecking.move s1 st dg hn'
  simp only [uncurry, branch_Ok, bind_tc_ok, hout]
  refine fold_of hC hk'.toEnded (c := c) { hk.toHolding with } f' ef _ _ fun i F hi e hF => ?_
  have hFo := ((hC ‹_›).2.2.1 _ _ _).2 F hF _ _ hρ
  step with hFo.1 as ⟨on, hon⟩
  rw [Claim.tossed] at n1
  split
  · rw [if_pos (hon.1 ‹_›)] at n1
    rw [Helper.speak, n1, ll, WP.spec_ok]; exact ⟨rfl, hk.core.keeps⟩
  rw [if_neg fun h => ‹¬ _› (hon.2 h)] at n1
  have lm : x.h_masks.len.val = 16 * shownOf c.len := by simpa [hl'] using hm.length
  step as ⟨i7, h7⟩
  step as ⟨i9, h9⟩
  have e9 : i9.val = shownOf c.len := by omega
  refine WP.spec_bind (fold_coin_loop_spec i9 x.h_masks _ hm (by omega) rfl) fun kp hkp => ?_
  rw [e9] at hkp
  step with hFo.2.2.1 kp.deref _ x.z _ (by rw [deref_val]; exact hkp) (by simp [shownNodes_count k1 k3, shownOf]) hk.z as ⟨z, hz⟩
  simp only [wipeCoins, bind_tc_ok]
  have hl2 := hFo.2.1
  simp only [← deref_eq] at hl2
  obtain ⟨lam, elam, hlam⟩ := WP.spec_imp_exists hl2
  rw [← bind_assoc, elam, bind_tc_ok]
  have a0 : Array.index_usize x.chunk 0#usize ⦃ e => IsCoin e (c.a τ') ⦄ := by
    step as ⟨e, h⟩
    have := hk.chunk.getD (i := 0) (by simp); rwa [getElem!_pos x.chunk.val _ (by simp), ← h] at this
  have a1 : Array.index_usize x.chunk 1#usize ⦃ e => IsCoin e (c.b τ') ⦄ := by
    step as ⟨e, h⟩
    have := hk.chunk.getD (i := 1) (by simp); rwa [getElem!_pos x.chunk.val _ (by simp), ← h] at this
  set d := c.next τ' g.κ (coinsOf (shownOf c.len) hl) ρ with hd
  have heldU (h : ¬ (c.f = 0 ∧ 16 < c.len)) : (do
      let e ← Array.index_usize x.chunk 0#usize
      check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.u.deref lam.deref e) ⦃ u => Coins u.val ((List.range d.len).map d.u) ⦄ := by
    step with a0 as ⟨e, he⟩
    refine WP.spec_mono ((hFo.2.2.2 x.u.deref _ e _ (by rw [deref_val]; exact (hk.vecs h).1) (by simp) he).1 lam.deref
      (by rw [deref_val]; exact hlam)) fun u hu => ?_
    rwa [atCoin_congr] at hu
  have heldV (h : ¬ (c.f = 0 ∧ 16 < c.len)) : (do
      let e ← Array.index_usize x.chunk 1#usize
      check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.v.deref lam.deref e) ⦃ u => Coins u.val ((List.range d.len).map d.v) ⦄ := by
    step with a1 as ⟨e, he⟩
    refine WP.spec_mono ((hFo.2.2.2 x.v.deref _ e _ (by rw [deref_val]; exact (hk.vecs h).2) (by simp) he).1 lam.deref
      (by rw [deref_val]; exact hlam)) fun u hu => ?_
    rwa [atCoin_congr] at hu
  have read (f0 : c.f = 0) (k : 16 < c.len) : check.first_at_coin F x.log x.gamma lam.deref ⦃ u => Coins u.val ((List.range d.len).map d.u) ⦄ ∧
      check.at_coin U32.Insts.Gyre_helpedCheckEntry F x.log.ys.deref lam.deref 0#u32 ⦃ u => Coins u.val ((List.range d.len).map d.v) ⦄ := by
    obtain ⟨γ, g1, g2, g3⟩ := hk.read f0 k
    have lo : loOf c.len = 1 := if_pos k
    simp only [hd, Claim.next, Claim.a, Claim.b, if_pos k, g2, g3, lo, deref_eq x.log.ys]
    rw [lo] at hF hlam
    generalize chunksOf c.len = K at hF hlam ⊢
    rw [hk.first f0] at hF ⊢
    exact (((hC ‹_›).2.2.2 _ _ hk.log hk.shows hk.pairs _ _ g1).2.2 _ F hF).2 lam.deref ρ (by rw [deref_val]; exact hlam)
  have both : ∃ u v : alloc.vec.Vec _, Coins u.val ((List.range d.len).map d.u) ∧ Coins v.val ((List.range d.len).map d.v) ∧
      (if f' = 0#usize then do
        let v1 ← if i = x.plan.len then do
            let e1 ← Array.index_usize x.chunk 0#usize
            check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.u.deref lam.deref e1
          else check.first_at_coin F x.log x.gamma lam.deref
        ok (x.chunk, decide (i = x.plan.len), v1)
      else do
        let e1 ← Array.index_usize x.chunk 0#usize
        let u1 ← check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.u.deref lam.deref e1
        ok (x.chunk, decide (i = x.plan.len), u1)) = ok (x.chunk, decide (i = x.plan.len), u) ∧
      (if f' = 0#usize then do
        let v2 ← if decide (i = x.plan.len) = true then do
            let e1 ← Array.index_usize x.chunk 1#usize
            check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.v.deref lam.deref e1
          else do
            let s2 ← check.first_right x.log
            check.at_coin U32.Insts.Gyre_helpedCheckEntry F s2 lam.deref 0#u32
        ok (x.chunk, decide (i = x.plan.len), v2)
      else do
        let e1 ← Array.index_usize x.chunk 1#usize
        let v2 ← check.at_coin extension.Ext16.Insts.Gyre_helpedCheckEntry F x.v.deref lam.deref e1
        ok (x.chunk, decide (i = x.plan.len), v2)) = ok (x.chunk, decide (i = x.plan.len), v) := by
    by_cases k : c.f = 0 ∧ 16 < c.len
    · obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists (read k.1 k.2).1
      obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (read k.1 k.2).2
      have f0 : f' = 0#usize := by have := k.1; scalar_tac
      have ne : ¬ i = x.plan.len := fun h => e.1 h k.2
      exact ⟨u, v, hu, hv, by simp only [f0, ne, if_true, if_false, eu, bind_tc_ok],
        by simp only [f0, ne, if_true, decide_false, Bool.false_eq_true, if_false, check.first_right, ev, bind_tc_ok]⟩
    · obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists (heldU k)
      obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (heldV k)
      refine ⟨u, v, hu, hv, ?_, ?_⟩
      · split
        · rw [if_pos (e.2 fun h => k ⟨by rw [← ef]; scalar_tac, h⟩), eu, bind_tc_ok]
        · rw [← bind_assoc, eu, bind_tc_ok]
      · split
        · rw [if_pos (decide_eq_true (e.2 fun h => k ⟨by rw [← ef]; scalar_tac, h⟩)), ev, bind_tc_ok]
        · rw [← bind_assoc, ev, bind_tc_ok]
  obtain ⟨u, v, hU, hV, eU, eV⟩ := both
  rw [eU]
  simp only [uncurry, bind_tc_ok]
  rw [eV]
  simp only [uncurry, bind_tc_ok, decide_eq_true_eq]
  split
  · have k := e.1 ‹_›
    rw [if_neg k] at n1
    have one : d.len = 1 := by simp [hd, Claim.next, entries, loOf, k]
    rw [one] at hU hV
    step with no_lists x.m hk.core.m as ⟨el, hel⟩
    step with sealed_stage as ⟨s, hs⟩
    step with macs_spec I hX _ s (show Core O w { x with dg := dg, step := .Sealed, u := u, v := v, z := z, last_coin := ρ' } from
      { hk.core with }) { hn' with } as ⟨t, ht⟩
    step with route_reply hk.core.valid hel small_nil ht as ⟨rep, hrep⟩
    rw [speak_echo n1]
    rw [hs] at hrep
    refine ⟨_, rfl, hrep, ⟨τ, τ', cv, l, a, d.u 0, d.v 0, d.z, ρ, { hk' with core := { hk.core with }, named := { hn' with } }, hU, hV, hz,
      by simp only [h2]; exact r4 k, hρ, lc, ?_⟩, by simp⟩
    simp only [h2]; exact n1
  · have k : 16 < c.len := not_not.1 fun k => ‹¬ _› (e.2 k)
    rw [if_pos k] at n1
    obtain ⟨-, -, -, f4, -⟩ := sched_facts hk.sched hk.fuel
    obtain ⟨g0, g1, g2, g3, g4, -⟩ := f4 k
    have dl : d.len = (c.len + 15) / 16 := by simp [hd, Claim.next, entries, loOf, chunksOf, k]
    have df : d.fuel + 1 = c.fuel := by simp only [hd, Claim.next]; omega
    have r := hk.random; have s := hk.cover; have ln := hk.len
    have st' : c.start = c.i := if_pos k
    step as ⟨f1, h1⟩
    refine fold_shows_spec (x := { x with dg := dg, u := u, v := v, z := z }) (cv := cv) (c := d) hC ?_ ⟨by rw [df, dl]; exact g2, by omega, by rw [df, dl]; exact g1, ?_, ?_,
      fun h => absurd h (Nat.succ_ne_zero _), fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨hU, hV⟩, hz⟩ ?_ h2 hk.at_cover
      (u1.trans hu) (by rw [e1, he]; show _ = 2 + (c.f + 1); omega) (by rw [Claim.plan, df]; exact n1) f1 (by show _ = c.f + 1; omega)
    · exact { hk' with core := { hk.core with }, named := { hn' with } }
    · rw [df, dl]; rw [g3, g4, Nat.succ_mul] at r; simp only [hd, Claim.next]; omega
    · rw [df, dl]; rw [g3] at s; simp only [hd, Claim.next]; omega
    · have := hk.chunk; rwa [Claim.a, Claim.b, if_pos k, if_pos k] at this
end Refine.GyreHelpedBatch
