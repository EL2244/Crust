import Refine.GlazeEngine.Proof.Gadgets
/-! # Stage 0 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p : program.Program} {g : gates.Gates} {c : ℕ}
omit X in
theorem round_zero (F : Fits r) : round r 0 = (List.range 3).flatMap (fun l => line r (key true l)) ++ line r (twin (bit (r.n - 3 - 0)) 0) ++
    line r (twin (index 2) 0) := by
  have := F.2.1
  rw [round_eq, Glaze.Game.OnEngine.opens, if_pos rfl, if_pos (by omega), if_neg (by omega)]
  simp [List.flatMap_map]
/-- The inverse roots of all signs. -/
theorem all_roots (C : Core r g) (st : St r R p [] 0 c) (hc : c + 2 ^ 23 < 2 ^ 31) (a : Roots r R p g 0) {n : Usize} (hn : n.val = r.n + 7) :
    gates.Gates.start_loop0 ⟨0#usize, n⟩ g p true ⦃ y => Quiet R p y.2.1 (2 ^ 22) ∧ Roots r R y.2.1 y.1 (r.n + 7) ∧
      y.1 = { g with inverses := y.1.inverses, stored := y.1.stored } ∧ (y.2.2 = true ↔ Rooted r R.vals) ⦄ := by
  have := C.short
  let ok' (s : Sign) := ∀ k < r.A, root (Function.uncurry (squares r R.vals) (r.square k s)) ≠ 0
  unfold gates.Gates.start_loop0
  refine index_loop _ (fun i (y : gates.Gates × program.Program × Bool) => Quiet R p y.2.1 (2 ^ 17 * i) ∧ Roots r R y.2.1 y.1 i ∧
      y.1 = { g with inverses := y.1.inverses, stored := y.1.stored } ∧ (y.2.2 = true ↔ ∀ s ∈ signs r.n, signNo r s < i → ok' s))
    _ _ _ _ (by simp) ⟨Step.refl st.good, a, rfl, by simp⟩ (fun i it it' ⟨g1, p1, b⟩ hi e ⟨q, a1, e1, hb⟩ => ?_) fun it it' ⟨g1, p1, b⟩ e ⟨q, a1, e1, hb⟩ => ?_
  · have C1 : Core r g1 := by dsimp only at e1; rw [e1]; exact ⟨C.1, C.2, C.3, C.4⟩
    simp only [gates.Gates.start_loop0.body, e, bind_tc_ok]
    refine spec_bind (sign_at_spec C1 (hn ▸ hi)) fun s ⟨hs, no⟩ => ?_
    refine spec_bind (roots_at C1 (st.after q) (by omega) hs no a1) fun ⟨b', g2, p2⟩ ⟨q2, a2, e2, hb2⟩ =>
      spec.ret ⟨_, rfl, Quiet.then q q2 (by omega), a2, by dsimp only at e1 e2 ⊢; rw [e2, e1], ?_⟩
    dsimp only at hb hb2 ⊢
    rw [Bool.and_eq_true, hb, hb2]
    refine ⟨fun ⟨x, y⟩ t ht lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (x t ht) fun c => ?_, fun x => ⟨fun t ht lt => x t ht (by omega), x _ hs (by omega)⟩⟩
    obtain rfl : t = signOf s := by
      rw [← no] at c
      rcases t with i | i <;> cases s <;> simp only [signOf, signNo, bit_mem_signs, index_mem_signs, bit.injEq, index.injEq, reduceCtorEq] at * <;> omega
    exact y
  · simp only [gates.Gates.start_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, q.weaken (by omega) le_rfl, hn ▸ a1, e1,
      hb.trans ⟨fun x k hk s hs => x s hs (hn ▸ signNo_lt hs) k hk, fun x s hs _ k hk => x k hk s hs⟩⟩
/-- The differences of the keys open. -/
theorem all_links (C : Core r g) (st : St r R p [] 0 c) (hc : c + 2 ^ 23 < 2 ^ 31) : gates.Gates.start_loop1 ⟨0#usize, 3#usize⟩ g p ⦃ y =>
    Go r R p y.2 [] ((List.range 3).flatMap fun l => line r (key true l)) 0 c (2 ^ 21) ∧ y.1 = { g with links := y.1.links } ∧
      ∀ l < 3, ∃ o ∈ y.1.links.val[l]?, o.first.val = number r (key true l, 0) ⦄ := by
  have F := C.placed.fits; have := few F
  have whole : round r 0 <+: order r := by simpa [before] using before_prefix (r := r) (s := 1) (by omega)
  unfold gates.Gates.start_loop1
  refine index_loop _ (fun i (y : gates.Gates × program.Program) => Go r R p y.2 [] ((List.range i).flatMap fun l => line r (key true l)) 0 c (2 ^ 19 * i) ∧
      y.1 = { g with links := y.1.links } ∧ ∀ l < i, ∃ o ∈ y.1.links.val[l]?, o.first.val = number r (key true l, 0))
    _ _ _ _ (by simp) ⟨st.quiet (Step.refl st.good), rfl, by simp⟩ (fun i it it' ⟨g1, p1⟩ hi e ⟨go, e1, hl⟩ => ?_) fun it it' ⟨g1, p1⟩ e ⟨go, e1, hl⟩ => ?_
  · have hi : i.val < 3 := by simpa using hi
    have C1 : Core r g1 := by dsimp only at e1; rw [e1]; exact ⟨C.1, C.2, C.3, C.4⟩
    have next : ([] ++ (List.range i.val).flatMap fun l => line r (key true l)) ++ line r (key true i.val) <+: order r := by
      refine .trans ?_ whole
      rw [round_zero F, List.nil_append, List.append_assoc _ _ (line r (twin (index 2) 0))]
      refine .trans ?_ (List.prefix_append ..)
      interval_cases i.val <;> simp [List.range_succ]
    simp only [gates.Gates.start_loop1.body, e, bind_tc_ok]
    refine spec_bind (keys_at C1 go.st (by omega) false hi) fun ⟨u, p2⟩ ⟨q2, hu⟩ => ?_
    refine spec_bind (keys_at C1 (go.st.after q2) (by omega) true hi) fun ⟨v, p3⟩ ⟨q3, hv⟩ => ?_
    have q := Quiet.then q2 q3 le_rfl
    have s3 := go.st.after q
    have fu := s3.fresh F (x := key false i.val) hi (hu.mono q3.toLater)
    refine spec_bind (open_masked_spec s3.good fu.1 fu.2 (s3.unused F next hv) (s3.room (by omega))) fun ⟨o, p4⟩ ⟨q4, o1, _⟩ => ?_
    have eq : ((List.range r.A).map fun k => val r ((wires r R.vals k).x (key false i.val)) - cell (addr r k (key true i.val))) =
        (line r (key true i.val)).map (val r ∘ masked r R.vals) := by
      rw [line, List.map_map]
      exact List.map_congr_left fun k hk => by
        simp only [Function.comp, masked, Wires.carried, map_sub, val_x F (List.mem_range.1 hk) (x := key true i.val) hi]
    refine spec_bind (Array.update_spec _ _ _ (by simpa using hi)) fun a ha => spec.ret ⟨_, rfl, ?_, by dsimp only at e1 ⊢; rw [e1], fun l lt => ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (go.trans (go.st.before q (s3.step (eq ▸ q4)) le_rfl)).weaken (by omega)
    · dsimp only at hl o1 ⊢
      rw [ha, Array.set_val_eq, List.getElem?_set]
      split_ifs with c c'
      · exact ⟨_, rfl, by rw [← c, (line_at (V := R.vals) F next F.1).1, o1, Nat.add_zero]; exact s3.count⟩
      · exact absurd (by simpa using hi) c'
      · exact hl l (by omega)
  · simp only [gates.Gates.start_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, go.weaken (by simp), e1, hl⟩
omit X in
theorem ix (i : Usize) (hi : i.val < 3) : (Array.make 3#usize [place.Sign.Index 0#usize, .Index 1#usize, .Index 2#usize]).index_usize i ⦃ s =>
    signOf s = index i.val ⦄ := by
  obtain rfl | rfl | rfl : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
  all_goals exact spec.ret rfl
omit X in
theorem less {x y : Usize} (h : y.val ≤ x.val) : x - y ⦃ z => z.val = x.val - y.val ⦄ := by step as ⟨z, hz⟩; exact hz
omit X in
theorem chain_zero (w : Wires) {q : Fp} (eq : q = (1 + (r.far / (3 * 2 ^ 37) - r.n)) / 4) : val r (w.chain r.n r.far 0) =
    (2⁻¹ + q) • val r 1 + (((2⁻¹ + q) * w.inv (bit (r.n - 2))) • val r (w.x (source (bit (r.n - 2)))) + ((q * w.inv (bit (r.n - 1))) •
      val r (w.x (source (bit (r.n - 1)))) + ((q * (w.inv (bit (r.n - 2)) * w.inv (bit (r.n - 1)))) •
        val r (w.xx (source (bit (r.n - 2))) (source (bit (r.n - 1)))) + 0))) := by
  rw [Wires.chain, ← eq, Wires.sign, Wires.sign, Wires.both]
  generalize 2⁻¹ + q = u
  simp only [map_add, map_smul, smul_add, smul_smul, add_zero, add_assoc]
theorem start_spec (C : Core r g) (st : St r R p [] 0 (cost 0)) (a : Roots r R p g 0) :
    g.start p ⦃ y => if Rooted r R.vals then y.1 = .Ok () ∧ Go r R p y.2.2 [] (round r 0) 0 (cost 0) (2 ^ 26) ∧ Core r y.2.1 ∧ y.2.1.stage = g.stage ∧
      Roots r R y.2.2 y.2.1 (r.n + 7) ∧ Chain r R y.2.2 y.2.1 1 ∧
      (∀ l < 3, ∃ o ∈ y.2.1.links.val[l]?, o.first.val = number r (key true l, 0)) ∧ Three r R y.2.2 y.2.1
      else y.1 = .Err .OpenedValue ⦄ := by
  have F := C.placed.fits; have := few F; have A := C.placed.attempts; have N := C.placed.chain; have := C.short; have n3 := F.2.1
  have c0 : cost 0 = 2 ^ 26 := Nat.mul_one _
  have whole : round r 0 <+: order r := by simpa [before] using before_prefix (r := r) (s := 1) (by omega)
  rw [round_zero F] at whole ⊢
  unfold gates.Gates.start place.INDEX
  step as ⟨n, hn⟩
  refine spec_bind (all_roots C st (by omega) a (by omega)) fun ⟨g1, p1, b⟩ ⟨q1, a1, e1, hb⟩ => ?_
  dsimp only at q1 a1 e1 hb ⊢
  have check : error.check .OpenedValue b = ok (if b then .Ok () else .Err .OpenedValue) := by cases b <;> simp [error.check, ct.open]
  simp only [Std.uncurry_apply_pair, check, bind_tc_ok]
  cases b
  · simp [show ¬ Rooted r R.vals by simpa using hb, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have C1 : Core r g1 := by rw [e1]; exact ⟨C.1, C.2, C.3, C.4⟩
  simp only [if_pos (hb.1 rfl), if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (all_links C1 (st.after q1) (by omega)) fun ⟨g2, p2⟩ ⟨go2, e2, links⟩ => ?_
  dsimp only at go2 e2 links ⊢
  have C2 : Core r g2 := by rw [e2]; exact ⟨C1.1, C1.2, C1.3, C1.4⟩
  have a2 : Roots r R p2 g2 (r.n + 7) := by have := a1.mono go2.later; rw [e2]; exact ⟨this.1, this.2⟩
  replace go2 := st.before q1 go2 (f := 2 ^ 23) (by omega)
  have s2 := go2.st
  refine spec_bind (top_spec (by omega) C2.far.1) fun f hf => spec_bind (fp_add fp_one hf) fun f1 h1 => spec_bind half_spec fun f2 h2 =>
    spec_bind (fp_mul h1 h2) fun f3 h3 => spec_bind half_spec fun f4 h4 => spec_bind (fp_mul h3 h4) fun q hq => ?_
  rw [C2.far.2, N] at hq
  obtain ⟨q', eq, hq⟩ : ∃ q' : Fp, q' = (1 + (r.far / (3 * 2 ^ 37) - r.n)) / 4 ∧ Word q q' :=
    ⟨_, by rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, show (2 * 2 : Fp) = 4 by norm_num], hq⟩
  refine spec_bind (less (show 2 ≤ _ by omega)) fun i1 e₁ => spec_bind (less (show 1 ≤ _ by omega)) fun i2 e₂ => ?_
  have b1 : signOf (.Chain i1) = bit (r.n - 2) := by rw [signOf, e₁, N]; rfl
  have b2 : signOf (.Chain i2) = bit (r.n - 1) := by rw [signOf, e₂, N]; rfl
  refine spec_bind (product_call C2 s2 a2 (by omega) (by rw [b1, b2]; exact paired_last n3)) fun ⟨⟨w, k⟩, p3⟩ ⟨q3, both⟩ => ?_
  have s3 := s2.after q3
  refine spec_bind (ones_spec s3.good.toFormed (by omega)) fun o ⟨ho, ro⟩ => spec_bind half_spec fun f5 h5 => spec_bind (fp_add h5 hq) fun f6 h6 =>
    spec_bind (factor_number R p3 0 r.A h6) fun f7 h7 => spec_bind half_spec fun f8 h8 => spec_bind (fp_add h8 hq) fun f9 h9 => ?_
  rw [A, s3.unit] at ho
  refine spec_bind (signed_at C2 s3 (a2.mono q3.toLater) (by omega) (by rw [b1]; simp; omega) h9) fun ⟨x, p4⟩ ⟨q4, hx⟩ => ?_
  refine spec_bind (signed_at C2 (s3.after q4) (a2.mono (q3.toLater.trans q4.toLater)) (by omega) (by rw [b2]; simp; omega) hq) fun ⟨y, p5⟩ ⟨q5, hy⟩ => ?_
  have q35 := Quiet.then q4 q5 le_rfl
  have both := both.mono q35.toLater
  refine spec_bind (factor_stored R 0 hq both.2.2) fun f10 h10 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (sum_spec (s3.after q35) F (by omega) (.cons (InputIs.mono (y := (_, _)) ⟨ho, ro, h7⟩ q35.toLater) (.cons (hx.mono q5.toLater) (.cons hy
    (.cons (b := (_, _)) ⟨both.1, both.2.1, h10⟩ .nil)))) ⟨Nat.succ_pos _, by show 4 ≤ 8; omega⟩) fun ⟨ch, p6⟩ ⟨q6, hch, rch⟩ => ?_
  have q26 := Quiet.then q3 (Quiet.then q35 q6 le_rfl) (e := 2 ^ 20) (by omega)
  refine spec_bind (less (show 3 ≤ _ by omega)) fun i5 e₅ => ?_
  have a6 := a2.mono q26.toLater
  refine spec_bind (chain_step_at (g := { g2 with next_bit := some i5, chain := ch }) ⟨C2.1, C2.2, C2.3, C2.4⟩ (s2.after q26) ⟨a6.1, a6.2⟩ (by omega) (d := 0)
    ⟨by rw [if_pos (by omega), Option.map_some, e₅, N]; rfl, hch.congr fun k _ => ?_⟩ (fun _ => rch)
    (by rw [if_pos (by omega), List.nil_append]; exact (List.prefix_append ..).trans whole)) fun ⟨g3, p7⟩ ⟨go7, ch7, e3⟩ => ?_
  · beta_reduce
    rw [Nat.zero_min, chain_zero _ eq, b1, b2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [if_pos (by omega)] at go7
  dsimp only at go7 ch7 e3 ⊢
  have l7 := go7.later
  replace go7 := go2.trans (s2.before q26 go7 (f := 2 ^ 22) (by omega))
  have C3 : Core r g3 := by rw [e3]; exact ⟨C2.1, C2.2, C2.3, C2.4⟩
  have a7 : Roots r R p7 g3 (r.n + 7) := by have := a6.mono l7; rw [e3]; exact ⟨this.1, this.2⟩
  have s7 := go7.st
  refine spec_bind (ix _ (by decide)) fun t0 h0 => spec_bind (ix _ (by decide)) fun t1 h1 => ?_
  refine spec_bind (product_call C3 s7 a7 (by omega) (by rw [h0, h1]; exact paired_base (by decide) (by decide))) fun ⟨⟨w01, i01⟩, p8⟩ ⟨q8, b01⟩ => ?_
  refine spec_bind (ix _ (by decide)) fun t0' h0' => spec_bind (ix _ (by decide)) fun t2 h2 => ?_
  refine spec_bind (product_call C3 (s7.after q8) (a7.mono q8.toLater) (by omega) (by rw [h0', h2]; exact paired_base (by decide) (by decide)))
    fun ⟨x02, p9⟩ ⟨q9, b02⟩ => ?_
  have q79 := Quiet.then q8 q9 le_rfl
  refine spec_bind (ix _ (by decide)) fun t1' h1' => spec_bind (ix _ (by decide)) fun t2' h2' => ?_
  refine spec_bind (product_call C3 (s7.after q79) (a7.mono q79.toLater) (by omega) (by rw [h1', h2']; exact paired_base (by decide) (by decide)))
    fun ⟨x12, p10⟩ ⟨q10, b12⟩ => ?_
  rw [h0, h1] at b01; rw [h0', h2] at b02; rw [h1', h2'] at b12
  have q710 := Quiet.then q79 q10 le_rfl
  replace b01 := b01.mono (q9.toLater.trans q10.toLater)
  refine spec_bind (factor_stored R 0 fp_one b01.2.2) fun f11 h11 => ?_
  refine spec_bind (sum_spec (s7.after q710) F (by omega) (.cons (b := (_, _)) ⟨b01.1, b01.2.1, h11⟩ .nil) (by simp)) fun ⟨s01, p11⟩ ⟨q11, h01, r01⟩ => ?_
  have q711 := Quiet.then q710 q11 (e := 2 ^ 21) (by omega)
  refine spec_bind (ix _ (by decide)) fun t ht => ?_
  have a11 := a7.mono q711.toLater
  refine spec_bind (by_sign_at (g := { g3 with pairs := _ }) ⟨C3.1, C3.2, C3.3, C3.4⟩ (s7.after q711) ⟨a11.1, a11.2⟩ (by omega) (s := t) (j := 0#usize)
    (by rw [ht]; exact whole) (h01.congr fun k _ => ?_) r01) fun ⟨tr, p12⟩ ⟨go12, htr⟩ => spec.ret ?_
  · rw [ht]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    exact (map_smul ..).symm
  rw [ht] at go12 htr
  have l12 := q711.toLater.trans go12.later
  have a12 := a7.mono l12
  have c12 := ch7.mono l12
  refine ⟨rfl, (go7.trans (s7.before q711 go12 le_rfl)).weaken (by omega), ⟨C3.1, C3.2, C3.3, C3.4⟩, by rw [e3, e2, e1], ⟨a12.1, a12.2⟩, ⟨c12.1, c12.2⟩,
    by rw [e3]; exact links, ⟨_, _, _, rfl, b01.mono (q11.toLater.trans go12.later),
      b02.mono (q10.toLater.trans (q11.toLater.trans go12.later)), b12.mono (q11.toLater.trans go12.later)⟩, htr⟩
end Refine.GlazeEngine.Prog
