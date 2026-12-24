import Refine.FrazilRobust.Proof.Safe.Plans.Rows
/-! # The plan of the run for u -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngineFirm.Builder (rings inSlot bySlot linesOf groups singles eights Single fewest counts stands standing openRound commitRound taking
  tallied onFirm)
open Refine.SeedEngine.Batch.Build (upto cuts Binary Makes)
open Refine.SeedEngine.Batch.Full (least)
open frazil_robust.batch (Row)
open Refine.FrazilRobust (inSlotOf crew openedOut IsSource Robust)
open Refine.FrazilRobust.Proof (RunPlan)
open Refine.SeedEngineFirm (firmBits)
variable {g : frazil.key.Group} {t : seed_engine.keys.Terms} {U : U32} {s : frazil_robust.items.Source} {c : Program} {n a : ℕ} {rs : List Row}

theorem later_self {α : Type} {k} {f : α → α} {v : alloc.vec.Vec α} (h : ∀ i (hi : i < v.val.length), k ≤ i → f v.val[i] = v.val[i]) : Full.later k f v = v := by
  rw [Full.later, show v.val.mapIdx _ = v.val from List.ext_getElem (by simp) fun i _ b => by rw [List.getElem_mapIdx]; split; exacts [h i b ‹_›, rfl]]
  exact Frazil.Batch.toVec_self v
theorem run_start (E : Engine) (W : Words64) (S : Seats t U) : ∃ c₀ c₁ c₂ c, seed_engine.program.firm.Program.firm_run t U = ok c₀ ∧
    Program.check_ring c₀ 17#usize = ok c₁ ∧ seed_engine.program.runs.Program.named c₁ 0#usize 0#usize = ok c₂ ∧ Program.pack c₂ true = ok c ∧
    RSt t U [] c 6 0 ∧ c.plan.nodes.val = [] := by
  have B0 : Built (SeedEngineFirm.Builder.run t U) 0 := .run t U _ S.1 (by norm_num)
  have o1 : (Call.old (.first (.checkRing 17#usize))).Ok (SeedEngineFirm.Builder.run t U) := by simp [Call.Ok, Build.Call.Ok]
  have B1 := Built.call (m := 1) _ B0 o1 le_rfl (by norm_num)
  have B2 := Built.call (m := 5) (.old (.named 0#usize 0#usize)) B1 trivial (by simp [Call.cost, Call.adds]) (by norm_num)
  have B3 := Built.call (m := 6) (.old (.pack true)) B2 trivial le_rfl (by norm_num)
  have l : (Full.later (vec ([] : List Bool)).val.length (fun L : Line => { L with «name» := 0#usize }) (vec [])).val = [] := by rw [later_self (by simp), nil_val]
  refine ⟨_, _, _, _, (E.starts W t U S.1).2.1, (made E W _).checkRing _ ⟨_, B0, o1, by norm_num [Call.cost, Full.Call.cost, Build.Call.cost]⟩,
    (E.later W _).2.2.2.2.2.2.2.1 _ _ ⟨_, B1, trivial, by simp [Call.cost, Call.adds]⟩, (E.getters.2.1 _ _).2, ⟨⟨_, le_rfl, B3⟩,
    ⟨need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨by simpa [SeedEngineFirm.Builder.run, SeedEngineFirm.Builder.among] using S.2, by decide⟩, rfl, by decide⟩,
      fun L m => absurd (List.mem_of_mem_drop m) (by erw [nil_val]; simp)⟩, ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨nil_val, nil_val, nil_val⟩, ⟨rfl, rfl⟩,
      ⟨(vec_val (by erw [nil_val, nil_val]; simp)).trans (by erw [nil_val, nil_val]; rfl), rfl⟩, _, rfl, nil_val, nil_val, rfl, rfl⟩, nil_val⟩,
    by erw [nil_val, nil_val, nil_val, l]; simp, by erw [nil_val]; simp, by erw [nil_val]; simp, by erw [l]; simp, by erw [nil_val]; simp, fun u hu => absurd hu (by erw [nil_val]; simp)⟩, nil_val⟩
/-- The check of a run takes lines of the program. -/
theorem tally_eq (h : RSt t U rs c n a) (hr : rs.length ≤ 11) {b : Usize} : ∃ lines F e, c.plan.firm = some F ∧
    SeedEngineFirm.Builder.tally 1#usize 1#usize (SeedEngineFirm.Builder.append 1#usize b c) = tallied lines 1 e ∧
    e = { c with plan.firm := some { F with appended := (1#usize, b) }, growth.covered := e.growth.covered, refused := !decide (0 < b.val) } ∧
    e.growth.covered.val.length = rs.length ∧ lines.Nodup ∧ ∀ i, i ∈ lines ↔ i < rs.length ∧ standing c.plan i ≤ 1 := by
  obtain ⟨-, -, ⟨-, -, run⟩, -, ⟨-, nm⟩, ⟨cov, -⟩, F, hF, tal, -, -, ap⟩ := h.ok.2.1
  have ll := h.sizes.2.2.2.1
  have e1 : Full.settle (SeedEngineFirm.Builder.append 1#usize b c) = { c with
      plan.firm := some { F with appended := (1#usize, b) }, growth.covered := vec (.replicate rs.length false), refused := !decide (0 < b.val) } := by
    unfold Full.settle
    rw [need_of fun L m => by obtain ⟨-, -, _, -, -, q⟩ := h.parts.2.2.1 L (List.mem_of_mem_drop m); simp [q],
      later_self fun i hi _ => by erw [nm, ← (h.parts.2.2.1 _ (List.getElem_mem hi)).1.2.2.2.2]]
    simp [SeedEngineFirm.Builder.append, onFirm, Build.need, hF, cov, ll, run, ap, h.ok.1]
  have v : (vec (List.replicate rs.length false)).val = _ := vec_val (by simp; omega)
  refine ⟨_, F, _, hF, by
    unfold SeedEngineFirm.Builder.tally
    rw [e1]
    dsimp only
    rw [need_of ⟨run, fun _ => by simp [SeedEngineFirm.tallies, tal]⟩]; rfl, rfl, by erw [vec_val (by simp [v]; omega)]; simp [v],
    (List.nodup_range.filter _).filter _, fun i => ?_⟩
  simp only [SeedEngineFirm.Builder.uncovered, Full.uncovered, Full.everyLine, List.mem_filter, List.mem_range, decide_eq_true_eq, ll, v, nm]
  exact ⟨fun q => ⟨q.1.1, q.2⟩, fun q => ⟨⟨q.1, by simp [q.1], (h.parts.2.2.1 _ (bang_mem (ll ▸ q.1))).1.2.2.2.2⟩, q.2⟩⟩
theorem taking_run (h : RSt t U rs c n a) {lines R} {e : Program} (hl : ∀ i ∈ lines, i < rs.length) (p : e.plan.lines = c.plan.lines ∧ e.plan.ties = c.plan.ties ∧ e.wide = c.wide)
    (m : R ∈ taking e.plan lines (rings e)) : R = (.Z 17#usize, .L 17#usize, 256) ∧ lines ≠ [] := by
  obtain ⟨a, b⟩ := List.mem_filter.1 m
  rcases of_decide_eq_true b with b | ⟨i, b, -⟩
  · obtain ⟨i, z⟩ := List.exists_mem_of_ne_nil _ b
    obtain ⟨x, -, y⟩ := mem_linesOf.1 z
    rw [line, p.1, (h.parts.2.2.1 _ (bang_mem (h.sizes.2.2.2.1 ▸ hl i x))).1.1] at y
    refine ⟨?_, List.ne_nil_of_mem x⟩
    rcases ring_cases a with rfl | rfl | rfl | rfl
    iterate 3 simp [Likes, Binary] at y
    rw [p.2.2, h.ok.2.1.2.2.2.2.1.1]; rfl
  · simp [p.2.1, h.ok.2.1.2.2.2.1.1] at b
theorem wordCount_le {m k : ℕ} (hm : 0 < m) (ring) : SeedEngineFirm.wordCount m ring k ≤ 256 * k := by
  have := Nat.div_le_self (k * 256) m
  have : Check.upto k m ≤ k := Build.Code.Rows.upto_le hm
  unfold SeedEngineFirm.wordCount; split <;> omega

variable (E : Engine) (W : Words64) (hp : Robust g.profile) (ht : Valid t) (hs : Frazil.Serves t g.profile) (h : IsSource g s)
include E W hp ht hs h
/-- The calls up to the check. -/
theorem rows_run : ∃ rs c, RSt t s.birth.preparers rs c (2 ^ 27) (2 ^ 15) ∧
    List.Forall₂ (fun k => RowAt c.plan (inSlotOf s.order.attempts.val s.slots.val k)) (List.range (min s.slots.val s.order.attempts.val)) rs ∧
    let d := SeedEngineFirm.Builder.append 1#usize (word ((s.order.attempts.val + 7) / 8)) c; let y := SeedEngineFirm.Builder.tally 1#usize 1#usize d
    Built y.2 (2 ^ 28) ∧ openedOut t s = seed_engine.program.runs.Program.grow y.2 >>= fun z => match z.1 with
      | .Err e => pure (.Err e)
      | .Ok G => pure (.Ok (⟨Frazil.Script.vec rs, y.1⟩, G)) := by
  obtain ⟨S, k0, k1, k2, -⟩ := seats hp ht hs h
  have o1 := h.body.1.1
  obtain ⟨c₀, c₁, c₂, c, e0, e1, e2, e3, st, z⟩ := run_start E W S
  obtain ⟨⟨rs, d⟩, ex, s1, -, r1⟩ := spec_imp_exists (rows_go E W S rfl o1 (List.range (min s.slots.val s.order.attempts.val)) st (by simp [z]) (by simp; omega)
    (fun k m => by have := List.mem_range.1 m; omega) (by simp; omega))
  have le : ((List.range (min s.slots.val s.order.attempts.val)).map (inSlotOf s.order.attempts.val s.slots.val)).sum ≤ s.order.attempts.val :=
    (((List.range_sublist.2 (min_le_left ..)).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (inSlot_sum (by omega) (by omega)).le
  obtain ⟨j, hj, B⟩ := s1.built
  rw [List.length_range] at hj
  have v : (word ((s.order.attempts.val + 7) / 8)).val ≤ 16 := (wval_le _).trans (by omega)
  have B1 := Built.call (m := 2 ^ 27 + 18) (.append 1#usize (word ((s.order.attempts.val + 7) / 8))) B trivial (by simp [Call.cost]; omega) (by norm_num)
  refine ⟨rs, d, ⟨⟨j, by omega, B⟩, s1.ok, ⟨s1.sizes.1, s1.sizes.2.1, s1.sizes.2.2.1, s1.sizes.2.2.2.1, s1.sizes.2.2.2.2.trans (by omega)⟩, s1.parts⟩, r1,
    .call (.tally 1#usize 1#usize) B1 trivial (by simp [Call.cost, Call.adds]) (by norm_num), ?_⟩
  unfold openedOut
  rw [show Frazil.Script.set (crew s) = _ from set_self _, e0, bind_tc_ok, e1, bind_tc_ok, e2, bind_tc_ok, e3, bind_tc_ok, ex, bind_tc_ok]
  erw [(E.firm W d).2.2.2.1 _ (word _) ⟨j, B, trivial, by simp [Call.cost]; omega⟩, bind_tc_ok,
    (E.firm W _).2.2.2.2.1 _ _ ⟨_, B1, trivial, by simp [Call.cost, Call.adds]⟩, bind_tc_ok]
  rfl
theorem unopened_out (h0 : s.order.attempts.val = 0) : openedOut t s = ok (.Err .Order) := by
  obtain ⟨rs, c, st, r1, B, e⟩ := rows_run E W hp ht hs h
  obtain rfl : rs = [] := by simpa [h0] using r1
  obtain ⟨lines, F, d, -, e1, e2, -, -, e3⟩ := tally_eq st (by simp) (b := word ((s.order.attempts.val + 7) / 8))
  have tk : taking d.plan lines (rings d) = [] := List.eq_nil_iff_forall_not_mem.2 fun R m =>
    (taking_run st (fun i m => ((e3 i).1 m).1) (by rw [e2]; exact ⟨rfl, rfl, rfl⟩) m).2 (List.eq_nil_iff_forall_not_mem.2 fun i m => by simpa using ((e3 i).1 m).1)
  rw [e1] at B e
  have q : (tallied lines 1 d).2.refused = true ∧ (tallied lines 1 d).2.plan.steps.val = [] := by
    unfold tallied
    simp only [tk]
    exact ⟨by simp [onFirm, Build.need, pure, StateT.pure], by rw [e2]; exact List.length_eq_zero_iff.1 st.sizes.2.1⟩
  generalize (tallied lines 1 d) = y at B e q
  rw [e, (E.later W _).2.2.2.2.2.2.2.2.2.2.2 ⟨_, B, trivial, by simp [Call.cost, q.2]⟩, bind_tc_ok, SeedEngineFirm.Builder.grow, if_pos]
  · rfl
  unfold SeedEngineFirm.Builder.widened
  split <;> simp [SeedEngineFirm.Builder.tested, Full.place, Full.settle, Build.need, onFirm, q.1]
theorem opened_out (h0 : 0 < s.order.attempts.val) : ∃ O G, openedOut t s = ok (.Ok (O, G)) ∧ RunPlan t s O G := by
  obtain ⟨S, k0, k1, k2, -⟩ := seats hp ht hs h
  have o1 := h.body.1.1
  obtain ⟨rs, c, st, r1, B, e⟩ := rows_run E W hp ht hs h
  have rl : 0 < rs.length ∧ rs.length ≤ 11 := by rw [← r1.length_eq, List.length_range]; omega
  have v : (word ((s.order.attempts.val + 7) / 8)).val = _ := wval (by omega)
  obtain ⟨lines, F, d, hF, e1, e2, cv, nd, e3⟩ := tally_eq st rl.2 (b := word ((s.order.attempts.val + 7) / 8))
  obtain ⟨tm, ⟨pre, wid, nar⟩, ⟨-, -, run⟩, ⟨ties, nums, chk⟩, ⟨w17, nm⟩, ⟨-, gr⟩, F', hF', tal, bare, aud, -⟩ := st.ok.2.1
  cases hF.symm.trans hF'
  obtain ⟨p1, p2, p3, p4, p5⟩ := st.parts
  have sz := st.sizes
  have rows (r) (m : r ∈ rs) : ∃ k, RowAt c.plan k r := let ⟨k, _, q⟩ := mem_right r1 m; ⟨_, q⟩
  have stand (i) (hi : i < rs.length) : standing c.plan i ≤ 1 := by
    obtain ⟨⟨-, a, b, q, -⟩, -, r, m, f, u⟩ := p3 _ (bang_mem (sz.2.2.2.1 ▸ hi))
    obtain ⟨_, -, x, y⟩ := rows r m
    simp only [List.forall_mem_cons] at x
    erw [standing, Full.lineWires, a, b, q, f, u]
    simp [formWires, starWires, Frazil.Script.star, show (Frazil.Script.vec []).val = [] from nil_val, nats, most, x.1, x.2.1, x.2.2.1, y]
  have tk {R} := taking_run st (fun i m => ((e3 i).1 m).1) (R := R) (e := d) (by rw [e2]; exact ⟨rfl, rfl, rfl⟩)
  have t1 : (taking d.plan lines (rings d)).length ≤ 1 := (List.subperm_of_subset (l₂ := [_]) (List.Nodup.sublist taking_sub (by simp [rings, Full.rings]))
    fun R m => List.mem_singleton.2 (tk m).1).length_le
  obtain ⟨D, x, tests, a1, a2, a3, d1, d2, K, -, e4⟩ := tallied_chk (c := d) (Q := (· = .L 17#usize)) (T := 1) (lines := lines) (after := 1) (S := 1)
    ⟨by rw [e2]; simp only [st.ok.2.2, tm, List.length_nil]; omega, by rw [e2]; simpa [pre, wid, nar, Build.Within] using ne_zero S.2.2.2.2⟩
    ⟨by rw [e2]; simp [v]; omega, by rw [e2]; simp [Zoned, st.ok.2.2]⟩ (by rw [e2]; exact tal) (by
      obtain ⟨⟨a, -⟩, ⟨k, b, q⟩, -⟩ := p3 _ (bang_mem (sz.2.2.2.1 ▸ rl.1))
      refine List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_singleton_self _), decide_eq_true (.inl (List.ne_nil_of_mem (a := 0)
        (mem_linesOf.2 ⟨(e3 0).2 ⟨rl.1, stand 0 rl.1⟩, ?_⟩)))⟩)
      rw [e2]
      exact ⟨by erw [show (line c.plan 0).slot = _ from b]; exact q, .inl (.inr ⟨⟨_, a⟩, _, rfl⟩)⟩)
    (fun R m => by rw [(tk m).1]) le_rfl (fun R hR => (sizes_le (n := 11 * 2816) ⟨nd, by rw [e2]; exact fun i m => sz.2.2.2.1 ▸ ((e3 i).1 m).1⟩ hR
      (by rw [e2]; exact fun L m => (p3 L m).1.2.2.1) (by
        rw [e2]
        refine (List.sum_le_card_nsmul _ 2816 (List.forall_mem_map.2 fun L m => ?_)).trans (by simp; omega)
        obtain ⟨-, -, r, m, f, -⟩ := p3 L m
        obtain ⟨_, ⟨-, q, -⟩, -⟩ := rows r m
        simp [f, Frazil.Script.star, show (Frazil.Script.vec []).val = [] from nil_val]
        exact q.1.2.2.le)).trans_lt (by omega))
    ⟨le_rfl, fun i m => by rw [e2]; exact ((e3 i).1 m).2⟩ (by omega)
  obtain ⟨ns, us, ss, n1, n2, n3, ls, n4, n5, n6, n7⟩ := K.lists
  have sh : shell x = shell d := K.same.1
  have xl := K.same.2
  have rg : x.plan.regions.val.length ≤ 88 := by
    have : d.plan.regions.val.length = 0 := by rw [e2]; exact congrArg List.length st.ok.2.2
    have := K.ok.2.2; omega
  rw [e2] at n1 n2 n3 n6 n7 xl sh
  dsimp only at n1 n2 n3 n7 xl
  rw [e1, e4] at B e
  have xf : x.plan.firm = some _ := congrArg (·.plan.firm) sh
  generalize hy : onFirm _ { x with slot := d.slot } = y at B e
  obtain ⟨Y, yt, yo, yp⟩ : ∃ Y : seed_engine.program.firm.Firm, (Y.tallies.val = [⟨d.«name».1, vec tests, word D, a1, a2, a3⟩] ∧ Y.bare.val = []) ∧
      (Y.audit = false ∧ Y.appended.2.val ≤ 16) ∧ y = { x with slot := d.slot, plan.firm := some Y } :=
    ⟨{ F with appended := (1#usize, word ((s.order.attempts.val + 7) / 8)), tallies := snoc F.tallies ⟨d.«name».1, vec tests, word D, a1, a2, a3⟩ },
      ⟨(snoc_val (v := F.tallies) (by simp [tal])).trans (by simp [tal]), bare⟩, ⟨aud, by simp [v]; omega⟩, by rw [← hy, onFirm]; simp only [xf, Option.map_some]⟩
  have xp : x.plan.terms = t ∧ x.plan.parties = c.plan.parties ∧ x.plan.run = true ∧ x.plan.ties.val = [] ∧ x.plan.numbers.val = [] ∧ x.plan.checks.val = [] ∧
      x.wide = some 17#usize ∧ x.«name» = (0#usize, 0#usize) ∧ x.growth.covered.val.length = rs.length ∧ x.growth.regions.val = 0 :=
    ⟨(congrArg (·.plan.terms) sh).trans tm, congrArg (·.plan.parties) sh, (congrArg (·.plan.run) sh).trans run, (congrArg (·.plan.ties.val) sh).trans ties,
      (congrArg (·.plan.numbers.val) sh).trans nums, (congrArg (·.plan.checks.val) sh).trans chk, (congrArg (·.wide) sh).trans w17,
      (congrArg (·.«name») sh).trans nm, (congrArg (·.growth.covered.val.length) sh).trans cv, (congrArg (·.growth.regions.val) sh).trans gr⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := xp
  have steps (p) (m : p ∈ x.plan.steps.val) : OpenIs s.birth.preparers p ∨ NewStep c (· = .L 17#usize) 1 D p := (List.mem_append.1 (n3 ▸ m)).imp (p2 p) (n6 p)
  have cnt : (x.plan.steps.val.map (·.count.val)).sum ≤ 2 ^ 16 := by
    have q : (ss.map (·.count.val)).sum ≤ _ := List.sum_le_card_nsmul _ 14 (List.forall_mem_map.2 fun p m => (n6 p m).2.2.1)
    rw [n3, List.map_append, List.sum_append]
    simp only [List.length_map, smul_eq_mul] at q; omega
  have sl : x.plan.steps.val.length ≤ 128 := by rw [n3, List.length_append]; omega
  have M : May y (.old .grow) := ⟨_, B, trivial, by
    have : (x.plan.steps.val.map fun p => SeedEngineFirm.wordCount (deg x.plan) p.ring p.count.val + 8).sum ≤ _ := List.sum_le_sum fun p _ =>
      Nat.add_le_add_right (wordCount_le (by rw [deg, degreeOf, degree]; split_ifs <;> omega) _) 8
    rw [List.sum_map_add (f := fun p : Step => 256 * p.count.val), List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul] at this
    rw [yp]
    exact (Nat.add_le_add_left (Nat.add_le_add_right this 4) _).trans_lt (by omega)⟩
  obtain ⟨R, pl, g1⟩ : ∃ R : List Region, List.Forall₂ (fun H G => G.«name» = H.«name») x.plan.regions.val R ∧ (SeedEngineFirm.Builder.grow y).1 =
      some { x.plan with regions := vec R, firm := some { Y with wide := 17#usize }, rounds := Full.filed x.plan (D + 1) } := by
    obtain ⟨cov, e5⟩ : ∃ cov, Full.settle y = { y with growth.covered := cov } := by
      have q : y.growth.covered.val.length = y.plan.lines.val.length := by rw [yp]; exact x9.trans (by rw [xl]; omega)
      unfold Full.settle
      exact ⟨_, by rw [q, need_of (by simp), later_self fun i hi le => absurd hi (not_lt.2 le)]⟩
    have nodes (w) (m : w ∈ x.plan.nodes.val) : GivenIs w ∨ NewNode (· = .L 17#usize) D w := (List.mem_append.1 (n1 ▸ m)).imp (p1 w) (n4 w)
    obtain ⟨r, m⟩ := List.exists_mem_of_length_pos rl.1
    obtain ⟨_, ⟨⟨q, -⟩, -⟩, -⟩ := rows r m
    refine ⟨x.plan.regions.val.foldl (fun l G => l ++ [Full.turned l G]) [], by apply foldl_snoc; exact fun _ _ => rfl, ?_⟩
    generalize hR : vec (x.plan.regions.val.foldl (fun l G => l ++ [Full.turned l G]) []) = R
    have e6 : Full.place (Full.settle y) = { y with growth.covered := cov, plan.regions := R } := by
      rw [e5, yp, ← hR, Full.place]
      simp only [x10, List.drop_zero, List.take_zero]
      exact need_of (fun G m => let z := K.ok.2.1 G m
        ⟨z.2.2.2.elim (by simp [·]) (·.elim (by simp [·]) fun a => by simp [x3] at a), z.1, z.2.1⟩) _
    have e7 : SeedEngineFirm.Builder.widened { y with growth.covered := cov, plan.regions := R } =
        { y with growth.covered := cov, plan.regions := R, plan.firm := some { Y with wide := 17#usize } } := by
      rw [yp, SeedEngineFirm.Builder.widened]
      simp only [x7, Option.getD_some]
      rw [if_neg fun z => (z _ (n1 ▸ List.mem_append_left _ (bang_mem q.1)) _).1 q.2.1]
      refine need_of ⟨by decide, fun w m k => ?_, fun p m k z => ?_⟩ _
      · rcases nodes w m with a | a <;> simp [a.1] <;> first | exact fun z => z ▸ le_rfl | exact Eq.symm
      · rcases steps p m with a | a
        · cases a.1.1.symm.trans z
          exact ⟨a.1.2.1, a.2.1.2.2.1, fun _ => ⟨a.1.2.2.2.2, rfl, rfl⟩⟩
        · cases a.1.symm.trans z
    have lr (P : Plan) (a : P.steps = x.plan.steps) (b : P.checks = x.plan.checks) (d : SeedEngineFirm.tallies P = Y.tallies.val) :
        SeedEngineFirm.Builder.lastRound P = D + 1 := by
      rw [SeedEngineFirm.Builder.lastRound, SeedEngineFirm.lastReveal, d, yt.1, Full.lastRound, a, b, x6]
      have : most (x.plan.steps.val.map (·.round.val)) ≤ D := most_map fun p m => (steps p m).elim (fun a => by have := a.1.2.2.1; omega) (·.2.1.2.le)
      simp [most, wval (n := D) (by omega)] at this ⊢; omega
    have adm (P : Plan) (a : P.steps = x.plan.steps) (b : P.parties = x.plan.parties) (d : P.firm = some { Y with wide := 17#usize }) (p)
        (hp : p < x.plan.steps.val.length) : SeedEngineFirm.Admitted P p := by
      unfold SeedEngineFirm.Admitted
      dsimp only
      rw [if_neg (by simp [SeedEngineFirm.IsBare, d, yt.2, nats]), b, x2, pre, step, a]
      rcases steps _ (bang_mem hp) with ⟨a, b, f, q, z⟩ | ⟨-, -, -, a, b⟩
      · exact ⟨.inr a.2.1, b.2.2.2, fun _ y => by cases y.symm.trans q; exact ⟨z, by erw [a.1]; simp [SeedEngineFirm.WholeRing, Full.Whole]⟩, a.2.2.2.1,
          fun _ _ => ⟨by erw [show _ = some f from q]; rfl, b.2.1, a.2.2.1⟩⟩
      · exact ⟨b.imp (·.1) (·.1), a.2.2.2, by erw [a.1]; simp, b.elim (·.2.trans wid) (·.2.trans nar), by erw [a.2.1]; simp⟩
    simp only [SeedEngineFirm.Builder.grow, e6, e7]
    subst yp
    rw [SeedEngineFirm.Builder.tested, need_of ⟨x3, x4, x5, fun w m => (nodes w (List.mem_of_mem_drop m)).elim
      (fun a => ⟨by simp [a.2.1], fun _ => a.2.2.1, by have := a.2.2.2.1; omega⟩)
        fun a => ⟨a.2.2.2.2, fun z => absurd z a.2.2.2.1, by have := a.2.1; omega⟩, by apply adm <;> rfl,
      by rw [lr]; omega; all_goals rfl⟩, if_neg (by simpa using K.ok.1), lr]
    all_goals rfl
  obtain ⟨Fo, run', -⟩ := E.grown.1 y M _ g1
  generalize hG : ({ x.plan with regions := vec R, firm := some { Y with wide := 17#usize }, rounds := Full.filed x.plan (D + 1) } : Plan) = G at g1 Fo run'
  have Gr : Grows c.plan G := hG ▸ ⟨fun w hw => let ⟨a, b⟩ := prefix_get (n1 ▸ List.prefix_append ..) hw; ⟨a, by rw [show node _ w = node c.plan w from b]⟩,
    n3 ▸ List.prefix_append .., n2 ▸ List.prefix_append .., by simp [st.ok.2.2]⟩
  have vr : (Frazil.Script.vec rs).val = rs := vec_val (by omega)
  refine ⟨_, G, by rw [e, (E.later W _).2.2.2.2.2.2.2.2.2.2.2 M, bind_tc_ok, g1]; rfl, ⟨Fo, run', hG ▸ x1, hG ▸ (congrArg (·.preparers) x2).trans pre, ?_, hG ▸ rfl⟩,
    ?_, ⟨wval (n := 0) (by omega), _, (congrArg SeedEngineFirm.tallies hG).symm.trans yt.1, ?_⟩, ⟨Replies.all ?_, fun r => ?_⟩, ?_, ?_, fun r m => ?_, ?_⟩ <;> try rw [vr] at *
  · subst hG
    exact fun p m => (steps p m).elim (fun ⟨_, b, _, q, _⟩ => ⟨.inr (by simp [show p.form = _ from q]), by simp [b.2.1]⟩)
      fun ⟨a, _, _, b, _⟩ => ⟨.inl (.inr ⟨_, a⟩), by simp [b.2.2.1]⟩
  · rintro ⟨r, i⟩ m
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (show _[i]? = some r from List.mem_zipIdx_iff_getElem?.1 m)
    simpa using (Gr.rowAt ((List.forall₂_iff_get.1 r1).2 i (r1.length_eq ▸ hi) hi)).1
  · rw [← hG, wval (by omega), rounds, Full.filed, vec_val (by simp; omega)]; simp
  · subst hG
    intro u hu
    erw [n3]
    by_cases z : u < c.plan.publics.val.length
    · exact (p5 u z).imp fun _ q => ⟨List.mem_append_left _ q.1, q.2⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 z)
      erw [n2] at hu
      exact (n7 i (by simpa using hu)).imp fun _ q => ⟨List.mem_append_right _ q.1, q.2⟩
  · subst hG
    simp only [SeedEngineFirm.appended, Option.elim]
    split
    exacts [yo.2, Nat.zero_le _]
  · subst hG
    intro L m
    obtain ⟨a, -, r, m, f, -⟩ := p3 L (xl ▸ m)
    exact ⟨a.2.2.1, fun w hw => ⟨r, m, by simpa [f, starWires, Frazil.Script.star] using hw⟩⟩
  · subst hG
    refine ⟨sl, by rw [xl]; omega, cnt, ?_, fun p m => (steps p m).elim (·.2.1.2.1) (·.2.2.2.1.2.2.1),
      n1 ▸ List.forall_mem_append.2 ⟨fun y m => (p1 y m).2.2.2.2.2, fun y m => (n4 y m).2.2.1.trans (by norm_num)⟩⟩
    refine (List.sum_le_sum (g := fun p => 544 * p.count.val) fun p m => ?_).trans_lt (by rw [List.sum_map_mul_left]; exact (Nat.mul_le_mul_left _ cnt).trans_lt (by norm_num))
    rcases steps p m with ⟨⟨a, b, -⟩, -⟩ | ⟨a, -, -, -, b | b⟩ <;> simp [Batch.size, a, b, ringBytes]
    omega
  · exact (rows r m).elim fun _ q => (Gr.rowAt q).2
  · subst hG
    refine ⟨by simp [SeedEngineFirm.IsAudit, yo.1], fun G m => ?_, fun p m => (steps p m).symm.imp (fun q => ⟨q.1, q.2.2.2.1.1⟩) fun q => ⟨q.1.1, q.1.2.2.1⟩⟩
    erw [vec_val (by rw [← pl.length_eq]; omega)] at m
    obtain ⟨H, a, b⟩ := mem_right pl m
    rw [b, (K.ok.2.1 H a).2.2.1, x8]; rfl

end Refine.RobustPlans
