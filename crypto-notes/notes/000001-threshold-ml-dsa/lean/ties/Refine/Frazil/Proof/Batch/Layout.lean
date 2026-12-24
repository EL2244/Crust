import Refine.Frazil.Proof.Batch.Kits
import Refine.Frazil.Proof.Batch.Levered
import Refine.Frazil.Proof.Profile.Options
/-! # The layout is the script -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical ControlFlow
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout Builder)
open frazil.tables (Table Constants Terms)
open seed_engine.program (Plan Program Wire Public)
open Script Tables Tables.Proof Refine.Frazil.Proof
variable {p : Profile} {k : Constants} {o : Order}

/-- The numbers of lifts and verdict bits. -/
def FitKits (p : Profile) (l : Kits) : Prop := l.circle.val.length = 22 ∧ l.low.val.length ≤ 22 ∧ l.verdicts.val.length = cells p

theorem slot_sim (hk : tables.constants p.row = ok k) (row : Loose p) (ho : Admits p o) (b : Builder) (hb : Bare b) (s : Usize) (hs : s.val < p.slots.val)
    (w : U64) (out : Layout) (hl : out.nonces.val.length ≤ 32 ∧ out.kits.val.length ≤ 32) :
    Sim (Builder.slot b p o s w out) (slot p k o s.val b) fun a x => a.1 = x.2 ∧ a.2.nonces.val = out.nonces.val ++ x.1.1 ∧
      a.2.kits.val = out.kits.val ++ x.1.2 ∧ a.2.gammas = out.gammas ∧ x.1.1.length = (if s.val < o.attempts.val then 1 else 0) ∧
      x.1.2.length = (if s.val < madeKits p o then 1 else 0) ∧ (∀ l ∈ x.1.1, FitNonces p o l) ∧ ∀ l ∈ x.1.2, FitKits p l := by
  have sizes := row.sizes
  have a128 := ho.1
  have mk : madeKits p o ≤ 512 := by have := ho.2.1; unfold madeKits; split <;> omega
  unfold Builder.slot slot
  refine .step (made_kits_spec o p) fun kits hkits => ?_
  simp only [run_bind, call, turnTo, word_self, Functor.map_map]
  refine .bind' (map_sim _ _) ?_
  rintro c _ rfl
  have first : Sim (if s < o.attempts then (do
        let i ← rule.SIGN
        let x ← rule.holds w i
        let sign ← if x then ok 0#usize else ok 5#usize
        let y ← levers.Profile.pulls p levers.DRAWS
        if y then
          let i1 ← items.in_slot o.attempts p.slots s
          let (n, self2) ← batch.levers.Builder.levered { b with program := c } p o.short i1 w
          let v ← alloc.vec.Vec.push out.nonces n
          ok (self2, p, { out with nonces := v })
        else
          let i1 ← items.in_slot o.attempts p.slots s
          let (n, self2) ← Builder.nonces { b with program := c } p o.short i1 sign
          let v ← alloc.vec.Vec.push out.nonces n
          ok (self2, p, { out with nonces := v })) else ok ({ b with program := c }, p, out))
      ((if s.val < o.attempts.val then ([·]) <$> nonces p k o (tries p o s.val) else pure []) { b with program := c }) fun a x =>
        a.1 = x.2 ∧ a.2.1 = p ∧ a.2.2.nonces.val = out.nonces.val ++ x.1 ∧ a.2.2.kits = out.kits ∧ a.2.2.gammas = out.gammas ∧
          x.1.length = (if s.val < o.attempts.val then 1 else 0) ∧ ∀ l ∈ x.1, FitNonces p o l := by
    by_cases h : s.val < o.attempts.val
    · rw [if_pos (by scalar_tac), if_pos h, if_pos h, run_map]
      refine .step rule_SIGN fun i _ => ?_
      rw [holds_eq, bind_tc_ok, if_pos rfl, bind_tc_ok, pulls_draws, bind_tc_ok]
      have le := inSlot_le (p := p) row o.attempts.val s.val
      split
      · refine .step (in_slot_on o.attempts s row (by scalar_tac) hs) fun c hc => ?_
        rw [tries, ← hc]
        refine .bind' (levered_sim hk row.toTabled (of_decide_eq_true ‹_›) _ c (by omega) w) ?_
        rintro ⟨n, b1⟩ _ ⟨rfl, h1⟩
        exact .step (alloc.vec.Vec.push_spec out.nonces n (by scalar_tac)) fun v hv => .ret ⟨rfl, rfl, hv, rfl, rfl, rfl, by simpa using h1⟩
      · have plain : ¬ Redraws p := by simpa using ‹¬ decide (Redraws p) = true›
        have none : ¬ (Pulls p 2 ∧ ¬ o.short) := fun c => plain (.inr c.1)
        refine .step (in_slot_on o.attempts s row (by scalar_tac) hs) fun c hc => ?_
        rw [tries, ← hc]
        refine .bind' (nonces_sim hk plain _ c (by omega)) ?_
        rintro ⟨n, b1⟩ _ ⟨rfl, h1⟩
        exact .step (alloc.vec.Vec.push_spec out.nonces n (by scalar_tac)) fun v hv => .ret ⟨rfl, rfl, hv, rfl, rfl, rfl, fun l hl =>
          List.mem_singleton.1 hl ▸ ⟨fun _ => ⟨h1.1, h1.2.1⟩, fun a ha => (if_neg none).mpr (h1.2.2 a ha)⟩⟩
    · rw [if_neg (by scalar_tac), if_neg h, if_neg h, run_pure]
      exact .ret ⟨rfl, rfl, by simp, rfl, rfl, rfl, by simp⟩
  refine .bind' (bare first (·.1) (fun _ _ r => r.1) (.ite ((nonces_keeps ..).map _) (.pure _)) hb) ?_
  rintro ⟨b1, p', out1⟩ ⟨a, _⟩ ⟨⟨rfl, e0, e1, e2, e3, e4, e5⟩, hb1⟩
  dsimp only at e0 e1 e2 e3 e4 e5
  subst p'
  simp only [uncurry_apply_pair, run_pure, map_ok, bind_tc_ok]
  by_cases h : s.val < madeKits p o
  · rw [if_pos (by scalar_tac), if_pos h, if_pos h, run_map, bind_assoc]
    have panel : (if p.slots > 1#usize then ok (b1, b1.all) else (do
        let i ← p.f + 1#usize
        let x ← Profile.arc p 0#usize i
        ok (b1, x))) ⦃ y x => y = b1 ∧ x.val = if 1 < p.slots.val then b1.all.val else arc p 0 (p.f.val + 1) ⦄ := by
      split
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
      · rw [if_neg (by scalar_tac)]
        step as ⟨i, hi⟩
        step with arc_on 0#usize i row.toTabled (by scalar_tac) as ⟨x, hx⟩
        rw [hx, hi]
    refine .step panel ?_
    rintro ⟨b', x⟩ ⟨e0, hx⟩
    subst b'
    refine .step (widened_on row.toTabled x w) fun x' hx' => .step (in_slot_on kits s row (by scalar_tac) hs) fun c hc => ?_
    rw [kitsIn, ← hkits, ← hc, ← hx, ← hx']
    refine .bind' (kits_sim hk row.loose _ hb1 c x') ?_
    rintro ⟨n, b2⟩ _ ⟨rfl, h1⟩
    rw [bind_tc_ok]
    exact .step (alloc.vec.Vec.push_spec out1.kits n (by rw [e2]; scalar_tac)) fun v hv =>
      .ret ⟨rfl, e1, by rw [← e2]; exact hv, e3, e4, rfl, e5, by simpa [FitKits] using h1⟩
  · rw [if_neg (by scalar_tac), if_neg h, if_neg h, run_pure, bind_tc_ok]
    exact .ret ⟨rfl, e1, by simp [e2], e3, e4, rfl, e5, by simp⟩

theorem gamma_sim (row : Loose p) (b : Builder) (y : Usize) (hy : y.val ≤ 128 ∧ o.turn.val ≤ 32) :
    Sim (Builder.gamma b p o.turn y) (gamma p o y.val b) Eq := by
  have sizes := row.sizes
  unfold Builder.gamma gamma
  simp only [call, run_bind, map_bind, given, word_zero, ← word_of GAMMA_val, run_map, map_ok]
  refine .bind' (.refl _) ?_
  rintro ⟨gap, c⟩ _ rfl
  simp only [uncurry_apply_pair, linear_eq, bind_tc_ok]
  refine .step (Usize.add_spec (x := o.turn) (y := p.f) (by scalar_tac)) fun i hi => ?_
  refine .step (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun j hj => ?_
  have senders : Profile.second_senders p ⦃ r => r.val = p.f.val + 1 ⦄ := by
    unfold Profile.second_senders
    simp only [fixed_loose row, bind_tc_ok, Bool.false_eq_true, if_false]
    step*
  refine .step senders fun a ha => .step (Usize.mul_spec (x := y) (y := a) (by
    have : y.val * a.val ≤ 128 * 32 := Nat.mul_le_mul hy.1 (by omega)
    scalar_tac)) fun m hm => ?_
  have m32 : m.val ≤ 128 * 32 := by rw [hm]; exact Nat.mul_le_mul hy.1 (by omega)
  refine .step (Usize.add_spec (x := j) (y := m) (by scalar_tac)) fun n hn => .step senders fun a' ha' => ?_
  refine .step (arc_on n a' row (by scalar_tac)) fun g hg => ?_
  rw [opens, word_zero, ← set_of (x := g) (by rw [hg, hn, hm, hj, hi, ha, ha', garblers_loose row]; rfl)]
  refine .bind' (.refl _) ?_
  rintro ⟨u, c'⟩ _ rfl
  exact .ret rfl

theorem slots_sim (hk : tables.constants p.row = ok k) (row : Loose p) (ho : Admits p o) (b : Builder) (hb : Bare b) (w : U64) :
    Sim (Layout.new_loop0 ⟨0#usize, p.slots⟩ p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers o w b
        ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩) ((List.range p.slots.val).mapM (slot p k o) b) fun a x =>
      a.1 = x.2 ∧ a.2.nonces.val = x.1.flatMap (·.1) ∧ a.2.kits.val = x.1.flatMap (·.2) ∧ a.2.gammas.val = [] ∧
        a.2.nonces.val.length = min p.slots.val o.attempts.val ∧ a.2.kits.val.length = min p.slots.val (madeKits p o) ∧
        (∀ l ∈ a.2.nonces.val, FitNonces p o l) ∧ ∀ l ∈ a.2.kits.val, FitKits p l := by
  have sizes := row.sizes
  unfold Layout.new_loop0
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine Sim.loop _ _ (fun s (a : Builder × Layout) (x : List (List Nonces × List Kits) × Builder) =>
    a.1 = x.2 ∧ a.2.nonces.val = x.1.flatMap (·.1) ∧ a.2.kits.val = x.1.flatMap (·.2) ∧ a.2.gammas.val = [] ∧
      a.2.nonces.val.length = min s o.attempts.val ∧ a.2.kits.val.length = min s (madeKits p o) ∧
      (∀ l ∈ a.2.nonces.val, FitNonces p o l) ∧ (∀ l ∈ a.2.kits.val, FitKits p l) ∧ Bare a.1) _ p.slots ?_ ?_ _ 0#usize _ _ (by simp)
    (by simpa using hb)
  · rintro s it it' ⟨c, out⟩ ⟨l, c'⟩ hs e ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    simp only [Layout.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (bare (slot_sim hk row ho c h8 s hs w out (by omega)) (·.1) (fun _ _ r => r.1) (slot_keeps ..) h8) ?_
    rintro ⟨c1, out1⟩ ⟨x, _⟩ ⟨⟨rfl, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    refine .ret ⟨_, rfl, rfl, by simp [a1, h1], by simp [a2, h2], by rw [← h3, ← a3], ?_, ?_, ?_, ?_, a8⟩
    · show out1.nonces.val.length = _
      rw [a1, List.length_append, h4, a4]; split <;> omega
    · show out1.kits.val.length = _
      rw [a2, List.length_append, h5, a5]; split <;> omega
    · exact fun y hy => (List.mem_append.1 (a1 ▸ hy)).elim (h6 y) (a6 y)
    · exact fun y hy => (List.mem_append.1 (a2 ▸ hy)).elim (h7 y) (a7 y)
  · rintro it it' ⟨c, out⟩ t e h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
    exact ⟨(c, out), by simp only [Layout.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair], h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem gammas_sim (row : Loose p) (n : Usize) (hn : n.val ≤ 128 ∧ o.turn.val ≤ 32) (b : Builder) (out : Layout) (h0 : out.gammas.val = []) :
    Sim (Layout.new_loop1 ⟨0#usize, n⟩ p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers o b out)
      ((List.range n.val).mapM (gamma p o) b) fun a x =>
      a.1 = x.2 ∧ a.2.nonces = out.nonces ∧ a.2.kits = out.kits ∧ a.2.gammas.val = x.1 ∧ x.1.length = n.val := by
  unfold Layout.new_loop1
  rw [mapM_eq, List.range_eq_range', foldlM_run]
  refine Sim.loop _ _ (fun s (a : Builder × Layout) (x : List (Wire × Public) × Builder) =>
    a.1 = x.2 ∧ a.2.nonces = out.nonces ∧ a.2.kits = out.kits ∧ a.2.gammas.val = x.1 ∧ x.1.length = s) _ n ?_ ?_ _ 0#usize _ _ (by simp)
    ⟨rfl, rfl, rfl, h0, rfl⟩
  · rintro y it it' ⟨c, out'⟩ ⟨l, c'⟩ hy e ⟨rfl, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [Layout.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, run_map]
    refine .bind' (gamma_sim row c y (by omega)) ?_
    rintro ⟨g, c1⟩ _ rfl
    exact .step (alloc.vec.Vec.push_spec out'.gammas g (by rw [h3]; scalar_tac)) fun v hv =>
      .ret ⟨_, rfl, rfl, h1, h2, by rw [← h3]; exact hv, by simp [h4]⟩
  · rintro it it' ⟨c, out'⟩ t e h
    exact ⟨(c, out'), by simp only [Layout.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair], h⟩

theorem program_eq (row : Listed p) (t q) : Profile.program p t q = Program.new t q := by
  unfold Profile.program
  rw [row.all]
  conv_rhs => rw [← bind_pure (Program.new t q)]
  exact bind_congr (m := Result) fun c => by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, seeds_eq, pure]
theorem new_sim (hk : tables.constants p.row = ok k) (row : Listed p) (t : seed_engine.keys.Terms) (w : U64) :
    Sim (Layout.new p t o w) (if Serves t p ∧ Admits p o then laidOut p k o t else .ok (.Err .Order)) fun a x =>
      a = x ∧ ∀ L G, a = .Ok (L, G) → Batch.Shaped p o L := by
  have sizes := row.sizes
  unfold Layout.new
  refine .step (Frazil.Proof.valid_spec p) fun v hv => ?_
  rw [if_pos (by simp [hv.2 row.toTabled, row.bare.1])]
  refine .step (fits_spec p t) fun f hf => ?_
  by_cases h1 : Serves t p
  swap
  · rw [if_neg (mt hf.1 h1), if_neg fun h => h1 h.1]
    exact .ret ⟨rfl, by simp⟩
  rw [if_pos (hf.2 h1)]
  refine .step (order_fits_spec o row) fun g hg => ?_
  by_cases ho : Admits p o
  swap
  · rw [if_neg (mt hg.1 ho), if_neg fun h => ho h.2]
    exact .ret ⟨rfl, by simp⟩
  rw [if_pos (hg.2 ho), if_pos ⟨h1, ho⟩]
  unfold laidOut calls
  refine .step (all_spec row) fun all ha => .step (spreads_spec row) fun spread hs => ?_
  subst hs
  simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair, program_eq row]
  refine .step (Usize.add_spec (x := p.f) (y := 1#usize) (by scalar_tac)) fun i hi => ?_
  refine .step (arc_spec 0#usize i row (by scalar_tac)) fun narrow₀ hn => .step (guards_on row.toTabled narrow₀ w) fun narrow hg => ?_
  rw [guardsOf_plain row.bare.guarded, hn] at hg
  refine .step (folds_spec row) fun x hx => ?_
  obtain rfl : x = decide (Folds p) := by rw [Bool.eq_iff_iff, hx, decide_eq_true_eq]
  simp only [← set_of ha, ← set_of (x := narrow) (n := arc p 0 (p.f.val + 1)) (by rw [hg, hi]; rfl)]
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  refine .step (fixed_spec p) fun fx hfx => ?_
  obtain rfl : fx = false := by simpa using mt hfx.1 row.loose
  refine .step (is_guarded p) fun sl hsl => ?_
  rw [if_neg (mt hsl.1 row.bare.guarded), bind_tc_ok]
  refine .step (made_kits_spec o p) fun kits hkits => ?_
  have bits : (if kits > 0#usize then ok profile.CIRCLE else Profile.ring p 0#usize) ⦃ r =>
      r.val = if 0 < madeKits p o then 22 else ringBits p 0 ⦄ := by
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 CIRCLE_val
    · rw [if_neg (by scalar_tac)]; exact ring_spec p 0#usize (by simp)
  refine .step bits fun n hn => ?_
  rw [← word_of hn]
  refine .bind' (.refl _) ?_
  rintro c1 _ rfl
  simp only [run_bind, bind_assoc, run_pure, bind_tc_ok]
  rw [← vector_of (v := alloc.vec.Vec.new Public) (l := []) (by simp)]
  refine .bind' (slots_sim hk row.toLoose ho _ ⟨rfl, vector_of (by simp)⟩ w) ?_
  rintro ⟨b1, out⟩ ⟨slots, _⟩ ⟨rfl, a1, a2, a3, a4, a5, a6, a7⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7
  refine .step (two_spec p) fun two htwo => ?_
  have count : (if two then ok (o, o.attempts) else ok (o, 0#usize) : Result (Order × Usize)) ⦃ o' n =>
      o' = o ∧ n.val = ifTwo p o.attempts.val ⦄ := by
    unfold ifTwo
    split
    · rw [if_neg (htwo.1 ‹_›)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    · rw [if_pos (by_contra fun c => ‹¬ _› (htwo.2 c))]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  refine .step count ?_
  rintro ⟨o', m⟩ ⟨e0, hm⟩
  subst o'
  have turn : o.turn.val ≤ 32 := by have := ho.2.2.2.2; split_ifs at this <;> omega
  have m128 : m.val ≤ 128 := by have := ho.1; rw [hm, ifTwo]; split <;> omega
  rw [← hm]
  refine .bind' (gammas_sim row.toLoose m ⟨m128, turn⟩ b1 out a3) ?_
  rintro ⟨b2, out1⟩ ⟨gammas, _⟩ ⟨rfl, c1, c2, c3, c4⟩
  dsimp only at c1 c2 c3 c4
  refine .bind' (.refl _) ?_
  rintro r _ rfl
  have eL : out1 = ⟨vector (slots.flatMap (·.1)), vector (slots.flatMap (·.2)), vector gammas⟩ := by
    rw [← a1, ← a2, ← c3, ← c1, ← c2, vector_val, vector_val, vector_val]
  cases r with
  | Ok G =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine .ret ⟨by rw [eL], fun L G' e => ?_⟩
    obtain ⟨rfl, -⟩ : out1 = L ∧ G = G' := by simpa using e
    exact ⟨⟨c1 ▸ a4, c2 ▸ a5, by rw [c3, c4, hm]⟩, c1 ▸ fun l m => (a6 l m).1, c1 ▸ fun l m => (a6 l m).2, c2 ▸ a7⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact .ret ⟨rfl, by simp⟩

theorem program_on (t q) : Profile.program p t q =
    Program.new t q >>= fun c => @ite _ (p.seeds = .All) (Classical.propDecidable _) (pure c) (seed_engine.program.covering.Program.on_covering c) := by
  unfold Profile.program
  exact bind_congr (m := Result) fun c => by
    by_cases h : p.seeds = .All <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, seeds_eq, pure, h]
theorem new_on (hk : tables.constants p.row = ok k) (row : Loose p) (plain : p.firm = false) (t : seed_engine.keys.Terms) (w : U64) :
    Sim (Layout.new p t o w) (if Serves t p ∧ Admits p o then laidOn p k o t else .ok (.Err .Order)) fun a x =>
      a = x ∧ ∀ L G, a = .Ok (L, G) → Batch.Shaped p o L := by
  have sizes := row.sizes
  unfold Layout.new
  refine .step (Frazil.Proof.valid_spec p) fun v hv => ?_
  rw [if_pos (by simp [hv.2 row.toTabled, plain])]
  refine .step (fits_spec p t) fun f hf => ?_
  by_cases h1 : Serves t p
  swap
  · rw [if_neg (mt hf.1 h1), if_neg fun h => h1 h.1]
    exact .ret ⟨rfl, by simp⟩
  rw [if_pos (hf.2 h1)]
  refine .step (order_fits_on o row) fun g hg => ?_
  by_cases ho : Admits p o
  swap
  · rw [if_neg (mt hg.1 ho), if_neg fun h => ho h.2]
    exact .ret ⟨rfl, by simp⟩
  rw [if_pos (hg.2 ho), if_pos ⟨h1, ho⟩]
  unfold laidOn calls
  have τ := ho.turn row.toTabled
  refine .step (all_on row) fun all ha => .step (spreads_on row) fun spread hs => ?_
  have wide : (if spread then (do
        let i ← 2#usize * p.f
        let i1 ← i + 1#usize
        let w ← Profile.arc p o.turn i1
        ok (o, w)) else ok (o, all)) ⦃ r => r.1 = o ∧
      r.2.val = if Spreads p then arc p o.turn.val (2 * p.f.val + 1) else everyone p ⦄ := by
    split
    · rw [if_pos (hs.1 ‹_›)]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with arc_on o.turn j row.toTabled (by scalar_tac) as ⟨x, hx⟩
      rw [hx, hj, hi]
    · rw [if_neg fun c => ‹¬ _› (hs.2 c)]; exact (spec_ok _).2 ⟨rfl, ha⟩
  refine .step wide ?_
  rintro ⟨o', wd⟩ ⟨e2, hw⟩
  dsimp only at e2 hw
  subst o'
  have first : (if spread then (do
        let i1 ← 2#usize * p.f
        let i2 ← o.turn + i1
        let i3 ← i2 + 1#usize
        ok (o, i3)) else ok (o, 0#usize)) ⦃ r => r.1 = o ∧
      r.2.val = if Spreads p then o.turn.val + 2 * p.f.val + 1 else 0 ⦄ := by
    split
    · rw [if_pos (hs.1 ‹_›)]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨l, hl⟩
      omega
    · rw [if_neg fun c => ‹¬ _› (hs.2 c)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  refine .step first ?_
  rintro ⟨o', a⟩ ⟨e2, hfirst⟩
  dsimp only at e2 hfirst
  subst o'
  have a64 : a.val ≤ 64 := by rw [hfirst]; split <;> omega
  simp only [uncurry_apply_pair]
  refine .step (Usize.add_spec (x := p.f) (y := 1#usize) (by scalar_tac)) fun i hi => ?_
  refine .step (arc_on a i row (by scalar_tac)) fun narrow₀ hn => .step (guards_on row.toTabled narrow₀ w) fun narrow hg => ?_
  refine .step (folds_on row) fun x hx => ?_
  obtain rfl : x = decide (Folds p) := by rw [Bool.eq_iff_iff, hx, decide_eq_true_eq]
  rw [← set_of ha, ← set_of hw, ← set_of (x := narrow) (n := guardsOf p (arc p (if Spreads p then o.turn.val + 2 * p.f.val + 1 else 0) (p.f.val + 1)))
    (by rw [hg, hn, hi, hfirst]; rfl), program_on, bind_assoc]
  refine .bind' (.refl _) ?_
  rintro c₀ _ rfl
  refine .bind' (.refl _) ?_
  rintro c _ rfl
  refine .step (fixed_spec p) fun fx hfx => ?_
  obtain rfl : fx = false := by simpa using mt hfx.1 row.loose
  refine .step (is_guarded p) fun sl hsl => ?_
  rw [show (if sl then seed_engine.program.sealed.Program.guard c narrow false else ok c) =
    if Guarded p then seed_engine.program.sealed.Program.guard c narrow false else pure c from if_congr hsl rfl rfl]
  refine .bind' (.refl _) ?_
  rintro c' _ rfl
  refine .step (made_kits_spec o p) fun kits hkits => ?_
  have bits : (if kits > 0#usize then ok profile.CIRCLE else Profile.ring p 0#usize) ⦃ r =>
      r.val = if 0 < madeKits p o then 22 else ringBits p 0 ⦄ := by
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 CIRCLE_val
    · rw [if_neg (by scalar_tac)]; exact ring_spec p 0#usize (by simp)
  refine .step bits fun n hn => ?_
  rw [← word_of hn]
  refine .bind' (.refl _) ?_
  rintro c0 _ rfl
  rw [show (if spread then seed_engine.program.parts.Program.in_parts c0 else ok c0) =
    if Spreads p then seed_engine.program.parts.Program.in_parts c0 else pure c0 from if_congr hs rfl rfl]
  refine .bind' (.refl _) ?_
  rintro c1 _ rfl
  simp only [run_bind, bind_assoc, run_pure, bind_tc_ok]
  rw [← vector_of (v := alloc.vec.Vec.new Public) (l := []) (by simp)]
  refine .bind' (slots_sim hk row ho _ ⟨rfl, vector_of (by simp)⟩ w) ?_
  rintro ⟨b1, out⟩ ⟨slots, _⟩ ⟨rfl, a1, a2, a3, a4, a5, a6, a7⟩
  dsimp only at a1 a2 a3 a4 a5 a6 a7
  refine .step (two_spec p) fun two htwo => ?_
  have count : (if two then ok (o, o.attempts) else ok (o, 0#usize) : Result (Order × Usize)) ⦃ o' n =>
      o' = o ∧ n.val = ifTwo p o.attempts.val ⦄ := by
    unfold ifTwo
    split
    · rw [if_neg (htwo.1 ‹_›)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    · rw [if_pos (by_contra fun c => ‹¬ _› (htwo.2 c))]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  refine .step count ?_
  rintro ⟨o', m⟩ ⟨e0, hm⟩
  subst o'
  have turn : o.turn.val ≤ 32 := by have := ho.2.2.2.2; split_ifs at this <;> omega
  have m128 : m.val ≤ 128 := by have := ho.1; rw [hm, ifTwo]; split <;> omega
  rw [← hm]
  refine .bind' (gammas_sim row m ⟨m128, turn⟩ b1 out a3) ?_
  rintro ⟨b2, out1⟩ ⟨gammas, _⟩ ⟨rfl, c1, c2, c3, c4⟩
  dsimp only at c1 c2 c3 c4
  refine .bind' (.refl _) ?_
  rintro r _ rfl
  have eL : out1 = ⟨vector (slots.flatMap (·.1)), vector (slots.flatMap (·.2)), vector gammas⟩ := by
    rw [← a1, ← a2, ← c3, ← c1, ← c2, vector_val, vector_val, vector_val]
  cases r with
  | Ok G =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine .ret ⟨by rw [eL], fun L G' e => ?_⟩
    obtain ⟨rfl, -⟩ : out1 = L ∧ G = G' := by simpa using e
    exact ⟨⟨c1 ▸ a4, c2 ▸ a5, by rw [c3, c4, hm]⟩, c1 ▸ fun l m => (a6 l m).1, c1 ▸ fun l m => (a6 l m).2, c2 ▸ a7⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact .ret ⟨rfl, by simp⟩

theorem new_eq (hk : tables.constants p.row = ok k) (row : Listed p) (t : seed_engine.keys.Terms) (w : U64) :
    Layout.new p t o w = if Serves t p ∧ Admits p o then laidOut p k o t else .ok (.Err .Order) := by
  have := ((new_sim (o := o) hk row t w).mono fun a x h => (h.1 : id a = x)).eq
  rwa [id_map'] at this

theorem layouts_holds : Layouts := fun _ p k t o w row hk => by
  refine ⟨new_eq hk row t w, ?_, fun L G e => (new_sim hk row t w).of_ok (fun _ _ h => h.2) e L G rfl⟩
  unfold batch.plan
  rw [new_eq hk row t w, ← new_eq hk row t 0#u64]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨L, G⟩ | e <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem layoutsOn_holds : LayoutsOn := fun _ p k t o w row plain hk => by
  refine ⟨?_, fun L G e => (new_on hk row plain t w).of_ok (fun _ _ h => h.2) e L G rfl⟩
  have := ((new_on (o := o) hk row plain t w).mono fun a x h => (h.1 : id a = x)).eq
  rwa [id_map'] at this

theorem new_refuses (h : ¬ Tabled p ∨ p.firm = true) (t : seed_engine.keys.Terms) (w : U64) : Layout.new p t o w = .ok (.Err .Order) := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (Frazil.Proof.valid_spec p)
  unfold Layout.new
  rw [e, bind_tc_ok, if_neg]
  rcases h with h | h
  · simp [mt hv.1 h]
  · simp [h]

theorem offTable_holds : OffTable := fun _ p t o w h => ⟨new_refuses h t w, by
  simp [batch.plan, new_refuses h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]⟩

theorem plansOn_holds : PlansOn := fun W p t o w row => by
  obtain ⟨k, hk, -⟩ := spec_imp_exists (laws_holds p.row)
  cases plain : p.firm
  swap
  · rw [(offTable_holds W p t o w (.inr plain)).1, (offTable_holds W p t o w (.inr plain)).2, map_ok]
  unfold batch.plan
  rw [(layoutsOn_holds W p k t o w row plain hk).1, ← (layoutsOn_holds W p k t o 0#u64 row plain hk).1]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨L, G⟩ | e <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

end Refine.Frazil.Batch
