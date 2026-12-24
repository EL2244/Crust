import Refine.Frazil.Proof.Batch.Parts
/-! # Kits follow their script -/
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

theorem digit_sim (hk : tables.constants p.row = ok k) (b : Builder) (d lanes : Usize) (low : Slice Lift) (i : Usize) {w : ℕ}
    (hd : d.val < k.digits.val.length) (hT : Fit k.digits.val[d.val] w ∧ other k.digits.val[d.val] 0 = 0) {pre these post : List Lift}
    (hl : low.val = pre ++ these ++ post) (hi : i.val = pre.length) (hw : these.length = w) :
    Sim (Builder.digit b p d lanes low i) ((fair (w + k.digits.val[d.val].bits.val) lanes.val >>= fun bits =>
      digitForms k.digits.val[d.val] w bits >>= fun forms => under none forms these) b) fun a s =>
      a.1.val = s.1.2 ∧ a.2.1 = s.2 ∧ a.2.2.val = pre ++ s.1.1 ++ post ∧ s.1.1.length = these.length := by
  have := hT.1.bits
  have := hT.1.cells
  unfold Builder.digit
  rw [hk, bind_tc_ok]
  simp only [alloc.vec.Vec.index_slice_index, run_bind]
  refine .step (alloc.vec.Vec.index_usize_spec _ d hd) fun T e => .step (index_spec T _ (e ▸ hT.1)) fun x hx => ?_
  refine .step (alloc.vec.Vec.index_usize_spec _ d hd) fun T1 e1 => .step (Usize.add_spec (x := x) (y := T1.bits) (by
    rw [e1]; scalar_tac)) fun c hc => ?_
  subst hx
  rw [← e1, ← hc]
  refine .bind' (fair_sim b c lanes) ?_
  rintro ⟨bits, b1⟩ ⟨_, _⟩ ⟨h1, l1, rfl⟩
  obtain rfl : bits.val = _ := by simpa using h1
  dsimp only at l1
  refine .step (alloc.vec.Vec.index_usize_spec _ d hd) fun T2 e2 => .step (digits_spec x (by omega)) fun f hf => ?_
  refine .step (alloc.vec.Vec.index_RangeTo_spec bits _ (by simp; omega)) fun s1 h1 => ?_
  refine .step (alloc.vec.Vec.index_RangeFrom_spec bits _ (by simp; omega)) fun s2 h2 => ?_
  rw [e2, ← e1]
  refine .bind' (digit_forms_sim b1 T1 x f s1 s2 (bits := bits.val) (e1 ▸ hT.1) (by rw [l1, hc]) (by simpa [List.slice] using h1.1) h2.1 hf) ?_
  rintro ⟨sums, b2⟩ ⟨_, _⟩ ⟨⟨rfl, l4, rfl⟩, h4⟩
  exact under_sim _ sums none low i (fun t ht => ⟨(h4 t ht).1, fun c => by rw [(h4 t ht).2 (e1 ▸ hT.2)] at c; cases c⟩) hl hi
    (by dsimp only at l4; omega)

theorem digits_cons (lanes : ℕ) (T : Table) (w : ℕ) (more : List (Table × ℕ)) (lifts : List Lift) :
    digits lanes ((T, w) :: more) lifts = (fair (w + T.bits.val) lanes >>= fun bits => digitForms T w bits >>= fun forms =>
      under none forms (lifts.take w)) >>= fun these => digits lanes more (lifts.drop w) >>= fun rest =>
        pure (these.1 ++ rest.1, max these.2 rest.2) := by simp only [digits, bind_assoc]
theorem digits_loop_sim (hk : tables.constants p.row = ok k) (lanes : Usize) : ∀ (n : ℕ) (d : Usize) (b : Builder) (low : Slice Lift)
    (ready i : Usize) (pre rest : List Lift), d.val + n = k.digits.val.length → low.val = pre ++ rest → i.val = pre.length →
    ((((rowOf p).digits.map (·.1)).drop d.val).sum ≤ rest.length) → low.val.length ≤ 22 →
    Sim (Builder.digits_loop ⟨d, alloc.vec.Vec.len k.digits⟩ b p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers lanes low
        k.digits ready i)
      (digits lanes.val ((k.digits.val.zip ((rowOf p).digits.map (·.1))).drop d.val) rest b) fun a s =>
      a.1.val = max ready.val s.1.2 ∧ a.2.1 = s.2 ∧ a.2.2.val = pre ++ s.1.1 ∧ s.1.1.length = rest.length := by
  have fits := (shaped hk).digits
  have len := fits.length_eq
  intro n
  induction n with
  | zero =>
    intro d b low ready i pre rest hn hl _ _ _
    obtain ⟨⟨x, it'⟩, e, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨d, alloc.vec.Vec.len k.digits⟩
      (by simp; omega))
    unfold Builder.digits_loop
    rw [loop.eq_def, List.drop_of_length_le (by simp; omega)]
    simp only [Builder.digits_loop.body, e, bind_tc_ok, uncurry_apply_pair, bind_ok, digits, run_pure]
    refine .ret ?_
    exact ⟨by simp, rfl, hl, rfl⟩
  | succ n ih =>
    intro d b low ready i pre rest hn hl hi hs h22
    have hd : d.val < k.digits.val.length := by omega
    have hd' : d.val < ((rowOf p).digits.map (·.1)).length := by simp; omega
    obtain ⟨fit, -, zero⟩ := fits.get hd (by omega)
    simp only [List.get_eq_getElem] at fit zero
    obtain ⟨⟨x, ⟨d', e'⟩⟩, e, rfl, e2, e3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec
      ⟨d, alloc.vec.Vec.len k.digits⟩ (by simp; omega))
    dsimp only at e2 e3
    subst e3
    rw [List.drop_eq_getElem_cons hd', List.sum_cons, List.getElem_map] at hs
    rw [List.drop_eq_getElem_cons (show d.val < (k.digits.val.zip _).length by simp; omega), List.getElem_zip, List.getElem_map]
    have step : Builder.digits_loop ⟨d, alloc.vec.Vec.len k.digits⟩ b p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers
        lanes low k.digits ready i = Builder.digit b p d lanes low i >>= fun a => core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready a.1 >>=
          fun m => alloc.vec.Vec.index_usize k.digits d >>= fun T => Table.index T >>= fun w => i + w >>= fun j =>
            Builder.digits_loop ⟨d', alloc.vec.Vec.len k.digits⟩ a.2.1 p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers
              lanes a.2.2 k.digits m j := by
      unfold Builder.digits_loop
      rw [loop.eq_def]
      show Bind.bind (m := Result) _ _ = _
      simp only [Builder.digits_loop.body, e, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq, alloc.vec.Vec.index_slice_index]
      exact bind_congr (m := Result) fun ⟨_, _, _⟩ => by simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]
    rw [step, digits_cons, run_bind]
    refine .bind (digit_sim hk b d lanes low i hd ⟨fit, zero⟩ (pre := pre) (post := rest.drop ((rowOf p).digits[d.val]'(by omega)).1)
      (by simp [hl]) hi (by simp; omega)) ?_
    rintro ⟨r, b1, low1⟩ ⟨⟨l, r'⟩, b1'⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    subst a1 a2
    rw [List.length_take] at a4
    have l22 : pre.length + rest.length ≤ 22 := by simpa [hl] using h22
    refine .step (core.cmp.Ord.max.trait_default_Usize.spec ready r) fun m hm => .step (alloc.vec.Vec.index_usize_spec _ d hd) fun T eT => ?_
    refine .step (index_spec T _ (eT ▸ fit)) fun w hw => .step (Usize.add_spec (x := i) (y := w) (by scalar_tac)) fun j hj => ?_
    have := ih d' b1 low1 m j (pre ++ l) (rest.drop _) (by omega) a3 (by simp; omega) (by rw [e2]; simp at hs ⊢; omega)
      (by rw [a3]; simp; omega)
    rw [e2] at this
    intro γ g g' hg
    rw [run_bind, bind_assoc]
    refine this γ g _ fun a s ⟨a1, a2, a3, a5⟩ => ?_
    rw [run_pure, bind_tc_ok]
    refine hg a _ ⟨?_, a2, by simpa using a3, by simp [a5, a4]; omega⟩
    rw [a1, show m.val = max ready.val r.val by rw [hm]; simp, max_assoc]

theorem verdicts_part_sim (hk : tables.constants p.row = ok k) (row : ¬ Fixed p) (b : Builder) (hb : Bare b) (lanes : Usize) (circle : Slice Lift) (hc : circle.val.length = 22) :
    Sim (Builder.verdicts b p lanes circle) ((fair (Nat.log 2 (cells p) + 44) lanes.val >>= fun bits =>
      (circle.val.drop (22 - Nat.log 2 (cells p))).mapM (fun l => call fun _ => low l.drawn) >>= fun cell =>
      verdicts gates k.top (rowOf p).k₀ cell (bits.take (Nat.log 2 (cells p))) (bits.drop (Nat.log 2 (cells p))) >>= fun v =>
      v.forM (fun w => call fun _ => output w) >>= fun _ => pure v) b) (Same id (cells p)) := by
  obtain ⟨-, -, k0, pw⟩ := row_facts p
  obtain ⟨fit, b44⟩ := (shaped hk).top
  unfold Builder.verdicts
  rw [hk, bind_tc_ok]
  simp only [run_bind]
  refine .step (cell_bits_spec p) fun g ⟨g1, g2, g3⟩ => .step (Usize.add_spec (x := g) (y := 44#usize) (by scalar_tac)) fun c hc' => ?_
  have eg : Nat.log 2 (cells p) = g.val := by rw [← g1, Nat.log_pow one_lt_two]
  change Fit k.top (Nat.log 2 (cells p)) at fit
  rw [eg] at fit k0 pw ⊢
  rw [show g.val + 44 = c.val by scalar_tac]
  refine .bind' (bare (fair_sim b c lanes) (·.2) (fun _ _ r => r.2.2) (fair_keeps ..) hb) ?_
  rintro ⟨bits, b1⟩ ⟨_, _⟩ ⟨⟨h1, l1, rfl⟩, hb1⟩
  obtain rfl : bits.val = _ := by simpa using h1
  have l1 : bits.val.length = g.val + 44 := by dsimp only at l1; scalar_tac
  refine .step (Usize.sub_spec (x := profile.CIRCLE) (y := g) (by rw [CIRCLE_val]; omega)) fun j hj => ?_
  have hj : j.val = 22 - g.val := by rw [hj.1, CIRCLE_val]
  have lows : Sim (Builder.verdicts_loop0 ⟨j, profile.CIRCLE⟩ b1 circle (alloc.vec.Vec.new Wire))
      ((circle.val.drop (22 - g.val)).mapM (fun l => call fun _ => low l.drawn) b1) fun a s => Same id g.val (a.2, a.1) s := by
    have e : circle.val.drop (22 - g.val) = (List.range' j.val g.val).map fun i => circle.val[i]?.getD ⟨0#usize, none, none⟩ :=
      List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simp only [List.length_drop] at h₁
        simp [hj, show 22 - g.val + i < circle.val.length by omega]
    rw [e, List.mapM_map, mapM_eq, foldlM_run]
    unfold Builder.verdicts_loop0
    refine Sim.loop _ _ (fun k (s : Builder × alloc.vec.Vec Wire) t => j.val ≤ k ∧ Same id (k - j.val) (s.2, s.1) t) _ profile.CIRCLE ?_ ?_ _ j _ _
      (by rw [CIRCLE_val]; omega) ⟨le_rfl, by simp, by simp, rfl⟩
    · rintro i it it' ⟨c, v⟩ ⟨l, c'⟩ hi e ⟨h0, h1, h2, rfl⟩
      rw [CIRCLE_val] at hi
      dsimp only at h1 h2
      simp only [Builder.verdicts_loop0.body, e, bind_tc_ok, uncurry_apply_pair, run_map, Function.comp]
      refine .step (Slice.index_usize_spec circle i (show i.val < circle.val.length by omega)) fun x hx => ?_
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hx]
      refine .bind' (call_sim rfl) ?_
      rintro ⟨w, p⟩ _ rfl
      refine .step (alloc.vec.Vec.push_spec v w (by scalar_tac)) fun v' hv => .ret ⟨_, rfl, by omega, ?_, ?_, rfl⟩
      · simp [hv, ← h1]
      · simp [hv, h2]; omega
    · rintro it it' ⟨c, v⟩ t e ⟨-, h⟩
      rw [CIRCLE_val, show 22 - j.val = g.val by omega] at h
      exact ⟨(c, v), by simp only [Builder.verdicts_loop0.body, e, bind_tc_ok, uncurry_apply_pair], h⟩
  refine .bind' (bare lows (·.1) (fun _ _ r => r.2.2) (.mapM _ fun _ => call_keeps _) hb1) ?_
  rintro ⟨b2, cell⟩ ⟨_, _⟩ ⟨⟨h2, l2, rfl⟩, hb2⟩
  obtain rfl : cell.val = _ := by simpa using h2
  refine .step (ahead_spec p) fun a ha => ?_
  refine .step (alloc.vec.Vec.index_RangeTo_spec bits _ (by simp; omega)) fun s1 h1 => ?_
  refine .step (alloc.vec.Vec.index_RangeFrom_spec bits _ (by simp; omega)) fun s2 h2 => ?_
  have e1 : s1.val = bits.val.take g.val := by simpa [List.slice] using h1.1
  have ls : s1.val.length = g.val := by rw [e1, List.length_take]; omega
  have := verdicts_sim builder b2 k.top a cell.deref s1 s2 (ls ▸ fit) (by rw [h2.1, List.length_drop]; simp; omega)
    (by rw [dval, ls]; exact l2) (by rw [ls, ha]; exact k0)
  rw [calls_eq, framed.verdictsBy last_eq _ _ _ _ _ hb2, dval, ls, e1, h2.1, ha, pw] at this
  refine .bind' this ?_
  rintro ⟨v, b3⟩ ⟨_, _⟩ ⟨h3, l3, rfl⟩
  obtain rfl : v.val = _ := by simpa using h3
  have outs : Sim (Builder.verdicts_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ b3 v) (v.val.forM (fun w => call fun _ => output w) b3)
      fun a s => a = s.2 := by
    have e : v.val.forM (fun w => call fun _ => output w) = v.val.foldlM (fun _ w => call fun _ => output w) () := by
      generalize v.val = l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.forM_eq_forM, List.forM_cons, List.foldlM_cons] at ih ⊢; rw [ih]
    rw [e, foldlM_index, foldlM_run]
    unfold Builder.verdicts_loop1
    refine Sim.loop _ _ (fun _ (s : Builder) t => s = t.2) _ (alloc.vec.Vec.len v) ?_ ?_ _ 0#usize _ _ (by simp) rfl
    · rintro i it it' c ⟨u, c'⟩ hi e rfl
      have hi : i.val < v.val.length := by simpa using hi
      simp only [Builder.verdicts_loop1.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, call, output,
        Functor.map_map]
      refine .step (alloc.vec.Vec.index_usize_spec v i hi) fun x hx => ?_
      rw [getElem!_pos v.val _ hi, ← hx]
      exact .left (map_sim _ _) fun _ _ e => (spec_ok _).2 ⟨_, rfl, by rw [e]⟩
    · rintro it it' c t e h
      exact ⟨c, by simp only [Builder.verdicts_loop1.body, e, bind_tc_ok, uncurry_apply_pair], h⟩
  refine .step (fixed_spec p) fun x hx => ?_
  rw [if_neg (mt hx.1 row), bind_tc_ok]
  refine .bind' outs ?_
  rintro b4 ⟨_, _⟩ rfl
  exact .ret ⟨by simp, l3, rfl⟩

theorem kits_sim (hk : tables.constants p.row = ok k) (row : ¬ Fixed p) (b : Builder) (hb : Bare b) (lanes : Usize) (panel : U32) :
    Sim (Builder.kits b p lanes panel) (kits p k lanes.val panel.val b) fun x s =>
      x = s ∧ x.1.circle.val.length = 22 ∧ x.1.low.val.length ≤ 22 ∧ x.1.verdicts.val.length = cells p := by
  obtain ⟨-, sum, -, -⟩ := row_facts p
  unfold Builder.kits kits
  rw [run_bind]
  have first := lifts_sim b profile.CIRCLE profile.CIRCLE lanes (by rw [CIRCLE_val]; omega)
  rw [CIRCLE_val] at first
  refine .bind' (bare first (·.2) (fun _ _ r => r.2.2) (lifts_keeps ..) hb) ?_
  rintro ⟨circle, b1⟩ ⟨_, _⟩ ⟨⟨h1, l1, rfl⟩, hb1⟩
  obtain rfl : circle.val = _ := by simpa using h1
  refine .step (cell_bits_spec p) fun g ⟨g1, g2, g3⟩ => .step (Usize.sub_spec (x := profile.CIRCLE) (y := g) (by
    rw [CIRCLE_val]; omega)) fun j hj => ?_
  have eg : Nat.log 2 (cells p) = g.val := by rw [← g1, Nat.log_pow one_lt_two]
  have hj : j.val = 22 - Nat.log 2 (cells p) := by rw [hj.1, CIRCLE_val, eg]
  have second := lifts_sim b1 profile.CIRCLE j lanes (by rw [CIRCLE_val]; omega)
  rw [CIRCLE_val, hj] at second
  rw [run_bind]
  refine .bind' (bare second (·.2) (fun _ _ r => r.2.2) (lifts_keeps ..) hb1) ?_
  rintro ⟨low, b2⟩ ⟨_, _⟩ ⟨⟨h2, l2, rfl⟩, hb2⟩
  obtain rfl : low.val = _ := by simpa using h2
  dsimp only at l1 l2
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, Builder.digits, hk]
  rw [run_bind]
  refine .bind' (bare (digits_loop_sim hk lanes k.digits.val.length 0#usize b2 low.slice 0#usize 1#usize (low.val.take 1) low.val.tail (by simp)
    (by rw [← List.drop_one, List.take_append_drop]; rfl) (by simp; omega) (by simp at sum ⊢; omega) (by show low.val.length ≤ 22; omega))
    (·.2.1) (fun _ _ r => r.2.1) (digits_keeps ..) hb2) ?_
  rintro ⟨r, b3, low'⟩ ⟨⟨l, r'⟩, _⟩ ⟨⟨a1, rfl, a3, a4⟩, hb3⟩
  obtain rfl : r.val = r' := by simpa using a1
  dsimp only at a3 a4
  rw [run_bind]
  refine .bind' (call_sim (by rw [given, word_self, word_self, show profile.CIRCLE = 22#usize by simp [profile.CIRCLE]])) ?_
  rintro ⟨covered, c1⟩ _ rfl
  simp only [uncurry_apply_pair, linear_eq, bind_tc_ok]
  rw [run_bind]
  refine .bind' (call_sim (by rw [opens, set_self, word_zero])) ?_
  rintro ⟨shown, c2⟩ _ rfl
  have last := bare (verdicts_part_sim hk row { b3 with program := c2 } hb3 lanes circle.deref (by rw [dval, l1])) (·.2) (fun _ _ r => r.2.2)
    ((fair_keeps ..).bind fun _ => .bind (.mapM _ fun _ => call_keeps _) fun _ => (framed.verdicts ..).bind fun _ =>
      .bind (.forM _ fun _ => call_keeps _) fun _ => .pure _) hb3
  rw [dval] at last
  intro γ f f' hf
  refine (bind_assoc ..).trans ((last γ _ (fun s => f' (⟨vector circle.val, vector (low.val.take 1 ++ l), covered, shown, vector s.1, vector []⟩, s.2)) ?_).trans ?_)
  · rintro ⟨v, c4, all4, f4, o4⟩ ⟨_, _⟩ ⟨⟨h4, l4, rfl⟩, -, hb4⟩
    obtain rfl : v.val = _ := by simpa using h4
    obtain rfl : o4 = alloc.vec.Vec.new _ := hb4.trans (vector_of (by simp)).symm
    simp only [uncurry_apply_pair, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    have ll : (⟨low'⟩ : alloc.vec.Vec Lift).val = low.val.take 1 ++ l := a3
    exact hf _ _ ⟨by rw [vector_val, vector_val, ← vector_of ll, ← vector_of (v := alloc.vec.Vec.new Public) (l := []) (by simp)], l1, by rw [ll]; simp [a4]; omega, l4⟩
  · simp only [run_bind, bind_assoc, run_pure, bind_tc_ok]

end Refine.Frazil.Batch
