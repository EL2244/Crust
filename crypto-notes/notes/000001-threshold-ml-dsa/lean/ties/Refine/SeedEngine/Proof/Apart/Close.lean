import Refine.SeedEngine.Proof.Apart.Base
/-! # The calls, the link and the check keep these rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Laid
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n k : ℕ} {B : program.Unit → Prop} {ok : Prop}

theorem space (h : Sound c n) : Space c (2 ^ 20) := by
  have := h.small; have := h.lengths; have := h.steps_le; have := h.regions_le
  unfold Space; omega
theorem twin_apart {u ring count unit} {s z : Usize} {i} (hs : s.val ≠ 0) (hz : z.val = 0) :
    Twin (apartRegionAs u ring count s i unit) (apartRegionAs u ring count z none unit) := ⟨rfl, hz, hs, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

theorem next_second (h : Space c (k + 1)) (w ring z) : Next B c (second w ring z c).2 k := by
  unfold second
  split
  exacts [next_node h _, .refl (h.mono (by omega))]
theorem next_slots (h : Sound c n) (ring count unit z) : Next (fun _ => True) c ((List.range c.plan.terms.slots.val).mapM (m := Makes)
    (fun s => apartAs .Source ring count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) unit z) c).2 2 := by
  have sl := h.slots_le
  obtain ⟨m, hm⟩ : ∃ m, c.plan.terms.slots.val = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h.slots_some).symm⟩
  obtain ⟨a, a1, a2, a3, -⟩ := next_apart (B := fun _ => True) (k := 18) ((space h).mono (by omega)) .Source ring count (word 0) none unit z
    (.inl nofun) fun _ => nofun
  have b := (next_copies (B := fun _ => True) (k := 2) .Source ring count unit z (word c.plan.regions.val.length) (m := m) (by omega)
    (fun s => if 0 < s then some (word c.plan.regions.val.length) else none) (fun s hs => if_pos hs) a.room (.inl nofun)
    (by rw [h.word_regions, a1]) fun s hs => by rw [h.word_regions, a2]; exact twin_apart hs (word_val (by omega))).1
  rw [hm, List.range_eq_range', List.range'_succ, List.mapM_cons]
  exact a.trans b
theorem call_lay (h : Sound c n) (x : Call) (hx : x.Ok c) (hk : ok → (x.next c).refused = false) (p : Lay ok c.plan) :
    Lay ok (x.next c).plan := by
  have R : ∀ k, k ≤ 2 ^ 20 → Space c k := fun k hk => (space h).mono hk
  cases x <;> simp only [Call.next] at hk ⊢
  case output w =>
    have e : (output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
      vec_val (by have := h.lengths.1; have := h.small; simp; omega)
    refine p.grow ⟨⟨by rw [e]; simp, fun v hv => ?_⟩, ⟨le_rfl, fun _ _ => .refl _⟩, List.prefix_rfl⟩ (fun r a b => absurd b (not_lt.2 a))
      (fun _ a => .inl a) (fun _ a => .inl a) rfl
    unfold node
    rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]
  case source y ring count =>
    exact (next_drawn (B := fun _ => True) (c := need c _) (k := 0) (R 1 (by omega)) .Source y ring count false (.inl nofun)).1.lay p
  case paired count =>
    obtain ⟨a, a1, a2, a3, -⟩ := next_apart (B := fun _ => True) (k := 1) (R 2 (by omega)) .Source .Residue count 0#usize none (unitOf .Residue) false (.inl nofun)
      fun _ => nofun
    unfold paired
    dsimp only
    split <;> rename_i o
    · exact a.lay p
    · refine (a.trans (next_apart (k := 0) a.room .Source .Residue count c.slot _ (unitOf .Residue) false (.inl nofun) fun q => ?_).1).lay p
      rintro _ ⟨⟩
      rw [h.word_regions, a2]
      refine ⟨by omega, twin_apart o rfl, fun r hr e => ?_⟩
      have := (q.copies r hr _ e).1
      rw [h.word_regions] at this
      omega
  case given ring count t known => exact (next_given (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case ofSet U count t => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case xor a b => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case not a => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case and a u => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case flip a u => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case concat l => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case sumOf l b => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case zeros count => exact (next_node (B := fun _ => True) (R 1 (by omega)) _).lay p
  case input j ring count t => exact (next_input (B := fun _ => True) (k := 0) (R 3 (by omega)) ..).lay p
  case keep f U t =>
    have q := (next_masked (B := fun _ => True) (k := 0) (c := need c (Sendable c .Kept f U t ∧
      slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot)) (R 3 (by omega)) (sends c .Kept f U t) .All 0#u32 rfl).lay p
    exact ⟨q.1, q.2, q.3, q.4⟩
  case «open» f U t => exact (next_opened (B := fun _ => True) (k := 0) (R 1 (by omega)) f U t 1).lay p
  case loose ring count v U t =>
    obtain ⟨a, a1, -⟩ := next_drawn (B := fun _ => True) (k := 1)
      (c := need c ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0)) (R 2 (by omega)) .Mask .All ring count
      true (.inl nofun)
    refine (next_step (k := 0) a _ ?_).lay p
    rintro _ ⟨⟩
    exact a1
  case sum U count t => exact (next_told (B := fun _ => True) (k := 0) (R 1 (by omega)) _ rfl).lay p
  case note j count t => exact (next_told (B := fun _ => True) (k := 0) (c := need c _) (R 1 (by omega)) _ rfl).lay p
  case cut U count y t =>
    unfold cut
    dsimp only
    generalize hd : addShown .Bit _ _ _ _ = d
    have a : Next (fun _ => True) c d.2 1 := hd ▸ (Next.refl (R 1 (by omega))).same rfl rfl rfl rfl rfl rfl rfl
    refine (next_step (k := 0) a _ fun z hz => ?_).lay p
    simp [bare] at hz
  case sourceInAll count => exact (next_slots h .K count (unitOf .K) false).lay p
  case sourceUp count =>
    have a := (next_drawnAs (B := fun _ => True) (k := 1) (R 2 (by omega)) .Source .All (zRing 17) count .Up c.slot false (.inl nofun)).1
    exact (a.trans (next_second (k := 0) a.room ..)).lay p
  case sourceDown count =>
    have a := (next_drawnAs (B := fun _ => True) (k := 1) (R 2 (by omega)) .Source .All .P count .Down c.slot true (.inl nofun)).1
    exact (a.trans (next_second (k := 0) a.room ..)).lay p
  case sourceSmall count =>
    have a := next_slots h (zRing 17) count .Small true
    have b := a.trans (next_second (k := 1) a.room ((List.range c.plan.terms.slots.val).mapM (m := Makes) (fun s => apartAs .Source (zRing 17)
      count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) .Small true) c).1[0]! .P false)
    exact (b.trans (next_second (k := 0) b.room ..)).lay p
  case low a => exact (next_new (B := fun _ => True) (R 1 (by omega)) ..).lay p
  case keepUnder f U t w =>
    unfold keepUnder at hk ⊢
    dsimp only at hk ⊢
    generalize hq : (_ ∧ _ ∧ _ ∧ _ ∧ ∃ r i b, (wire c w).op = .Drawn r i ∧ (region c.plan r.val).unit = .Number b) = q at hk ⊢
    have a : Next (fun _ => True) c (low w (need c q)).2 2 := next_new (c := need c q) (R 3 (by omega)) .. |> fun a =>
      ⟨a.room, a.wider, a.slot, a.fixed, a.lay, a.clear⟩
    obtain ⟨n1, n2, n3, n4⟩ := node_snoc (c' := (low w (need c q)).2) (R 3 (by omega)) rfl
    have lw : Lowed ok (low w (need c q)).2.plan (low w (need c q)).1.val := by
      rw [show (low w (need c q)).1.val = _ from n4]
      refine ⟨by omega, w, by rw [n2], fun o => ⟨by have := hx.2.1; omega, ?_⟩⟩
      have : q := by have := hk o; simp [low, newNode] at this; tauto
      obtain ⟨-, -, -, -, r, i, b, e1, e2⟩ := hq ▸ this
      exact ⟨r, i, b, by rw [n3 _ hx.2.1]; exact e1, by
        have := (h.nodes _ (get_mem hx.2.1)).2.2.2.2
        rwa [show (c.plan.nodes.val[w.val]!).op = _ from e1] at this, e2⟩
    generalize low w (need c q) = x at a lw ⊢
    have ks : (sends c .Kept f U t).kind = .Kept := rfl
    generalize sends c .Kept f U t = s at ks ⊢
    generalize hy : newNode s.ring s.count s.round 0#u32 .Shown (addShown s.ring s.count s.round false x.2).2 = y
    have b : Next (fun _ => True) (addShown s.ring s.count s.round false x.2).2 y.2 1 :=
      hy ▸ next_node (c := (addShown s.ring s.count s.round false x.2).2) a.room _
    have e := (a.same (c'' := (addShown s.ring s.count s.round false x.2).2)).trans b
    have q := e.lay p
    generalize hz : ({ s with mask := some x.1, «public» := _, out := _, read := true } : Step) = z
    have es : (addStep z y.2).2.plan.steps.val = y.2.plan.steps.val ++ [z] := snoc_val _ (by have := e.room.2.1; omega)
    have o : Over y.2.plan (addStep z y.2).2.plan := ⟨⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => .refl _⟩, es ▸ List.prefix_append ..⟩
    have g := q.grow o (fun r u v => absurd v (not_lt.2 u)) (fun t ht => (List.mem_append.1 (es ▸ ht)).imp id fun m u hu => by
      rw [List.mem_singleton.1 m, ← hz] at hu
      cases hu
      exact .inr ⟨by rw [List.mem_singleton.1 m, ← hz]; exact ks, (lw.wider b.wider).wider o⟩) (fun _ a => .inl a) rfl
    exact ⟨g.1, g.2, g.3, g.4⟩
  all_goals exact ⟨p.1, p.2, p.3, p.4⟩
theorem built_lay (h : Built c n) (hk : ok → c.refused = false) : Lay ok c.plan := by
  induction h with
  | new t p m _ _ _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Build.new]
  | pack _ _ ih => exact ih hk
  | call x b hx h1 h2 ih => exact call_lay b.sound x hx hk (ih fun o => (May.extends ⟨_, b, hx, by omega⟩).refused (hk o))

theorem next_source (h : Space c (k + 1)) (y ring count) : Next B c (source y ring count c).2 k ∧
    Fresh (source y ring count c).2.plan (source y ring count c).1.val .Source y :=
  let ⟨a, b, _⟩ := next_drawn (B := B) (c := need c (¬ Inner ring)) h .Source y ring count false (.inl nofun)
  ⟨⟨a.room, a.wider, a.slot, a.fixed, a.lay, a.clear⟩, b⟩
theorem next_nu (j) (h : Space c (k + 4)) : Next B c (nuOf j c).2 k := by
  have a := (next_source (B := B) (k := k + 3) h (.Known (word j) 0#u32) .Residue 9#usize).1
  simp only [nuOf, run_bind, run_pure]
  exact a.trans (next_input a.room ..)
theorem next_sums (r x) (h : Space c (k + 4)) : Next B c (sumsOf r x c).2 k := by
  have a := next_told (B := B) (k := k + 3) h (bare (word (r + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1))) rfl
  exact a.trans (next_input a.room ..)
theorem next_coin (r) (h : Space c (k + 2)) : Next B c (coin r c).2 k ∧ Coin (coin r c).2.plan (coin r c).1.val := by
  obtain ⟨a, a1⟩ := next_source (B := B) (k := k + 1) h .All .K 1#usize
  have b := next_opened (B := B) a.room ⟨vec [], some (source .All .K 1#usize c).1, none⟩ c.plan.parties.narrow (word r) 8
  obtain ⟨s, e, f⟩ : ∃ s, (coin r c).2.plan.steps = snoc c.plan.steps s ∧ s.form = some ⟨vec [], some (source .All .K 1#usize c).1, none⟩ :=
    ⟨_, rfl, rfl⟩
  have e : (coin r c).2.plan.steps.val = c.plan.steps.val ++ [s] := e ▸ snoc_val s (by have := h.2.1; omega)
  have v : (coin r c).1.val = c.plan.steps.val.length := word_val (n := c.plan.steps.val.length) (by have := h.2.1; omega)
  refine ⟨a.trans b, by rw [v, e]; simp, _, ?_, a1.wider b.wider⟩
  rw [v, step, e, get_snoc]; exact f
theorem next_dealer (r j s) (h : Space c (k + 7)) : Next B c (dealer r j s c).2 k := by
  rw [dealer_eq]
  dsimp only
  have a0 : Next B c (need c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)) (k + 7) := (Next.refl h).same
  have a1 := a0.trans (next_listed (k := k + 4) a0.room (word j) .K (word (depthOf c.plan j * (depthOf c.plan j + 1))) (word (r + 4)))
  generalize (listed' _ _ _ _ _).2 = c2 at *
  have a2 := a1.trans (next_given (k := k + 3) a1.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32)
  generalize given _ _ _ _ c2 = x at *
  have a3 := a2.trans (next_given (k := k + 2) a2.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32)
  generalize given _ _ _ _ x.2 = y at *
  have a4 := a3.trans (next_given (k := k + 1) a3.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32)
  generalize given _ _ _ _ y.2 = e at *
  have a5 := a4.trans (next_given (k := k) a4.room .K c.plan.terms.slots (word (r + 4)) 0#u32)
  generalize given _ _ _ _ e.2 = z at *
  exact a5.same
theorem next_link (h : Space c (k + 2 ^ 10)) : Next B c (link c).2 k := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  have a := next_loop (B := B) (k := k + 800) nuOf 4 (fun j c k r => next_nu j r) (ownersOf c.plan) (h.mono (by omega))
  have a2 := (loop_lines (c := c) nuOf (fun j _ => nu_lines j) (ownersOf c.plan)).2
  generalize (ownersOf c.plan).mapM nuOf c = x at *
  obtain ⟨b, b1⟩ := next_coin (B := B) (k := k + 700) after (a.room.mono (by omega))
  generalize coin after x.2 = y at *
  have s := next_loop (B := B) (k := k + 500) (sumsOf after) 4 (fun j c k r => next_sums after j r) x.1 (b.room.mono (by omega))
  have s2 := (loop_lines (c := y.2) (sumsOf after) (fun x _ => sums_lines after x) x.1).2
  generalize x.1.mapM (sumsOf after) y.2 = z at *
  obtain ⟨e, e1⟩ := next_coin (B := B) (k := k + 400) (after + 2) (s.room.mono (by omega))
  generalize coin (after + 2) z.2 = u at *
  have d := next_loop (B := B) (k := k) (fun x : ℕ × Sums => dealer after x.1 x.2) 7 (fun j c k r => next_dealer after j.1 j.2 r) z.1
    (e.room.mono (by omega))
  generalize z.1.mapM (fun x : ℕ × Sums => dealer after x.1 x.2) u.2 = v at *
  have f := (((a.trans b).trans s).trans e).trans d
  refine ⟨f.room, ⟨f.wider.1, f.wider.2, f.wider.3⟩, f.slot, f.fixed, fun p => ⟨(f.lay p).1, (f.lay p).2, (f.lay p).3, ?_⟩, f.clear⟩
  rintro _ ⟨⟩ i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact b1.wider ((s.trans e).trans d).wider
  · exact e1.wider d.wider

theorem next_blinded (h : Space c (k + 17)) (h0 : c.slot.val = 0) (whole count) {slots : ℕ} (hs : slots ≤ 16) (cl : Clear c.plan (unitOf whole)) :
    let b := blinded whole count slots c
    Next (· ≠ unitOf whole) c b.2 k ∧ b.1.2.length = slots ∧ Fresh b.2.plan b.1.1.val .Blind .All ∧
      ∃ i, (node b.2.plan b.1.1.val).op = .Drawn i 0#usize ∧ ∀ w ∈ b.1.2, Starts b.2.plan w i := by
  obtain ⟨a, a1, a2, a3⟩ := next_drawn (B := (· ≠ unitOf whole)) (k := k + 16) h .Blind .All whole count false (.inr ⟨cl, fun _ => id⟩)
  have sp : spot c .Blind .All whole = _ := spot_new cl
  have bf := before_new c .Blind .All whole (by omega)
  have gl := grown_length c .Blind .All whole count
  have gs := grown_spot c .Blind .All whole count
  have wv : (word c.plan.regions.val.length).val = c.plan.regions.val.length := word_val (by have := h.2.2.1; omega)
  have op : (node (drawn .Blind .All whole count false c).2.plan (drawn .Blind .All whole count false c).1.val).op =
      .Drawn (word c.plan.regions.val.length) 0#usize := by
    rw [a3]; show Op.Drawn (word (spot c .Blind .All whole)) (before c .Blind .All whole).len = _; rw [sp, bf]; rfl
  rw [sp, bf, ← a2] at gs
  rw [sp, ← a2] at gl
  unfold blinded
  dsimp only
  generalize drawn .Blind .All whole count false c = x at *
  rw [show x.2.plan.regions.val.length - 1 = c.plan.regions.val.length by omega]
  obtain ⟨b, b1, b2⟩ := next_copies (B := (· ≠ unitOf whole)) (k := k) .Blind whole count (unitOf whole) false (word c.plan.regions.val.length) hs
    (fun _ => some (word c.plan.regions.val.length)) (fun _ _ => rfl) a.room (.inr fun _ => id) (by omega) fun s hs => by
      rw [wv, region, gs]
      refine ⟨rfl, ?_, hs, rfl, rfl, rfl, rfl, by simp [apartRegionAs, opensAs], rfl, .inr rfl⟩
      show (slotOf c whole).val = 0
      unfold slotOf; split
      · rfl
      · exact h0
  exact ⟨a.trans b, b1, a1.wider b.wider, _, (b.wider.nodes.2 _ a1.1).trans op, b2⟩
theorem next_check (h : Space c (k + 2 ^ 10)) (h0 : c.slot.val = 0) (hv : Valid c.plan.terms) (small whole pack levels)
    (cl : Clear c.plan (unitOf whole)) : Next (· ≠ unitOf whole) c (check small whole pack levels c) k := by
  have hl := blocksIn_le c.plan small whole pack (if Binary small then levels else 0)
  simp only [check, checkWith]
  generalize blocksIn c.plan small whole pack (if Binary small then levels else 0) = bl at hl ⊢
  have a := next_loop (B := fun _ => True) (k := k + 100) (fun b : ℕ × ℕ => level whole b.1 b.2) 3
    (fun b c k r => next_masked r (bare (word (c.plan.weighed.val + 1 + b.2)) .Kept whole (word (2 * b.1 - 2)) c.plan.parties.wide)
      .All 0#u32 rfl) bl.zipIdx (h.mono (by simp; omega))
  generalize bl.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at a ⊢
  obtain ⟨last, e, b, lm⟩ : ∃ last : Option (Wire × Place) × Program, (if bl = [] then (none, places.2) else
      (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧ Next (fun _ => True) c last.2 (k + 50) ∧
      ∀ x ∈ last.1, Fresh last.2.plan x.1.val .Mask .All := by
    refine ⟨_, rfl, ?_⟩
    split
    · exact ⟨a.mono (by omega), nofun⟩
    · obtain ⟨d, d1, -⟩ := next_drawn (B := fun _ => True) (k := k + 51) (a.room.mono (by omega)) .Mask .All whole 1#usize false (.inl nofun)
      refine ⟨(a.trans d).trans (next_told d.room _ rfl), ?_⟩
      rintro _ ⟨⟩
      exact d1
  rw [e]
  generalize (if bl ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  · exact b.weak.mono (by omega)
  generalize hS : (if rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val
    then c.plan.terms.slots.val - 1 else 0) = slots
  have s2 : slots ≤ 16 := by unfold Valid at hv; rw [← hS]; split <;> omega
  obtain ⟨d, d1, d2, d3⟩ := next_blinded (k := k + 1) (b.room.mono (by omega)) (b.slot ▸ h0) whole (word (tested * (allTargets c.plan).length)) s2
    (b.clear _ trivial cl)
  generalize blinded whole (word (tested * (allTargets c.plan).length)) slots last.2 = x at *
  have f := b.weak.trans d
  have r := f.room
  refine ⟨?_, ⟨f.wider.1, f.wider.2, f.wider.3⟩, f.slot, f.fixed, fun p => ?_, f.clear⟩
  · unfold Space at *
    dsimp only
    rw [snoc_val _ (by omega), List.length_append, List.length_singleton]
    omega
  · have q := f.lay p
    refine ⟨q.1, q.2, fun g hg => ?_, q.4⟩
    dsimp only at hg
    rw [snoc_val _ (by have := r.2.2.2; omega)] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact q.3 g hg
    · obtain rfl := List.mem_singleton.1 hg
      refine ⟨fun y hy => (lm y hy).wider d.wider, d2, ?_⟩
      dsimp only
      rw [vec_val (by omega)]
      exact d3

theorem checked_lay (h : Built c n) (hk : ok → c.refused = false) : Lay ok (checked (weigh (linked (opening c)))).plan := by
  have R := space h.sound
  have p := built_lay h hk
  have a : Next (fun _ => True) (opening c) (linked (opening c)) (2 ^ 19) := by
    unfold linked
    split
    · exact next_link (c := opening c) (R.mono (by omega))
    · exact .refl (R.mono (by omega))
  have p0 : Lay ok (opening c).plan := ⟨p.1, p.2, p.3, p.4⟩
  have c0 : ∀ x, Clear (opening c).plan x := fun x r hr e => by
    rcases h.unclosed.2.2 (region c.plan r) (get_mem hr) with o | o <;> exact absurd (o.symm.trans e) nofun
  have s0 : (linked (opening c)).slot.val = 0 := by rw [a.slot]; rfl
  have v0 : Valid (linked (opening c)).plan.terms := by rw [a.fixed]; exact h.sound.terms
  have c1 := fun x => a.clear x trivial (c0 x)
  have p1 := a.lay p0
  unfold checked
  generalize linked (opening c) = d at *
  generalize levelsOf (weigh d) = l
  generalize bitsOf (weigh d) = z
  have b := next_check (c := weigh d) (k := 2 ^ 18) (a.room.mono (by omega)) s0 v0 .Bit .K 256 l (c1 _)
  have e := next_check (k := 2 ^ 17) (b.room.mono (by omega)) (b.slot ▸ s0) (b.fixed ▸ v0) .Residue .F 11 l (b.clear _ (by simp [unitOf]) (c1 _))
  have f := next_check (k := 2 ^ 16) (e.room.mono (by omega)) (e.slot ▸ b.slot ▸ s0) (e.fixed ▸ b.fixed ▸ v0) (.Z z) (.L z) 256 l
    (e.clear _ (by simp [unitOf]) (b.clear _ (by simp [unitOf]) (c1 _)))
  have g := next_check (k := 2 ^ 15) (f.room.mono (by omega)) (f.slot ▸ e.slot ▸ b.slot ▸ s0) (f.fixed ▸ e.fixed ▸ b.fixed ▸ v0) .P .Six 6 l
    (f.clear _ (by simp [unitOf]) (e.clear _ (by simp [unitOf]) (b.clear _ (by simp [unitOf]) (c1 _))))
  have i := next_check (k := 0) (g.room.mono (by omega)) (g.slot ▸ f.slot ▸ e.slot ▸ b.slot ▸ s0) (g.fixed ▸ f.fixed ▸ e.fixed ▸ b.fixed ▸ v0)
    .Large .Large6 1 l (g.clear _ (by simp [unitOf]) (f.clear _ (by simp [unitOf]) (e.clear _ (by simp [unitOf]) (b.clear _ (by simp [unitOf]) (c1 _)))))
  exact i.lay <| g.lay (f.lay (e.lay (b.lay ⟨p1.1, p1.2, p1.3, p1.4⟩)))

end Refine.SeedEngine.Batch.Build.Laid
