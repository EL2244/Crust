import Refine.OutsideTables.Proof.Coordinator.Finish
/-! # Rounds -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

variable {f : Live} {x : coordinator.Run} {g : Record}
theorem Room.counts {n} (h : Room n b) (t : Tally) (k : ∀ x ∈ [t.lists, t.masked, t.tested, t.passed] ++ t.spent, x < 2 ^ 62 + n) : Room n { b with counts := t } :=
  ⟨k, h.2⟩
theorem ends_room (h : Room (2 ^ 33) b) (o : Out g.profile b f) (K) : Room (2 ^ 36) (b.ends g f K) := by
  have sz := o.size.2; have ow := o.owed.1
  refine ⟨fun y hy => ?_, by have := h.2.1; simp [Board.ends, Board.sweep, Board.inPool]; omega, ?_, fun y hy => ?_⟩
  · rcases List.mem_append.1 hy with c | c
    · have := h.1 y (List.mem_append_left _ c); omega
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
      simp only [Board.ends, Board.sweep, Board.inPool, List.getElem_mapIdx, List.length_mapIdx] at hi ⊢
      have := h.1 _ (List.mem_append_right _ (List.getElem_mem hi))
      refine lt_of_le_of_lt (Nat.add_le_add_left List.countP_le_length _) ?_
      simp only [List.length_append, List.length_cons, List.length_map, List.length_take]; omega
  · refine lt_of_le_of_lt (List.length_filter_le ..) ?_
    have := h.2.2.1; simp only [Board.inPool, List.length_map]; omega
  · have one : ∀ y ∈ (freed g b f (K.elim f.positions.length fun _ => f.answered) (K.elim f.positions.length fun _ => f.picks.length)
        (K.elim (entry 7 f.coin 0 []) fun κ => entry 6 f.coin (f.answered - 1) (showBytes g.profile 1 κ))).pools,
        y.owed.length < 2 ^ 34 ∧ y.attempts.length < 2 ^ 34 ∧ y.kits.length < 2 ^ 34 ∧ y.coins.length < 2 ^ 34 := fun y hy => by
      rcases mem_modify hy with c | ⟨z, hz, rfl⟩
      · have := h.2.2.2 y c; omega
      · have := h.2.2.2 z (List.mem_of_getElem? hz)
        simp only [List.length_append, List.length_map, List.length_drop, List.length_singleton]
        split
        · omega
        · simp only [List.length_nil]; omega
    rcases mem_modify hy with c | ⟨z, hz, rfl⟩
    · have := one y c; omega
    · have := one z (List.mem_of_getElem? hz)
      have l := List.length_filter_le (fun s : Stored => decide (s.left = 0))
      have := h.2.2.1
      refine ⟨?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      simp only [List.length_append, List.length_map]
      refine lt_of_le_of_lt (Nat.add_le_add_left (l _) _) ?_
      simp only [Board.inPool, List.length_map]; omega
theorem asked_facts (a : After p f) (s : Schedule) (hs : Suits s) : let y := Board.asked f s
    Alike f y.1 ∧ y.1.picks = f.picks ∧ y.1.seeds = f.seeds ∧ y.1.numbers = f.numbers ∧ y.1.checks = f.checks ∧ y.2 ≤ 16 ∧
    (f.positions.length ≤ 16 → y.1.last.length ≤ 18) ∧
    ∀ picks : List Chosen, f.answered < f.positions.length ∨ f.pass ≠ none → 1 ≤ f.positions.length ∧ f.positions.length ≤ 16 → 0 < keepers p →
      f.owed.length ≤ 255 ∧ (∀ e ∈ f.owed, Owed p e) → picks.length = min f.positions.length (f.picks.length + y.2) - f.picks.length →
      FitLive p { y.1 with picks := f.picks ++ picks, last := y.1.last ++ (List.range' f.picks.length picks.length).map (2, ·) } := by
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, nb, sd, ps, -, -⟩ := a
  have w := hs.2.2.2
  have al : Alike f f := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ne : 0 < keepers p → f.seeds ≠ [] := fun k e => by rw [e] at sd; simp at sd; omega
  unfold Board.asked
  dsimp only
  split
  · refine ⟨al, rfl, rfl, rfl, rfl, by simp, by simp, fun pk _ sz k ow l => ⟨by simp; omega, nb, ow, ?_⟩⟩
    obtain rfl : pk = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [if_neg (ne k), if_neg ‹_›]
    exact ⟨sd, by simp, [(5, f.answered - 1)], by simp [o4, o5], ps ‹_›, by simp⟩
  have np : f.pass = none := not_not.1 ‹_›
  have pd : ∀ n, (if s.width.val = 0 then 1 else 0) * n ≤ n := fun n => by split <;> omega
  split
  · have := pd (f.picks.length - f.opened)
    refine ⟨al, rfl, rfl, rfl, rfl, by split <;> omega, fun _ => by simp only [List.length_append, List.length_cons, List.length_map, List.length_range']; cases s.early <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_nil, List.length_singleton] <;> omega,
      fun pk _ sz k ow l => ⟨by simp only [List.length_append]; omega, nb, ow, ?_⟩⟩
    simp only [if_neg (ne k), np, if_true]
    refine ⟨sd, by simp, _, by simp only [o4, o5, List.length_append, Nat.add_sub_cancel_left]; rfl, .inr ⟨by omega, ?_⟩⟩
    cases s.early <;> simp
  split
  · refine ⟨al, rfl, rfl, rfl, rfl, by split <;> omega, fun _ => by simp; omega, fun pk _ sz k ow l => ⟨by simp only [List.length_append]; omega, nb, ow, ?_⟩⟩
    simp only [if_neg (ne k), np, if_true]
    exact ⟨sd, by simp; omega, [], by simp only [o4, o5, List.length_append, Nat.add_sub_cancel_left], .inl rfl⟩
  · refine ⟨al, rfl, rfl, rfl, rfl, by omega, by simp, fun pk op sz k ow l => ⟨by simp only [List.length_append]; omega, nb, ow, ?_⟩⟩
    simp only [if_neg (ne k), np, if_true]
    have := op.resolve_right (not_not.2 np)
    exact ⟨sd, by simp; exact List.ne_nil_of_length_pos (by omega), [], by simp [o4, o5], .inl rfl⟩

variable [X : Ext]
theorem over_spec (W : Words64) (h : Core c b) (o : Out c.record.profile b f) (e : Ending x f) (m : Room (2 ^ 33) b) (pass : Option Both) {K}
    (hp : Option.Rel (Has (6 * keepers c.record.profile, 2 * keepers c.record.profile)) pass K)
    (ha : K ≠ none → 0 < f.answered ∧ (nats x.asked.val)[1]! = f.answered ∧ x.picks.val.length = f.picks.length) :
    Coordinator.end c x pass ⦃ d => Moved c d (b.ends c.record f K) ∧ Coordinator.resume d ⦃ Gave next c ((b.ends c.record f K).resume c.record) ⦄ ⦄ :=
  spec_mono (end_spec W h o e m pass hp ha) fun d k => have a := k.moved (ends_fit o h.named K)
    ⟨a, spec_mono (resume_spec W a.1 (ends_room m o K)) fun _ q => gave_after k.2 (k.2.1 ▸ q)⟩
theorem next_spec {aes} (hX : Standard X aes) (h : Core c b) (o : Out c.record.profile b f) (e : IsLive c.record.profile x f) (a : After c.record.profile f)
    (m : Room (2 ^ 32 + 64) b) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 20) {i μ y} (em : b.message = some (i, μ))
    (ey : b.next c.record f μ (bytes out.val) = some y) : Coordinator.next c x out ⦃ Gave next c y ⦄ := by
  have W := hX.words
  have := umax W
  have row := h.row
  have z := sizes row
  have ord := a.order
  have sz := o.size
  have ⟨p1, p2, p3, p4, p5⟩ := h.plain
  obtain ⟨⟨j, mu⟩, ec, rfl⟩ : ∃ t, c.message = some t ∧ bytes t.2.val = μ := by
    rw [em] at p5; revert p5; cases c.message <;> simp; rintro - rfl; rfl
  have e' : IsLive c.record.profile { x with last := .new _ } { f with last := [] } := ⟨e.names, e.told, e.picks, e.sums, e.asked.1, rfl⟩
  have ea : (nats x.asked.val)[1]! = f.answered := by rw [e.asked.1]; rfl
  have ms := m.1
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at ms
  unfold Coordinator.next
  unfold Board.next at ey
  simp only [ec, uncurry_apply_pair]
  step with asked_at as ⟨n, hn⟩
  rw [ea] at hn
  step as ⟨n1, h1⟩
  rw [contains_eq _ (fun x y => by
    obtain ⟨_, e, r⟩ := spec_imp_exists (Pair.Insts.CoreCmpPartialEqPair.eq_spec core.cmp.PartialEqU8 core.cmp.PartialEqUsize x y _ _ rfl rfl)
    rw [r] at e; exact e.trans (by simp [Prod.ext_iff])), bind_tc_ok, alloc.vec.Vec.clear, bind_tc_ok]
  have resp : (view.RESPOND, n1) ∈ x.last.deref.val ↔ 0 < f.answered ∧ (5, f.answered - 1) ∈ f.last := by
    have mem : (view.RESPOND, n1) ∈ x.last.val ↔ (5, n1.val) ∈ f.last := by
      rw [← e.asked.2, List.mem_map]
      exact ⟨fun q => ⟨_, q, by simp [view.RESPOND]⟩, fun ⟨⟨u, v⟩, q, t⟩ => by
        obtain ⟨t1, t2⟩ := Prod.mk.inj t
        rwa [show view.RESPOND = u from UScalar.eq_of_val_eq (by simp [view.RESPOND, t1]), ← UScalar.eq_of_val_eq t2]⟩
    have v1 : n1.val = (f.answered + (2 ^ 64 - 1)) % 2 ^ 64 := by
      rw [h1, core.num.Usize.wrapping_sub_val_eq, hn, UScalar.size, show UScalarTy.Usize.numBits = 64 from W]; rfl
    rw [deref_val, mem]
    by_cases c : f.answered = 0
    · exact iff_of_false (fun q => by have := a.last _ q; omega) (by omega)
    · rw [show n1.val = f.answered - 1 by omega]; exact ⟨fun q => ⟨by omega, q⟩, (·.2)⟩
  have further : f.pass.filter (fun _ => 0 < f.answered ∧ (5, f.answered - 1) ∈ f.last) = none →
      Coordinator.further c { x with last := .new _ } mu out ⦃ Gave next c y ⦄ := fun q => by
    simp only [q, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ey
    obtain ⟨picks, ep, rfl⟩ := ey
    obtain ⟨al, s1, s2, s3, s4, s5, s6, fit⟩ := asked_facts a b.schedule o.frame.plain.1
    have lk : picks.length = min f.positions.length (f.picks.length + (Board.asked f b.schedule).2) - f.picks.length := by
      simpa using (congrArg List.length (Frazil.Desk.Proof.mapM_eq ep)).symm
    have lr := List.reduceOption_length_le picks
    unfold Coordinator.further
    step with asked_at as ⟨t, ht⟩
    refine spec_bind (Pₘ := fun r : Bool => r = true ↔ f.answered < f.positions.length ∨ f.pass ≠ none) ?_ fun op hop => ?_
    · have lv := Paired.length e.names.2.2
      have : t.val = f.answered := ht.trans ea
      have pass : x.pass.isSome ↔ f.pass ≠ none := by have := e.sums.2.2.1; revert this; cases x.pass <;> cases f.pass <;> simp
      split <;> rw [spec_ok]
      · exact iff_of_true rfl (.inl (by scalar_tac))
      · exact pass.trans ⟨.inr, fun q => q.resolve_left (by scalar_tac)⟩
    step with ask_spec W e' a sz.2 c.schedule (p1 ▸ o.frame.plain.1) as ⟨mk, r1, hm, h1⟩
    rw [← p1] at hm h1
    obtain ⟨a1, a2, a3, a4, a5⟩ := al
    refine spec_bind (pick_spec hX h (o.alike ⟨a1, a2, a3, a4, a5⟩) h1 mu mk (by omega) (by rw [s1, a3]; omega) (by rw [s2, a.seeds]; omega)
      (by have := s6 sz.2; omega) (by omega) (picks := picks) (by rw [s1, a3, hm, ← ep]; congr 1; funext i; simp only [pickOf, a2, a3, a5, s2]; rfl)) ?_
    rintro ⟨good, c1, r2⟩ ⟨hg, g1, en, lv⟩
    dsimp only at hg g1 en lv
    rw [show min (Board.asked f b.schedule).1.positions.length ((Board.asked f b.schedule).1.picks.length + mk.val) - (Board.asked f b.schedule).1.picks.length =
      min f.positions.length (f.picks.length + (Board.asked f b.schedule).2) - f.picks.length by rw [s1, a3, hm], s1] at lv
    have o1 := o.counts { b.counts with masked := b.counts.masked + picks.reduceOption.length } h.spent
    have closing : (Coordinator.end c1 r2 none >>= Coordinator.resume) ⦃ Gave next c ((Board.ends c.record
        { b with counts := { b.counts with masked := b.counts.masked + picks.reduceOption.length } } f none).resume c.record) ⦄ := by
      refine spec_bind (over_spec W g1.1 (g1.2.1 ▸ o1) ⟨by rw [← a1, ← a2, ← a3]; exact en.names, by rw [← s2, ← a4]; exact en.told⟩
        ((m.mono (m := 2 ^ 33) (by omega)).counts _ ?_) none .none (absurd rfl)) fun d k => spec_mono k.2 fun _ q => gave_after g1.2 (g1.2.1 ▸ q)
      simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨by omega, by omega, by omega, by omega, fun y hy => by have := ms.2.2.2.2 y hy; omega⟩
    simp only [uncurry_apply_pair]
    split
    swap
    · rw [if_neg fun q => ‹¬ _› (hop.2 q.1)]; exact closing
    split
    swap
    · rw [if_neg fun q => ‹¬ _› (hg.2 q.2)]; exact closing
    have all := hg.1 ‹_›
    have lv := lv all
    have le : picks.reduceOption.length = picks.length := List.reduceOption_length_eq_iff.2 fun y hy => by cases y; exacts [absurd hy all, rfl]
    have ft := fit picks.reduceOption (hop.1 ‹_›) sz (by omega) o.owed (le ▸ lk)
    rw [le, lk] at ft
    rw [if_pos ⟨hop.1 ‹_›, all⟩]
    obtain ⟨F, hF⟩ : ∃ F : Live, F = { (Board.asked f b.schedule).1 with picks := f.picks ++ picks.reduceOption, last := (Board.asked f b.schedule).1.last ++
      (List.range' f.picks.length (min f.positions.length (f.picks.length + (Board.asked f b.schedule).2) - f.picks.length)).map (2, ·) } := ⟨_, rfl⟩
    have al : Alike f F := by rw [hF]; exact ⟨a1, a2, a3, a4, a5⟩
    have tf : Board.toldFor F = Board.toldFor f := by funext _ _; simp only [hF, Board.toldFor, s3, s4]
    have el := congrArg Live.last hF
    dsimp only at el ft
    rw [← hF] at lv ft ⊢
    rw [← el]
    obtain ⟨l34, -, -, -, fa⟩ := last_facts ft
    refine spec_bind (tell_spec W lv ft.numbers (by omega) (fun e he => by
      obtain ⟨-, u, -, -, v, w, -⟩ := fa e he
      have ord' := ft.order
      exact ⟨by omega, fun q => by have := v q; omega, w⟩) out (by omega)) fun o' ho' => (spec_ok _).2 ?_
    refine ⟨?_, ⟨g1.1.fixed, g1.1.plain, g1.1.pools, g1.1.batches, .some (g1.2.1 ▸ lv), g1.2.1 ▸ (o1.alike al).back ft⟩, g1.2⟩
    simp only [Matches, next, ho', al.2.1, tf]
  have hp := e.sums.2.2.1
  simp only [resp, decide_eq_true_eq]
  split
  swap
  · exact further (Option.filter_eq_none_iff.2 fun _ _ => by simpa only [decide_eq_true_eq] using ‹¬ (_ ∧ _)›)
  rename_i rs
  rcases ex : x.pass with _ | κ <;> rcases ef : f.pass with _ | K <;> rw [ex, ef] at hp <;> cases hp
  · have := further (by rw [ef]; rfl)
    rwa [ex] at this
  rename_i hκ
  simp only [ef, Option.filter_some, rs, and_self, decide_true, if_true, Option.map_eq_some_iff] at ey
  obtain ⟨sig, es, rfl⟩ := ey
  have e'' : IsLive c.record.profile { x with last := .new _, pass := some κ } { f with last := [] } := ex ▸ e'
  unfold Coordinator.passed
  step with finish_spec W h (o.alike (f' := { f with last := [] }) ⟨rfl, rfl, rfl, rfl, rfl⟩) e'' ⟨a.order, a.numbers, a.seeds, a.pass, nofun, nofun⟩ rs.1
    (a.response rs.2) κ hκ mu es as ⟨sg, hs⟩
  have : c.counts.passed.val = b.counts.passed := (congrArg Tally.passed p2).symm
  step as ⟨n2, h2⟩
  have c1 := h.recount { c.counts with passed := n2 }
  rw [show tally { c.counts with passed := n2 } = { b.counts with passed := b.counts.passed + 1 } by simp [tally, p2, h2]] at c1
  refine spec_bind (over_spec W c1 (o.counts _ h.spent) ⟨e.names, e.told.2⟩ ((m.mono (m := 2 ^ 33) (by omega)).counts _ ?_) (some κ) (.some hκ)
    fun _ => ⟨rs.1, ea, e.picks.length_eq⟩) fun d ⟨k, q⟩ => ?_
  · simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, fun y hy => by have := ms.2.2.2.2 y hy; omega⟩
  subst hs
  cases sg
  · exact spec_mono q fun _ t => gave_after (Same.refl c) t
  · have ⟨q1, q2, q3, q4, _⟩ := k.1.plain
    exact (spec_ok _).2 ⟨rfl, ⟨k.1.fixed, ⟨q1, q2, q3, q4, rfl⟩, k.1.pools, k.1.batches, k.1.run,
      fit_idle ⟨k.1.fit.plain, k.1.fit.pools, (k.1.fit.idle o.idle).ledger, nofun⟩ o.idle⟩, k.2⟩
theorem round_spec {aes} (hX : Standard X aes) (h : At c b) (s : Small b) (m : Messages) {y} (ey : b.round c.record (owned m.val) = some y) :
    Coordinator.round c m ⦃ Gave next c y ⦄ := by
  have W := hX.words
  have hr := h.run
  unfold Coordinator.round
  unfold Board.round at ey
  rcases e : b.run with _ | f <;> rcases e' : c.run with _ | r <;> rw [e, e'] at hr <;> cases hr <;> simp only [core.option.Option.take, uncurry_apply_pair]
  · rw [e] at ey; cases ey
    exact (spec_ok _).2 ⟨rfl, by rw [show ({ c with run := none } : Coordinator) = c by rw [← e']]; exact moved_refl h⟩
  rename_i hl
  obtain ⟨h₀, ⟨μ, em⟩, -⟩ := h.fit.run f e
  have c0 : Core { c with run := none } { b with run := none } := ⟨h.fixed, h.plain, h.pools, h.batches, .none⟩
  have o := h.fit.out e
  have ms := s.1
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at ms
  simp only [e, em] at ey
  refine spec_bind (read_spec W c0 o h₀ hl (by dsimp only; omega) m) ?_
  rintro ⟨t, d, r'⟩ ⟨⟨g, sm⟩, lv, tt, al, q⟩
  change Core _ (plus _ (b.read c.record f _).2.tested) at g
  change IsLive _ _ (b.read c.record f _).2.live at lv
  change (b.read c.record f _).2.tested ≤ _ at tt
  change Alike _ (b.read c.record f _).2.live at al
  change match (b.read c.record f _).1 with
    | some why => _
    | none => ∃ out, _ ∧ _ = (b.read c.record f _).2.out ∧ (b.read c.record f _).2.out.length < _ ∧ After _ (b.read c.record f _).2.live at q
  generalize b.read c.record f (owned m.val) = R at g lv tt al q ey
  have e1 : d.record = c.record := sm.1
  have o1 : Out d.record.profile (plus { b with run := none } R.2.tested) R.2.live :=
    e1 ▸ (o.counts { b.counts with tested := b.counts.tested + R.2.tested } c0.spent).alike al
  have room : Room (2 ^ 32 + 64) (plus { b with run := none } R.2.tested) := ((small_room s).mono (by omega)).counts { b.counts with tested := b.counts.tested + R.2.tested } (by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, fun y hy => by have := ms.2.2.2.2 y hy; omega⟩)
  simp only [uncurry_apply_pair]
  obtain ⟨_ | why, R⟩ := R
  · obtain ⟨out, (rfl : t = _), eo, lo, af⟩ := q
    refine spec_mono (next_spec hX g o1 (e1 ▸ lv) (e1 ▸ af) room out (by rwa [← bytes_length, eo]) em ?_) fun _ k => gave_after sm k
    rw [e1, eo, ← ey, ← em]; rfl
  · obtain rfl : t = _ := q
    cases ey
    step with over_spec W g o1 (ending lv) (room.mono (by omega)) none .none (absurd rfl) as ⟨d', k, _⟩
    rw [e1] at k
    exact ⟨rfl, by rw [← em]; exact k.1, Same.trans sm k.2⟩

theorem lists : Lists := fun _ hX _ _ h s => ⟨begin_spec hX.words h s, resume_spec hX.words h ((small_room s).mono (by omega)),
  abandon_spec hX.words h s, fun m _ => round_spec hX h s m⟩

end Refine.OutsideTables.Desk.Proof
