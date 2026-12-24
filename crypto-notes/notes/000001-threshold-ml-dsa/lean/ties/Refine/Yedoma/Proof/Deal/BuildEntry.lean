import Refine.Yedoma.Proof.Deal.BuildWords
/-! # Bins and new entries -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Family)

/-- The last open bin among the first k that fits, or the number of all bins. -/
noncomputable def lastFit (D : Dealing) (j : ℕ) (e : Entry) (k : ℕ) : ℕ :=
  ((List.range k).filter fun i =>
    let b := D.bins[i]!
    b.owner = j ∧ b.slot = e.bitSlot ∧ b.long = e.long ∧ b.late = e.late ∧ b.inputs = []).getLast?.getD D.bins.length
theorem lastFit_le (D : Dealing) (j e) : lastFit D j e D.bins.length ≤ D.bins.length := by
  unfold lastFit
  cases h : List.getLast? _ with
  | none => exact le_rfl
  | some a => exact (List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? h)).1).le

theorem bin_spec {d D} (h : Is d D) (j s : Usize) (e : Entry) (hs : e.bitSlot = s.val) :
    deal.Dealing.bin d j s e.long e.late ⦃ r => r.val = lastFit D j.val e D.bins.length ⦄ := by
  have len : D.bins.length = d.bins.val.length := by simp [h.bins]
  unfold deal.Dealing.bin deal.Dealing.bin_loop
  refine index_loop _ (fun k x => x.val = lastFit D j.val e k) _ _ _ _ (by simp) (by simp [lastFit, len]) ?_ ?_
  · intro i it it' a hi nx h1
    have hi : i.val < d.bins.val.length := by simpa using hi
    simp only [deal.Dealing.bin_loop.body, nx, bind_tc_ok]
    step as ⟨b, hb⟩
    have here : D.bins[i.val]! = Bin.of b := by simp [h.bins, hi, hb]
    have yes (g : b.owner.val = j.val ∧ b.slot.val = e.bitSlot ∧ b.long = e.long ∧ b.late = e.late ∧ b.inputs.val = []) :
        lastFit D j.val e (i.val + 1) = i.val := by
      unfold lastFit
      rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by rw [decide_eq_true_eq, here]; exact g)]
      simp
    have no (g : ¬ (b.owner.val = j.val ∧ b.slot.val = e.bitSlot ∧ b.long = e.long ∧ b.late = e.late ∧ b.inputs.val = [])) :
        (ok (cont (it', a)) : Result (ControlFlow (Span × Usize) Usize)) ⦃ r => ∃ s', r = cont (it', s') ∧ s'.val = lastFit D j.val e (i.val + 1) ⦄ := by
      refine spec_of_eq rfl ⟨_, rfl, h1.trans ?_⟩
      unfold lastFit
      rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by rw [decide_eq_true_eq, here]; exact g)]
      simp
    by_cases a1 : b.owner = j
    · by_cases a2 : b.slot = s
      · by_cases a3 : b.long = e.long
        · by_cases a4 : b.late = e.late
          · refine if_yes a1 (if_yes a2 (if_yes a3 (if_yes a4 ?_)))
            step as ⟨b1, hb1⟩
            by_cases a5 : b.inputs.val = []
            · exact if_yes (by simp [hb1, a5]) (spec_of_eq rfl ⟨_, rfl, (yes ⟨by rw [a1], by rw [a2, hs], a3, a4, a5⟩).symm⟩)
            · exact if_no (by simp [hb1, a5]) (no fun g => a5 g.2.2.2.2)
          · exact if_yes a1 (if_yes a2 (if_yes a3 (if_no a4 (no fun g => a4 g.2.2.2.1))))
        · exact if_yes a1 (if_yes a2 (if_no a3 (no fun g => a3 g.2.2.1)))
      · exact if_yes a1 (if_no a2 (no fun g => a2 (UScalar.eq_of_val_eq (g.2.1.trans hs))))
    · exact if_no a1 (no fun g => a1 (UScalar.eq_of_val_eq g.1))
  · intro it it' a nx h1
    simp only [deal.Dealing.bin_loop.body, nx, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa [len] using h1⟩

theorem file_spec {d D} (h : Is d D) (j s n : Usize) (e : Entry) (hs : e.bitSlot = s.val) (hn : e.count = n.val)
    (small : (D.file j.val e).2.length < lanes ∧ ∀ b ∈ (D.file j.val e).2, b.count < lanes ∧ b.entries.length < lanes) :
    deal.Dealing.file d j s e.long e.late n ⦃ o d' => Owner.of o = (D.file j.val e).1 ∧ d' = { d with bins := d'.bins } ∧
      d'.bins.val.map .of = (D.file j.val e).2 ⦄ := by
  have len : D.bins.length = d.bins.val.length := by simp [h.bins]
  have le := lastFit_le D j.val e
  have := lanes_le
  obtain ⟨B, hB⟩ : ∃ B, B = if lastFit D j.val e D.bins.length = D.bins.length then
    D.bins ++ [⟨j.val, e.bitSlot, e.long, e.late, 0, [], []⟩] else D.bins := ⟨_, rfl⟩
  have eq : D.file j.val e = (.dealer j.val (lastFit D j.val e D.bins.length) B[lastFit D j.val e D.bins.length]!.count,
      B.set (lastFit D j.val e D.bins.length) { B[lastFit D j.val e D.bins.length]! with
        count := B[lastFit D j.val e D.bins.length]!.count + e.count,
        entries := B[lastFit D j.val e D.bins.length]!.entries ++ [D.entries.length] }) := by rw [hB]; rfl
  rw [eq] at small ⊢
  unfold deal.Dealing.file
  step with bin_spec h j s e hs as ⟨a, ha⟩
  rw [← ha] at small hB le ⊢
  clear eq
  dsimp only at small ⊢
  rw [List.length_set] at small
  have first : (if a = d.bins.len then alloc.vec.Vec.push d.bins ⟨j, s, e.long, e.late, 0#usize, .new _, .new _⟩ else ok d.bins) ⦃ v =>
      v.val.map .of = B ∧ a.val < v.val.length ⦄ := by
    by_cases g : a.val = D.bins.length
    · rw [if_pos g] at hB
      refine if_yes (UScalar.eq_of_val_eq (by simpa [len] using g)) (spec_mono (alloc.vec.Vec.push_spec _ _ ?_) fun v hv => ?_)
      · have := small.1; simp [hB] at this; omega
      · simp [hv, hB, h.bins, Bin.of, nats, hs, g]
    · rw [if_neg g] at hB
      exact if_no (fun g' => g (by simp [g', len])) (spec_of_eq rfl ⟨by rw [hB, h.bins], by omega⟩)
  step with first as ⟨v, hv, ha'⟩
  step as ⟨b, hb⟩
  have here : B[a.val]! = Bin.of b := by simp [← hv, ha', hb]
  rw [here] at small ⊢
  have fit := small.2 _ (List.mem_set (by simpa [← hv] using ha') _)
  simp only [Bin.of, hn, nats, List.length_append, List.length_map, List.length_singleton] at fit
  step as ⟨total, ht⟩
  step as ⟨b1, back, hb1, hback⟩
  subst hback
  step as ⟨b2, back, hb2, hback⟩
  subst hback
  have hb2 : b2 = { b with count := total } := by simp [hb2, hb1, hb]
  subst hb2
  step as ⟨v2, hv2⟩
  simp [Owner.of, Bin.of, ← hv, List.map_set, ht, hn, hv2, nats, h.entries]

theorem ite_bind {σ α β : Type} {p : Prop} [Decidable p] (x y : Does σ α) (k : α → Does σ β) :
    (if p then x >>= k else y >>= k) = (if p then x else y) >>= k := by split <;> rfl

variable [X : Engine]
theorem entry_spec {d D} (h : Is d D) (c : gates.Builder) (dealer : Option Usize) (U : U32) (e : deal.Entry) (drawn : Bool)
    (none' : e.source = none) {D' b} (run : D.add (dealer.map (·.val)) U (.of e) drawn (.of c) = some (D', b)) :
    deal.Dealing.entry d c (dealer.elim (.One U) (.Known · U)) e drawn ⦃ i d' c' =>
      i.val = D'.entries.length - 1 ∧ IsDealing d' D' ∧ Builder.of c' = b ∧ D'.code = D.code ∧ D'.preparers = D.preparers ⦄ := by
  obtain ⟨_, t, e1, run⟩ := run_bind.1 run
  rw [ite_bind] at run
  obtain ⟨o, t1, e2, run⟩ := run_bind.1 run
  obtain ⟨_, t2, e3, run⟩ := run_bind.1 run
  obtain ⟨small, e3⟩ := run_need.1 e3
  cases e3
  cases run
  have fam : Dealing.family (dealer.map (·.val)) U = dealer.elim (.One U) (.Known · U) := by cases dealer <;> simp [Dealing.family]
  have := lanes_le
  unfold deal.Dealing.entry
  refine spec_bind (turn_spec c e.slots.2 rfl e1) fun c1 h1 => ?_
  subst h1
  have draw : (if drawn = true then do
      let (r, _) ← deal.width e.long
      let (w, p) ← yedoma.seed_engine.program.Program.source c1.program (dealer.elim (.One U) (.Known · U)) r e.count
      ok ({ c1 with program := p }, some w) else ok (c1, e.source)) ⦃ c2 o' => Builder.of c2 = b ∧ o' = o ⦄ := by
    rw [run_ite] at e2
    cases drawn
    · cases e2
      exact if_no (by simp) (spec_of_eq rfl ⟨rfl, none'⟩)
    · obtain ⟨w, u, e4, e5⟩ := run_map.1 e2
      cases e5
      obtain ⟨p, e6, rfl⟩ := on_some e4
      have e7 := (answers_some.1 e6).2
      simp only [fam, Entry.of, word_of_val] at e7
      refine if_yes rfl ?_
      step as ⟨r, _, hr, _⟩
      simp only [hr, yedoma.seed_engine.program.Program.source, e7, bind_tc_ok]
      exact spec_of_eq rfl ⟨rfl, rfl⟩
  refine spec_bind draw ?_
  rintro ⟨c2, o'⟩ ⟨hc, rfl⟩
  have long : d.entries.val.length + 1 < lanes := by simpa [h.entries] using small.2.1
  cases dealer with
  | none =>
    refine spec_bind (spec_of_eq rfl (p := (· = (d, e.owner))) rfl) ?_
    rintro _ rfl
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (show d.entries.val.length < Usize.max by omega)) fun v hv => ?_
    step as ⟨i, hi⟩
    refine ⟨by simp [hi, hv, h.entries], ⟨h.1, h.2.1, small, ?_⟩, hc⟩
    simp [hv, h.entries, h.bins, h.preparers, h.turn, Entry.of]
  | some j =>
    refine spec_bind (spec_bind (file_spec h j e.slots.1 e.count (.of e) rfl rfl ⟨small.2.2.1, small.2.2.2⟩)
      (Pₖ := fun x => Owner.of x.2 = (D.file j.val (.of e)).1 ∧ x.1 = { d with bins := x.1.bins } ∧
        x.1.bins.val.map .of = (D.file j.val (.of e)).2) fun ⟨_, _⟩ ⟨a, b, c⟩ => spec_of_eq rfl ⟨a, b, c⟩) ?_
    rintro ⟨d1, o1⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have same : d1.entries = d.entries := by rw [g2]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (show d1.entries.val.length < Usize.max by rw [same]; omega)) fun v hv => ?_
    rw [same] at hv
    step as ⟨i, hi⟩
    refine ⟨by simp [hi, hv, h.entries], ⟨by rw [g2]; exact h.1, h.2.1, small, ?_⟩, hc⟩
    rw [g3, show d1.preparers = d.preparers by rw [g2], show d1.turn = d.turn by rw [g2]]
    simp only [Option.map_some, Option.elim_some, ← g1]
    simp [hv, h.entries, h.preparers, h.turn, Entry.of]

end Refine.Yedoma.Deal
