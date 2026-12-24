import ExactSeeds.Robust.Proof.SchedTruthPath
/-! The true reply of a place stays after its round. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {u v : X.G.Sight} {a i n : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}

namespace Lasting
/-- The parts of the form of a place stay. -/
theorem part_stays (h : X.Grown u) (p : X.After u v) {x} (q : u.Holds X.t a (.plain c x)) (U : X.G.Store) (t) :
    (v.seen a).part X.A U u.full c x t = (u.seen a).part X.A U u.full c x t := by
  obtain ⟨r, k⟩ := run_of fun o => ((h.holds_lt q).2.2.2 o).2.2 c x rfl
  have N := named p a
  have ne (n : u.step X.t ≠ .top) : u.view ≠ [] := fun e => n (step_run k ▸ step_top.2 e)
  have C (n : u.step X.t ≠ .top) := chal_stays h p (.inr (ne n)) a
  match c, x, q with
  | .two, .top .., _ => exact N.top ..
  | .short, .fetch .., ⟨_, _, side, s, _⟩ => exact N.fetch (C (by simp [s])) ..
  | .short, .shift x, ⟨_, m, side, s, o⟩ =>
    refine N.shift (C (by simp [s])) (fun f i => got_stays p fun w l ⟨_, m', side', s', o'⟩ => ?_) t
    obtain rfl := side_eq o o'
    rw [(after_key l).2.2.1] at m'
    simp only [f, Bool.false_eq_true, false_or] at m m'
    rcases reflTransGen_iff_eq_or_transGen.1 l with rfl | l
    · omega
    · have := rises l
      rw [shift_len s, shift_len s'] at this
      omega
  | .two, .mark x, ⟨_, side, s, o⟩ =>
    refine N.mark (got_stays p fun w l ⟨_, _, side', s', o'⟩ => ?_) _ t
    obtain rfl := side_eq o o'
    have := after_len l
    rw [mark_len s, shift_len s'] at this
    split at this <;> omega
  | .long, .low j, ⟨g, s⟩ =>
    refine N.low (C (by simp [s])) (gate_stays p fun w g' l s' => once h l (z := .plain .long (.low j)) ⟨g, s⟩ ⟨g', s'⟩) ?_ _ j t
    have tp (j i) : (v.seen a).got (.plain .two (.top j i)) = (u.seen a).got (.plain .two (.top j i)) :=
      got_stays p fun w l m => ne (by simp [s]) (List.prefix_nil.1 (top_view m.1 ▸ after_view l))
    funext j
    simp only [Seen.tops, tp]
  | .long, .band j, ⟨g, D, s, _⟩ =>
    have n := ne (by simp [s])
    have ends : u.Ends X.t := by simp [Sight.Ends, s]
    rw [step_run k] at s
    obtain ⟨b, V, _, e, s₀, -⟩ := step_band s
    refine N.band (gate_stays p fun w g' l s' => ?_) (doubt_stays p fun w g' D' l s' => ?_) _ j t
    all_goals
      rw [step_after h l.to_reflTransGen k n] at s'
      have m := after_view l.to_reflTransGen
      have lt := (rises l).resolve_right fun o => o.1 ends
    · rw [← (low_unique s₀ s' ((e ▸ List.prefix_append _ _ : b <+: u.view).trans m) List.prefix_rfl (.inl rfl)).1, e] at lt
      simp at lt
    · rw [(band_unique s s' m List.prefix_rfl (.inl rfl)).1] at lt
      omega
  | .long, .release _, s =>
    rcases p.cases_head with rfl | ⟨_, ⟨_, _, t, -⟩, -⟩
    · rfl
    · exact (t.1.2 a s).elim

/-- The tests of two views of one task have the same frame, and their attempts stand at the same positions. -/
theorem test_after (p : X.After u v) : (v.test k a).T = (u.test k a).T ∧ (v.test k a).mode = (u.test k a).mode ∧
    (v.test k a).covers = (u.test k a).covers ∧ ∀ i, ∃ b, (u.test k a).seen i = u.seen b ∧ (v.test k a).seen i = v.seen b := by
  obtain ⟨-, o, -, m, -⟩ := after_key p
  unfold Sight.test
  rw [after_task p, o, m]
  cases u.task
  exacts [⟨rfl, rfl, rfl, fun _ => ⟨_, rfl, rfl⟩⟩, ⟨rfl, rfl, rfl, fun _ => ⟨_, rfl, rfl⟩⟩]
theorem test_lead (l : u.au = true → a = 0) : (u.test k a).seen 0 = u.seen a := by
  unfold Sight.au Sight.mode at l
  unfold Sight.test
  cases h : u.task
  · rfl
  · rw [h] at l
    rw [l rfl]
    rfl
/-- The claim after some levels stays from the round of the next level on, or from Open on. -/
theorem folded_stays (h : X.Grown u) (p : X.After u v) (l : c ≠ .long) (o : u.au = true → a = 0) (q : u.clock X.t = some (a, i))
    (e : n + (u.levels + 1) = i + (X.G.blocks #u.O u.mode c).length) (U : X.G.Store) :
    Twin (u.test .first a) (v.test .first a) c ∧ (v.test .first a).folded X.A U c n = (u.test .first a).folded X.A U c n := by
  have len : u.au = true ∨ (4 ≤ u.view.length ∧ (c = .two → 5 ≤ u.view.length)) := by
    refine (Classical.em _).imp_right fun f => ?_
    obtain ⟨r, k⟩ := run_of f
    rcases clock_cases q with ⟨s, -, rfl⟩ | ⟨g, s, -⟩
    · refine ⟨by rw [mark_len s]; rfl, ?_⟩
      rintro rfl
      have := (X.fits.engine.folds #u.O u.mode .two l).2.2.2.1
      simp only [reduceCtorEq, and_false, if_false] at this
      unfold Sight.levels at e
      omega
    · have := (step_tail (a := a) (g := g) (by rw [← step_run k, s]; rfl)).length
      omega
  have later {w t} (r : X.After u w) (k : w.level X.t c = some (a, t)) : n ≤ t := by
    obtain ⟨-, j, k, -, e'⟩ := level_clock k
    rw [(after_levels (c := c) r).1, (after_levels r).2] at e'
    rcases reflTransGen_iff_eq_or_transGen.1 r with rfl | r
    · obtain rfl : i = j := by simpa [q] using k
      omega
    · have := clock_rises h r q k
      omega
  have got (b c' x) (m : c' = .short ∨ c' = c) : (v.seen b).got (.plain c' x) = (u.seen b).got (.plain c' x) := by
    refine got_stays p fun w r k => ?_
    have := after_len r
    rcases len with f | len
    · exact (((grown_after h r).holds_lt k).2.2.2 ((after_key r).2.2.2.2.1.trans f)).2.2 _ _ rfl
    · match c', x, m, k with
      | .short, _, _, k => have := short_len k; omega
      | .two, _, m, k =>
        have := two_len k
        have := len.2 (m.resolve_left nofun).symm
        omega
      | .long, _, m, _ => exact m.elim nofun fun m => l m.symm
  have lead : (v.test .first a).seen 0 = v.seen a := test_lead fun f => o ((after_key p).2.2.2.2.1 ▸ f)
  obtain ⟨e₁, e₂, e₃, s⟩ := test_after (k := .first) (a := a) p
  have w : Twin (u.test .first a) (v.test .first a) c := by
    refine ⟨e₁, e₂, e₃, l, fun i => ?_, fun i => ?_, fun i x => ?_, fun i x => ?_, ?_⟩
    iterate 4 obtain ⟨b, s, s'⟩ := s i; rw [s, s']; rotate_left
    · rw [lead, test_lead o]
      refine wt_stays p fun w j r k _ m => ?_
      have := clock_rises h r q k
      omega
    · exact named p b
    · exact chal_stays h p (len.imp_right fun m e => by simp [e] at m) b
    · exact got b c x (.inr rfl)
    · exact got b .short x (.inl rfl)
  refine ⟨w, w.folded (fun j m f => ?_) fun j f => ?_⟩ <;> rw [lead, test_lead o]
  · refine got_stays p fun w r k => ?_
    have := later r k.2.1
    omega
  · refine z_stays p fun w r k => ?_
    have := later r k
    omega
end Lasting

theorem Setup.truth_stays (V : X.Vals) (h : X.Grown u) (p : X.After u v) (q : u.Holds X.t a z) : V.truth v a z = V.truth u a z := by
  have o (f) := ((h.holds_lt q).2.2.2 f).1
  match z, q with
  | .plain c x, q => simp only [Vals.truth, Vals.plain, (after_key p).2.2.1, Lasting.part_stays h p q]
  | .level _ c n m, q =>
    obtain ⟨l, i, k, -, e⟩ := Lasting.level_clock q.2.1
    obtain ⟨w, f⟩ := Lasting.folded_stays h p l o k e V.store
    simp only [Vals.truth, Vals.level, Test.atNode, f, w.blocks, (w.named 0).tag]
    rw [w.au]
  | .opened _ c s, q =>
    obtain ⟨w, f⟩ := Lasting.folded_stays h p q.2.2.1.2.1 o q.2.1 (Nat.add_comm _ _) V.store
    simp only [Vals.truth, Vals.opened, w.blocks]
    rw [Lasting.test_blocks, f]
end ExactSeeds.Robust.Proof
