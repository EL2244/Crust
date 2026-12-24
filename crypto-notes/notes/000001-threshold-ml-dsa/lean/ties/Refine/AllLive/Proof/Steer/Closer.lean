import Refine.AllLive.Proof.Steer.Floor
/-! # steer.rs: the closer bound, and the search for the first offset of least score -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

/-- The step at a byte g. -/
def stepOf (cut h g : ℕ) : ℕ := tent (2 * cut) ((g + cut) % 256) + (tent (2 * cut) ((g + cut) % 256) - 2 * h)
def stepAt (cut h : ℕ) (a turned : List U8) (i : ℕ) : ℕ := stepOf cut h (((a[i]!).val + (turned[i]!).val) % 256)
theorem add_steps_spec (a turned : Slice U8) (ha : a.val.length = 64) (ht : turned.val.length = 64) (cut h : U8)
    (hc : cut.val ≤ 127) (hh : h.val ≤ 127) (s : Array U8 64#usize) : all_live.steer.add_steps a turned cut h s ⦃ r =>
      sumOf r ≤ sumOf s + ∑ i ∈ range 64, stepAt cut.val h.val a.val turned.val i ⦄ := by
  unfold all_live.steer.add_steps all_live.steer.add_steps_loop
  refine spec_mono (fill_loop _ (fun j (x : U8) => x.val ≤ (s.val[j]!).val + stepAt cut.val h.val a.val turned.val j)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => sumOf_add fun k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' u _ hi e _ old
    have hi' : i.val < 64 := hi
    unfold all_live.steer.add_steps_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index a i (by omega)) fun y hy => spec_bind (slice_index turned i (by omega)) fun z hz => ?_
    step as ⟨top, etop⟩
    refine spec_bind (tent_spec _ top) fun x hx => spec_bind (array_index u i hi) fun v hv => ?_
    step as ⟨d, ed⟩
    refine spec_bind (Array.update_spec u i _ (by simpa using hi)) fun u' hu => (spec_ok _).2 ⟨_, ?_, congrArg (fun z => cont (it', z)) hu⟩
    rw [add8, add8, hy, hz, etop] at hx
    have b1 := sat_add8 (core.num.U8.saturating_add v x) (core.num.U8.saturating_sub x d)
    have b2 := sat_add8 v x
    rw [sat_sub8] at b1
    rw [stepAt, stepOf, ← hx, ← old _ (.inr le_rfl), ← hv]; omega
  · intro it it' o e
    unfold all_live.steer.add_steps_loop.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
theorem steps_row_spec (a : Array U8 256#usize) (turned : Slice U8) (ht : turned.val.length = 256) (cut h : U8)
    (hc : cut.val ≤ 127) (hh : h.val ≤ 127) (s : Array U8 64#usize) : all_live.steer.steps_row a turned cut h s ⦃ r =>
      sumOf r ≤ sumOf s + ∑ i ∈ range 256, stepAt cut.val h.val a.val turned.val i ⦄ := by
  unfold all_live.steer.steps_row all_live.steer.steps_row_loop
  refine range_loop _ 4 (fun n (x : Array U8 64#usize) =>
    sumOf x ≤ sumOf s + ∑ i ∈ range (64 * n), stepAt cut.val h.val a.val turned.val i) _ _ _ rfl (by simp) (Nat.le_add_right _ _) ?_ ?_
  · intro m it it' u hm e h1
    unfold all_live.steer.steps_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨f', hf'⟩
    step as ⟨g, hg⟩
    refine spec_bind (part_spec a f g 64 (by simp; omega) (by omega)) fun x ⟨s1, s2⟩ => ?_
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step as ⟨j, hj⟩
    refine spec_bind (cut_spec turned k j 64 (by omega) (by omega)) fun z ⟨z1, z2⟩ => ?_
    refine spec_bind (add_steps_spec x z s1 z1 cut h hc hh u) fun u' g1 => ?_
    have e1 : ∑ i ∈ range 64, stepAt cut.val h.val x.val z.val i = ∑ i ∈ range 64, stepAt cut.val h.val a.val turned.val (64 * m.val + i) :=
      sum_congr rfl fun i hi => by rw [stepAt, s2 i (mem_range.1 hi), z2 i (mem_range.1 hi), hf, hk]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Nat.mul_succ, sum_range_add]; omega
  · intro it u e h
    unfold all_live.steer.steps_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem closer_floor_spec (base : Slice (Array U8 256#usize)) (column : Slice (Array U8 768#usize)) (hb : base.val.length = 6)
    (hc : column.val.length = 6) (a : Usize) (ha : a.val ≤ 512) (reach : U8) (hr : reach.val ≤ 127) :
    all_live.steer.closer_floor base column a reach ⦃ r => r.val ≤ wholeScore base.val column.val 0 a.val reach.val ⦄ := by
  unfold all_live.steer.closer_floor all_live.steer.closer_floor_loop
  step as ⟨h, eh⟩
  let S (n : ℕ) := ∑ l ∈ range n, ∑ i ∈ range 256, stepOf (reach.val - h.val) h.val (byteAt base.val column.val 0 a.val l i)
  refine spec_bind (range_loop _ 6 (fun n (x : Array U8 64#usize) => sumOf x ≤ S n) (fun x : Array U8 64#usize => sumOf x ≤ S 6) _ _
    (by simpa using hb) (by simp) ((sumOf_zero _).le.trans (Nat.zero_le _)) ?_ ?_) ?_
  · intro l it it' u hl e h1
    unfold all_live.steer.closer_floor_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index base l (by omega)) fun x hx => spec_bind (slice_index column l (by omega)) fun z hz => ?_
    step as ⟨g, hg⟩
    refine spec_bind (part_spec z a g 256 (by simp; omega) hg) fun c ⟨c1, c2⟩ => ?_
    step as ⟨cut, ec⟩
    refine spec_bind (steps_row_spec x c c1 cut h (by omega) (by omega) u) fun u' g1 => ?_
    have e1 : ∑ i ∈ range 256, stepAt cut.val h.val x.val c.val i =
        ∑ i ∈ range 256, stepOf (reach.val - h.val) h.val (byteAt base.val column.val 0 a.val l.val i) :=
      sum_congr rfl fun i hi => by rw [stepAt, c2 i (mem_range.1 hi), hx, hz, byteAt, Nat.zero_add, ec]; rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [S, sum_range_succ (n := l.val)] at h1 ⊢; omega
  · intro it u e h
    unfold all_live.steer.closer_floor_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · intro u h1
    have b1 : sumOf u ≤ 64 * 255 := sumOf_le u
    have hh : (UScalar.cast .U32 h).val = h.val := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨k, ek⟩
    refine spec_bind (total_spec u) fun x hx => ?_
    have m1 : 4 * h.val * x.val ≤ 4 * 25 * (64 * 255) := Nat.mul_le_mul (by omega) (by omega)
    refine spec_mono (U32.mul_spec (by rw [ek, hh]; scalar_tac)) fun r er => ?_
    rw [er, ek, hh]
    refine (Nat.mul_le_mul_left _ (hx.trans h1)).trans ?_
    simp only [S, wholeScore, rowScore, mul_sum]
    refine sum_le_sum fun l _ => sum_le_sum fun i _ => closer_le ?_
    have := tent_le (cut := reach.val - h.val) (h := h.val) (g := byteAt base.val column.val 0 a.val l i) (by omega)
      (Nat.mod_lt _ (by norm_num))
    rwa [show reach.val - h.val + h.val = reach.val by omega] at this
/-- The score of the offset κ on the rows of the bases. -/
def scoreAt (base : List (Array U8 256#usize)) (column : List (Array U8 768#usize)) (r κ : ℕ) : ℕ :=
  wholeScore base column (6 * (κ / 512)) (startAt (κ % 512)) r
theorem score_spec (base : Slice (Array U8 256#usize)) (column : Slice (Array U8 768#usize)) (hb : base.val.length = 48)
    (hc : column.val.length = 6) (κ : Usize) (hκ : κ.val < 4096) (reach : U8) (hr : reach.val ≤ 127) (best : U32) :
    all_live.steer.score base column κ reach best ⦃ r => r.val ≤ scoreAt base.val column.val reach.val κ.val ∧
      (r.val < best.val → r.val = scoreAt base.val column.val reach.val κ.val) ⦄ := by
  have hn : (Slice.len column).val = 6 := by simpa using hc
  unfold all_live.steer.score
  dsimp only
  step as ⟨d, ed⟩
  step as ⟨turn, et⟩
  refine spec_bind (start_spec turn (by omega)) fun a ea => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [hn] at e1 e3
  refine spec_bind (cut_spec base i1 i3 6 (by omega) (by omega)) fun rows ⟨r1, r2⟩ => ?_
  have ha : a.val ≤ 512 := ea ▸ startAt_le (by omega)
  have same : wholeScore rows.val column.val 0 a.val reach.val = scoreAt base.val column.val reach.val κ.val := by
    unfold scoreAt wholeScore rowScore
    refine sum_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
    rw [byteAt, byteAt, Nat.zero_add, at2, r2 l (mem_range.1 hl), e1, ed, ea, et]; rfl
  refine spec_bind (closer_floor_spec rows column r1 hc a ha reach hr) fun f hf => ?_
  split
  · exact (spec_ok _).2 ⟨same ▸ hf, fun h => absurd h (by scalar_tac)⟩
  · exact same ▸ shift_score_spec rows column r1 hc a ha reach best
theorem lowest_spec (x : Slice U32) (h : 0 < x.val.length) : all_live.steer.lowest x ⦃ r => r.val < x.val.length ⦄ := by
  unfold all_live.steer.lowest all_live.steer.lowest_loop
  refine range_loop _ x.val.length (fun _ (s : Usize) => s.val < x.val.length) _ _ _ (by simp) (by simp) h ?_ ?_
  · intro i it it' s hi e hs
    unfold all_live.steer.lowest_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index x i hi) fun _ _ => spec_bind (slice_index x s hs) fun _ _ => ?_
    split
    · exact (spec_ok _).2 ⟨_, rfl, hi⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · intro it s e hs
    unfold all_live.steer.lowest_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
/-- From a target above the score of some offset, the scan finds the first offset of least score. -/
theorem scan_spec (column : alloc.vec.Vec (Array U8 768#usize)) (base : alloc.vec.Vec (Array U8 256#usize)) (hb : base.val.length = 48)
    (hc : column.val.length = 6) (reach : U8) (hr : reach.val ≤ 127) (floor : alloc.vec.Vec U32) (hl : floor.val.length = 4096)
    (hf : ∀ p < 4096, (floor.val[p]!).val ≤ scoreAt base.val column.val reach.val p) (best : U32) {low : ℕ} (h0 : low < 4096)
    (h1 : scoreAt base.val column.val reach.val low < best.val) :
    all_live.steer.best_offset_loop { start := 0#usize, «end» := 4096#usize } column reach base floor best 0#u32 ⦃ r =>
      FirstLeast (scoreAt base.val column.val reach.val) 4096 r.val ⦄ := by
  generalize hF : scoreAt base.val column.val reach.val = F at hf h1 ⊢
  unfold all_live.steer.best_offset_loop
  refine range_loop _ 4096 (fun n (x : U32 × U32) => (∀ j < n, x.1.val ≤ F j) ∧
    (x.1.val = best.val ∨ x.2.val < n ∧ x.1.val = F x.2.val ∧ ∀ j < x.2.val, x.1.val < F j)) _ _ _ rfl (Nat.zero_le _)
    ⟨none_yet, .inl rfl⟩ ?_ ?_
  · rintro p it it' ⟨b, k⟩ hp e ⟨g1, g2⟩
    unfold all_live.steer.best_offset_loop.body
    dsimp only at g1 g2 ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (vec_index floor p (by omega)) fun f ef => ?_
    have keep (h : b.val ≤ F p.val) : (∀ j < p.val + 1, b.val ≤ F j) ∧
        (b.val = best.val ∨ k.val < p.val + 1 ∧ b.val = F k.val ∧ ∀ j < k.val, b.val < F j) :=
      ⟨fun j hj => if c : j = p.val then c ▸ h else g1 j (by omega), g2.imp id fun g => ⟨by omega, g.2⟩⟩
    split
    · refine spec_bind (score_spec _ _ (by simpa using hb) (by simpa using hc) p hp reach hr b) fun s hs => ?_
      simp only [deref_val, hF] at hs
      split
      · rename_i c
        have c : s.val < b.val := c
        refine spec_bind (UScalar.cast_inBounds_spec .U32 p (by scalar_tac)) fun k' ek => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, .inr ?_⟩
        · by_cases c' : j = p.val
          · exact c' ▸ hs.1
          · exact c.le.trans (g1 j (by omega))
        · exact ⟨by dsimp only; omega, by dsimp only; rw [ek]; exact hs.2 c, fun j hj => c.trans_le (g1 j (ek ▸ hj))⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, keep ((not_lt.1 (show ¬ s.val < b.val from c)).trans hs.1)⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, keep ((not_lt.1 (show ¬ f.val < b.val from c)).trans (ef ▸ hf _ hp))⟩
  · rintro it ⟨b, k⟩ e ⟨g1, g2⟩
    unfold all_live.steer.best_offset_loop.body
    dsimp only at g1 g2 ⊢; rw [e]; simp only [bind_tc_ok]
    have := g1 low h0
    obtain ⟨a1, a2, a3⟩ := g2.resolve_left (by omega)
    exact (spec_ok _).2 ⟨_, rfl, a1, a2 ▸ g1, a2 ▸ a3⟩
end AllLive.Tie.Steer
