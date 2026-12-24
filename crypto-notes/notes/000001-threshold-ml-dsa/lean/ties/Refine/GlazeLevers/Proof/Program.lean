import Refine.GlazeLevers.Proof.Coin.Start
/-! # The program of a block at a party -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms Alike need)
open GlazeLasting.Coin hiding Word.congr
open _root_.Glaze.Lasting (root)

/-- The cells of all coins before round r + 1. -/
def rows (s : Program) (r k : ℕ) : ℕ → F := join s.L.atoms (s.atom k) (s.L.cells s.far (s.atom k) (s.record.q s.L k) (s.record.t s.L k) r)
variable {p : program.Program} {s : Program}
theorem grid (h : ProgramIs p s) : Grid p.cells.val (s.L.atoms + 55) s.L.per (rows s (min s.round s.L.rounds)) := by
  have := h.cells
  simp only [join_rows] at this
  exact Grid.of_holding this
theorem size_spec (h : ProgramIs p s) {β} {f : Usize → Result β} {Q} (hf : ∀ size : Usize, size.val = s.L.atoms + 55 → f size ⦃ Q ⦄) :
    (do let i ← p.tape.atoms; let i1 ← program.FORMED; let size ← i + i1; f size) ⦃ Q ⦄ := by
  have := Layout.Good.atoms_le h.fits.1
  step with atoms_spec h.fits.1 h.tape as ⟨A, hA⟩; step as ⟨i, hi⟩; step as ⟨j, hj⟩
  exact hf j (by omega)
theorem program_next [Ext] (h : ProgramIs p s) :
    p.next ⦃ r => Option.Rel (fun v x => Holding v.val x ∧ x.length = s.L.openings s.round) r s.next ⦄ := by
  unfold program.Program.next Program.next
  have hL : s.L.Good := h.fits.1
  obtain ⟨c1, c3, c4⟩ := h.counts
  have e0 := rounds_len hL h.tape; have e3 := h.tape.2.2.1
  dsimp only
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 .none
  have hr : s.round ≤ s.L.rounds := by scalar_tac
  rw [if_neg (by omega)] at c4 ⊢
  refine size_spec h fun size hs => ?_
  have := Nat.mul_le_mul hL.per_le hL.masks_le; have := hL.per_le; have := hL.each_le s.round
  have := Nat.mul_le_mul hL.per_le (hL.each_le s.round)
  have : p.coins.val * p.tape.masks.val = s.L.per * s.L.masks := by rw [c1, e3]
  simp only [secret_new, secret_deref, bind_tc_ok]
  step as ⟨i4, h4⟩
  have G := grid h
  rw [min_eq_left hr] at G
  generalize hf : (fun k => s.L.opens s.far (s.atom k) (s.record.q s.L k) (s.record.t s.L k) s.round) = f
  have len : ∀ k, (f k).length = s.L.each s.round := fun k => hf ▸ Layout.opens_length _ _ _ _ _ hL _
  refine spec_bind (Pₘ := fun y => Holding y.val ((List.range s.L.per).flatMap f)) ?_ fun y hy => ?_
  · unfold program.Program.next_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Holding y.val ((List.range k).flatMap f)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' y hk e hy
      have hk : k.val < s.L.per := by omega
      have := G.1; have := cell_le (s.L.atoms + 55) hk; have := p.cells.property; have := cell_le (s.L.each s.round) hk
      simp only [program.Program.next_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      step as ⟨i3, h3⟩; step as ⟨i7, h7⟩; rw [hs] at h3
      have : i7.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h7, hs, Nat.succ_mul]
      step as ⟨i8, h8⟩; step as ⟨own, ho, _⟩
      have row := (G.row hk).one
      rw [← h3, show i3.val + (s.L.atoms + 55) = i8.val by omega, ← ho, rows, ← join_flat, ← Layout.cells_map] at row
      step with open_spec (width := 1#usize) (w := 1) hL h.tape rfl (by omega) (c3 ▸ hr) (by rw [c4, c3]; rfl) row
        (by rw [List.length_map, flat_length _ _ _ len]; omega) (wide hy) as ⟨z, hz⟩
      refine ⟨z, rfl, narrow ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, len, List.map_append, ← hf, ← Layout.opens_map]
      rw [List.length_map, c3, ← hf] at hz
      exact hz
    · intro it it' y e hy
      simp only [program.Program.next_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, c1 ▸ hy⟩
  exact (spec_ok _).2 (.some ⟨hy, flat_length s.L.per _ f len⟩)

/-- The opened values once the sums of the first k coins are in. -/
def entered (s : Program) (x : List F) (k i : ℕ) : F :=
  let j := i % (s.L.masks + 1); let a := s.L.served s.round; let e := s.L.each s.round
  if i / (s.L.masks + 1) < k ∧ a ≤ j ∧ j < a + e then x[i / (s.L.masks + 1) * e + (j - a)]! else s.record.opened[i]!
theorem entered_succ (x) (k i) (hr : s.round ≤ s.L.rounds) : (if k * (s.L.masks + 1) + s.L.served s.round ≤ i ∧ i < k * (s.L.masks + 1) + s.L.served s.round + s.L.each s.round
    then x[k * s.L.each s.round + (i - (k * (s.L.masks + 1) + s.L.served s.round))]! else entered s x k i) = entered s x (k + 1) i := by
  have := Layout.served_each hr
  have d := Nat.div_add_mod' i (s.L.masks + 1); have m := Nat.mod_lt i (show 0 < s.L.masks + 1 by omega)
  unfold entered
  dsimp only
  split
  · obtain ⟨j, rfl⟩ : ∃ j, i = k * (s.L.masks + 1) + j := ⟨i - k * (s.L.masks + 1), by omega⟩
    have := split_at (k := k) (show j < s.L.masks + 1 by omega)
    rw [this.1, this.2, if_pos (by omega)]
    exact congrArg (x[·]!) (by omega)
  · by_cases c : i / (s.L.masks + 1) = k
    · rw [c] at d; rw [if_neg (by omega), if_neg (by omega)]
    · exact if_congr (by omega) rfl rfl
theorem take_t (x) (hf : s.record.Fits s.L) {k j} (hk : k < s.L.per) (hj : j ≤ s.L.masks) : (s.take x).record.t s.L k j =
    if s.L.served s.round ≤ j ∧ j < s.L.served s.round + s.L.each s.round then x[k * s.L.each s.round + (j - s.L.served s.round)]! else s.record.t s.L k j := by
  have := split_at (k := k) (show j < s.L.masks + 1 by omega); have lt := cell_lt hk (show j < s.L.masks + 1 by omega)
  rw [← hf.2] at lt
  simp only [Record.t, Program.take, Nat.mod_eq_of_lt hk]
  rw [getElem!_pos _ _ (by simpa using lt), List.getElem_mapIdx, this.1, this.2, getElem!_pos s.record.opened _ lt]
theorem take_opened (x) (hf : s.record.Fits s.L) {i} (hi : i < s.L.per * (s.L.masks + 1)) : (s.take x).record.opened[i]! = entered s x s.L.per i := by
  have : i / (s.L.masks + 1) < s.L.per := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [← hf.2] at hi
  simp only [Program.take, entered]
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_mapIdx, getElem!_pos s.record.opened _ hi]
  exact if_congr (by omega) rfl rfl
theorem rows_keep (hL : s.L.Good) (x) (hf : s.record.Fits s.L) (hr : s.round ≤ s.L.rounds) {k} (hk : k < s.L.per) : rows (s.take x) s.round k = rows s s.round k := by
  have := Layout.served_le (L := s.L) s.round
  exact congrArg (join _ _) (Layout.cells_congr s.L _ _ _ _ hL hr fun j hj => (take_t x hf hk (by omega)).trans (if_neg (by omega)))

set_option maxHeartbeats 1000000 in
theorem take_loop_spec (h : ProgramIs p s) (hr : s.round ≤ s.L.rounds) {sums : Slice U64} {x} (hx : Holding sums.val x) (hn : s.L.per * s.L.each s.round ≤ x.length)
    {size each : Usize} {last : Bool} (hs : size.val = s.L.atoms + 55) (he : each.val = s.L.each s.round) (hl : last = true ↔ s.round = s.L.rounds) :
    program.Program.take_loop ⟨0#usize, p.coins⟩ p.tape.chain p.tape.sources p.tape.masks p.tape.crosses p.tape.rounds p.tape.end p.cells p.round p.used p.record sums
      size last each ⦃ y => Grid y.1.val (s.L.atoms + 55) s.L.per (rows (s.take x) (min (s.round + 1) s.L.rounds)) ∧ y.2.squares = p.record.squares ∧
        Has y.2.opened.val (s.L.per * (s.L.masks + 1)) (entered s x s.L.per) ⦄ := by
  unfold program.Program.take_loop
  have hL : s.L.Good := h.fits.1
  obtain ⟨c1, c3, c4⟩ := h.counts
  rw [if_neg (by omega), Nat.add_zero] at c4
  have e3 := h.tape.2.2.1; have hf := h.record.2.2
  have G := grid h; have X := Has.of hx; have O := Has.of h.record.2.1
  rw [min_eq_left hr] at G; rw [hf.2] at O
  have := X.1; have := sums.property; have := Layout.served_each hr; have := hL.masks_le; have := hL.per_le
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × program.Record × Bool) =>
    Grid y.1.val (s.L.atoms + 55) s.L.per (fun j => if j < k then rows (s.take x) (min (s.round + 1) s.L.rounds) j else rows s s.round j) ∧
      y.2.1.squares = p.record.squares ∧ Has y.2.1.opened.val (s.L.per * (s.L.masks + 1)) (entered s x k) ∧ y.2.2 = last)
    _ _ _ _ (by simp) ⟨G.congr (by simp), rfl, O.congr (by simp [entered]), rfl⟩ ?_ ?_
  · rintro k it it' ⟨c, r, b⟩ hk e ⟨hc, h1, ho, hb⟩
    dsimp only at hc h1 ho hb
    subst hb
    have hk : k.val < s.L.per := by omega
    have := hc.1; have := cell_le (s.L.atoms + 55) hk; have := c.property; have := cell_le (s.L.each s.round) hk
    have := ho.1; have := cell_le (s.L.masks + 1) hk; have := r.opened.property
    simp only [program.Program.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref_mut]
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; rw [he] at h5
    have : i6.val * each.val = k.val * s.L.each s.round + s.L.each s.round := by rw [h6, he, Nat.succ_mul]
    step as ⟨i7, h7⟩; step as ⟨own, hown, _⟩
    have X1 : Has own.val (s.L.each s.round) fun i => x[k.val * s.L.each s.round + i]! := by
      have := X.slice (a := i5.val) (show i7.val ≤ _ by omega)
      rwa [show i7.val - i5.val = s.L.each s.round by omega, ← hown, h5] at this
    step as ⟨i8, h8⟩; rw [e3] at h8
    step as ⟨i9, h9⟩; rw [h8] at h9
    step as ⟨a, ha⟩; step as ⟨i10, h10⟩; step as ⟨s1, back, hs1, hs1', hback⟩
    have : s1.length = own.length := by omega
    step as ⟨s2, hs2⟩
    have ho' : Has (back s2).val (s.L.per * (s.L.masks + 1)) (entered s x (k.val + 1)) := by
      rw [hback, vec_setSlice, hs2, ha, h9, c4]
      exact (ho.setSlice X1 (by omega)).congr fun i _ => entered_succ x k.val i hr
    cases b
    · have hr' : s.round < s.L.rounds := by have := mt hl.2 (by simp); omega
      simp only [Bool.false_eq_true, if_false]
      step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; rw [hs] at h11
      have : i12.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h12, hs, Nat.succ_mul]
      step as ⟨i13, h13⟩; step as ⟨s3, back1, hs3, _, hback1⟩
      have row := (hc.row hk).one
      rw [if_neg (lt_irrefl _), ← rows_keep hL x hf hr hk, ← h11, show i11.val + (s.L.atoms + 55) = i13.val by omega, ← hs3, rows, ← join_flat] at row
      have ea : s.L.each s.round = s.L.asked[s.round]! := if_pos hr'
      have := Layout.served_le (L := s.L) (s.round + 1); rw [Layout.served_succ hr'] at this
      step with take_spec (τ := (s.take x).record.t s.L k.val) (width := 1#usize) (w := 1) hL h.tape rfl (c3 ▸ hr') (by rw [c4, c3]) (by rw [c3, ← ea]; exact X1.1.ge)
        (fun j hj => by
          rw [c3] at hj ⊢
          exact Word.congr (X1.2 j (by omega)) (by rw [take_t x hf hk (by omega), if_pos (by omega), Nat.add_sub_cancel_left])) row as ⟨s4, hs4⟩
      refine ⟨_, rfl, ?_, h1, ho', rfl⟩
      rw [Layout.take_map, join_flat, c3] at hs4
      dsimp only
      rw [hback1, h11, vec_setSlice]
      refine (hc.put hs4.one hk).congr fun j _ y _ => ?_
      by_cases q : j = k.val
      · rw [q, Function.update_self, if_pos (by omega), min_eq_left (by omega)]; rfl
      · rw [Function.update_of_ne q]; split <;> split <;> first | rfl | omega
    · have hr' := hl.1 rfl
      refine (spec_ok _).2 ⟨_, rfl, hc.congr fun j hj y _ => ?_, h1, ho', rfl⟩
      by_cases q : j = k.val
      · rw [q, if_neg (lt_irrefl _), if_pos (by omega), min_eq_right (by omega), ← hr', rows_keep hL x hf hr hk]
      · split <;> split <;> first | rfl | omega
  · rintro it it' ⟨c, r, b⟩ e ⟨hc, h1, ho, -⟩
    simp only [program.Program.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hc.congr fun j hj y _ => by rw [if_pos (by omega)], h1, c1 ▸ ho⟩

theorem program_take {sums : Slice U64} {x} (h : ProgramIs p s) (hr : s.round ≤ s.L.rounds) (hx : Holding sums.val x) (hn : x.length = s.L.openings s.round) :
    p.take sums ⦃ p' => ProgramIs p' (s.take x) ⦄ := by
  unfold program.Program.take
  have hL : s.L.Good := h.fits.1
  obtain ⟨c1, c3, c4⟩ := h.counts
  rw [if_neg (by omega), Nat.add_zero] at c4
  have e0 := rounds_len hL h.tape; have hf := h.record.2.2; have := hL.rounds_le; have := Layout.served_each hr; have := hL.masks_le
  have X := Has.of hx; have := X.1; have := sums.property
  have hn : x.length = s.L.per * s.L.each s.round := hn
  refine size_spec h fun size hs => ?_
  refine spec_bind (Pₘ := fun y => (y.1 = true ↔ s.round = s.L.rounds) ∧ y.2.val = s.L.each s.round) ?_ ?_
  · unfold Layout.each
    split
    · have : s.round = s.L.rounds := by scalar_tac
      simp [this]
    · have hr' : s.round < s.L.rounds := by scalar_tac
      obtain ⟨lt, hR⟩ := round_at hL h.tape hr'
      step as ⟨v, hv⟩
      refine ⟨by simp; omega, ?_⟩
      rw [if_pos hr', ← hL.length_round s.far hr', ← hR.length_eq, hv]; simp [c3]
  rintro ⟨last, each⟩ ⟨hl, he⟩
  dsimp only at hl he
  simp only [Std.uncurry_apply_pair]
  step with take_loop_spec h hr hx (by omega) hs he hl as ⟨c, r, hc, h1, ho⟩
  step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  refine ⟨⟨hL, Nat.succ_le_succ hr⟩, h.tape, ⟨c1, by rw [h4, c3]; rfl, ?_⟩, ?_, ?_, ?_, hf.1, by simp [Program.take, hf.2]⟩
  · show i5.val = s.L.served (s.round + 1) + if s.L.rounds < s.round + 1 then 1 else 0
    rw [h5, c4, he, Layout.each]
    split
    · rename_i q; rw [if_neg (by omega), Layout.served_succ q]; rfl
    · rw [if_pos (by omega), Layout.served_of_le (by omega), Layout.served_of_le (by omega)]
  · simp only [join_rows]; exact hc.holding
  · show Holding r.squares.val _
    rw [h1]; exact h.record.1
  · exact ho.holding (by simp [Program.take, hf.2]) fun i hi => take_opened x hf hi

theorem record_last (w : Words64) {l L r ρ} (k : Usize) (h : LayoutIs l L) (hr : RecordIs r L ρ) : r.last l k ⦃ x => Word x (ρ.last L k.val) ⦄ := by
  unfold program.Record.last
  refine spec_bind (opened_of_spec w h hr k) fun s ⟨n, b, o⟩ => ?_
  step with Lay.masks_spec h as ⟨m, hm⟩
  exact spec_mono (GlazeLasting.Lanes.slice_at o m (by omega)) fun x hx => by rwa [hm] at hx
end Refine.GlazeLevers.Coin
namespace Refine.GlazeLevers

theorem Program.claim : Program.Claim := fun w =>
  ⟨Coin.places_spec w, Coin.squares_spec w, fun h a b c => Aeneas.Std.WP.spec_mono (Coin.spare_sums_spec w h a b c) fun _ r => r.holding_map,
    fun far block _ _ _ _ least _ _ => Coin.program_start w far block least, Coin.program_next, Coin.program_take, fun h => (Aeneas.Std.WP.spec_ok _).2 h.record,
    Coin.record_last w⟩

end Refine.GlazeLevers
