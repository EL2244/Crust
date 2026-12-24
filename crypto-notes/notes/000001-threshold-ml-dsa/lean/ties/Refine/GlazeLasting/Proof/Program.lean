import Refine.GlazeLasting.Proof.Coin.Start
/-! # The program at a party -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

/-- The cells of all coins before round r + 1. -/
def rows (s : Program) (r k : ℕ) : ℕ → F := join s.L.atoms (s.atom k) (s.L.cells s.far (s.atom k) (s.record.q s.L k) (s.record.t s.L k) r)
variable {p : program.Program} {s : Program}
theorem grid (h : ProgramIs p s) : Grid p.cells.val (s.L.atoms + 55) s.L.coins (rows s (min s.round s.L.rounds)) := by
  have := h.cells
  simp only [join_rows] at this
  exact Grid.of_holding this
theorem wide {l : List U64} {x : List F} (h : Holding l x) : Grid l 1 (x.map flat).length ((x.map flat)[·]!) := by
  rw [List.length_map]
  exact (Has.of h).one.congr fun i hi j _ => by rw [getElem!_pos _ i (by simpa)]; simp [hi]
theorem narrow {l : List U64} {x : List F} (h : Grid l 1 x.length ((x.map flat)[·]!)) : Holding l x :=
  (Grid.one (f := (x[·]!)) (h.congr fun i hi j _ => by rw [getElem!_pos _ i (by simpa)]; simp [hi])).holding rfl fun _ _ => rfl
theorem size_spec (h : ProgramIs p s) {β} {f : Usize → Result β} {Q} (hf : ∀ size : Usize, size.val = s.L.atoms + 55 → f size ⦃ Q ⦄) :
    (do let i ← p.tape.atoms; let i1 ← program.FORMED; let i2 ← i + i1; let size ← i2 * p.width; f size) ⦃ Q ⦄ := by
  have := h.fits.1.atoms_le; have hw := h.counts.2.1
  step with atoms_spec h.fits.1 h.tape as ⟨A, hA⟩; step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨k, hk⟩
  exact hf k (by rw [hk, hw]; omega)
theorem flat_length {α : Type} (n e : ℕ) (f : ℕ → List α) (h : ∀ k, (f k).length = e) : ((List.range n).flatMap f).length = n * e := by
  simp [List.length_flatMap, h]

theorem program_next [Ext] (h : ProgramIs p s) :
    p.next ⦃ r => r.2 = p ∧ Option.Rel (fun v x => Holding v.val x ∧ x.length = s.L.openings s.round) r.1 s.next ⦄ := by
  unfold program.Program.next Program.next
  have hL := h.fits.1
  obtain ⟨c1, c2, c3, c4⟩ := h.counts
  have e0 := rounds_len h.tape; have e3 := h.tape.2.2.1
  dsimp only
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, .none⟩
  have hr : s.round ≤ s.L.rounds := by scalar_tac
  rw [if_neg (by omega)] at c4 ⊢
  refine size_spec h fun size hs => ?_
  have := Nat.mul_le_mul hL.coins_le' hL.masks_le; have := hL.coins_le'; have := hL.2.2.2.1; have := hL.each_le s.round
  have := Nat.mul_le_mul hL.coins_le' (hL.each_le s.round)
  have sp : (if s.round = 0 then s.spareSums else []).length = if s.round = 0 then 5 * s.L.groups else 0 := by split <;> simp [Program.spareSums]
  have sl : p.spare.val.length ≤ 320 := by rw [holding_length h.spare, sp]; split <;> omega
  simp only [secret_new, secret_deref, bind_tc_ok]
  step as ⟨i4, h4⟩; rw [c1, e3] at h4
  step as ⟨i6, h6⟩
  have G := grid h
  rw [min_eq_left hr] at G
  generalize hf : (fun k => s.L.opens s.far (s.atom k) (s.record.q s.L k) (s.record.t s.L k) s.round) = f
  have len : ∀ k, (f k).length = s.L.each s.round := fun k => hf ▸ Layout.opens_length ..
  refine spec_bind (Pₘ := fun y => Holding y.val ((List.range s.L.coins).flatMap f)) ?_ fun y hy => ?_
  · unfold program.Program.next_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Holding y.val ((List.range k).flatMap f)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' y hk e hy
      have hk : k.val < s.L.coins := by omega
      have := G.1; have := cell_le (s.L.atoms + 55) hk; have := p.cells.property; have := cell_le (s.L.each s.round) hk
      simp only [program.Program.next_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      step as ⟨i3, h3⟩; step as ⟨i7, h7⟩; rw [hs] at h3
      have : i7.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h7, hs, Nat.succ_mul]
      step as ⟨i8, h8⟩; step as ⟨own, ho, _⟩
      have row := (G.row hk).one
      rw [← h3, show i3.val + (s.L.atoms + 55) = i8.val by omega, ← ho, rows, ← join_flat, ← Layout.cells_map] at row
      step with open_spec hL h.tape c2 (by omega) (c3 ▸ hr) (by rw [c4, c3]; rfl) row
        (by rw [List.length_map, flat_length _ _ _ len]; omega) (wide hy) as ⟨z, hz⟩
      refine ⟨z, rfl, narrow ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, len, List.map_append, ← hf, ← Layout.opens_map]
      rw [List.length_map, c3, ← hf] at hz
      exact hz
    · intro it it' y e hy
      simp only [program.Program.next_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, c1 ▸ hy⟩
  have ly := flat_length s.L.coins _ f len
  have lo : ((List.range s.L.coins).flatMap f ++ if s.round = 0 then s.spareSums else []).length = s.L.openings s.round := by
    rw [List.length_append, ly, sp]; rfl
  have hsp := h.spare
  split
  · step with extend_spec y p.spare.deref (by rw [deref_val, holding_length hy]; omega) as ⟨z, hz⟩
    exact .some ⟨by rw [hz, deref_val]; exact holding_append hy hsp, lo⟩
  · rw [if_neg (by scalar_tac)] at lo ⊢
    exact (spec_ok _).2 ⟨rfl, .some ⟨by simpa using hy, lo⟩⟩

/-- The opened values once the sums of the first k coins are in. -/
def entered (s : Program) (x : List F) (k i : ℕ) : F :=
  let j := i % (s.L.masks + 1); let a := s.L.served s.round; let e := s.L.each s.round
  if i / (s.L.masks + 1) < k ∧ a ≤ j ∧ j < a + e then x[i / (s.L.masks + 1) * e + (j - a)]! else s.record.opened[i]!
theorem split_at {w k j : ℕ} (hj : j < w) : (k * w + j) / w = k ∧ (k * w + j) % w = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  exact ⟨rfl, rfl⟩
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
theorem take_t (x) (hf : s.record.Fits s.L) {k j} (hk : k < s.L.coins) (hj : j ≤ s.L.masks) : (s.take x).record.t s.L k j =
    if s.L.served s.round ≤ j ∧ j < s.L.served s.round + s.L.each s.round then x[k * s.L.each s.round + (j - s.L.served s.round)]! else s.record.t s.L k j := by
  have := split_at (k := k) (show j < s.L.masks + 1 by omega); have lt := cell_lt hk (show j < s.L.masks + 1 by omega)
  rw [← hf.2.1] at lt
  simp only [Record.t, Program.take]
  rw [getElem!_pos _ _ (by simpa using lt), List.getElem_mapIdx, this.1, this.2, getElem!_pos s.record.opened _ lt]
theorem take_opened (x) (hf : s.record.Fits s.L) {i} (hi : i < s.L.coins * (s.L.masks + 1)) : (s.take x).record.opened[i]! = entered s x s.L.coins i := by
  have : i / (s.L.masks + 1) < s.L.coins := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  rw [← hf.2.1] at hi
  simp only [Program.take, entered]
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_mapIdx, getElem!_pos s.record.opened _ hi]
  exact if_congr (by omega) rfl rfl
theorem rows_keep (x) (hf : s.record.Fits s.L) (hr : s.round ≤ s.L.rounds) {k} (hk : k < s.L.coins) : rows (s.take x) s.round k = rows s s.round k := by
  have := Layout.served_le (L := s.L) s.round
  exact congrArg (join _ _) (Layout.cells_congr s.L _ _ _ _ hr fun j hj => (take_t x hf hk (by omega)).trans (if_neg (by omega)))

set_option maxHeartbeats 1000000 in
theorem take_loop_spec (h : ProgramIs p s) (hr : s.round ≤ s.L.rounds) {sums : Slice U64} {x} (hx : Holding sums.val x) (hn : s.L.coins * s.L.each s.round ≤ x.length)
    {size each : Usize} {last : Bool} (hs : size.val = s.L.atoms + 55) (he : each.val = s.L.each s.round) (hl : last = true ↔ s.round = s.L.rounds) :
    program.Program.take_loop ⟨0#usize, p.coins⟩ p.tape.chain p.tape.sources p.tape.masks p.tape.rounds p.tape.end p.width p.cells p.round p.used p.record sums
      size last each ⦃ y => Grid y.1.val (s.L.atoms + 55) s.L.coins (rows (s.take x) (min (s.round + 1) s.L.rounds)) ∧ y.2.squares = p.record.squares ∧
        y.2.spare = p.record.spare ∧ Has y.2.opened.val (s.L.coins * (s.L.masks + 1)) (entered s x s.L.coins) ⦄ := by
  unfold program.Program.take_loop
  have hL := h.fits.1
  obtain ⟨c1, c2, c3, c4⟩ := h.counts
  rw [if_neg (by omega), Nat.add_zero] at c4
  have e3 := h.tape.2.2.1; have hf := h.record.2.2.2
  have G := grid h; have X := Has.of hx; have O := Has.of h.record.2.1
  rw [min_eq_left hr] at G; rw [hf.2.1] at O
  have := X.1; have := sums.property; have := Layout.served_each hr; have := hL.masks_le; have := hL.coins_le'
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × program.Record × Bool) =>
    Grid y.1.val (s.L.atoms + 55) s.L.coins (fun j => if j < k then rows (s.take x) (min (s.round + 1) s.L.rounds) j else rows s s.round j) ∧
      y.2.1.squares = p.record.squares ∧ y.2.1.spare = p.record.spare ∧ Has y.2.1.opened.val (s.L.coins * (s.L.masks + 1)) (entered s x k) ∧ y.2.2 = last)
    _ _ _ _ (by simp) ⟨G.congr (by simp), rfl, rfl, O.congr (by simp [entered]), rfl⟩ ?_ ?_
  · rintro k it it' ⟨c, r, b⟩ hk e ⟨hc, h1, h2, ho, hb⟩
    dsimp only at hc h1 h2 ho hb
    subst hb
    have hk : k.val < s.L.coins := by omega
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
    have ho' : Has (back s2).val (s.L.coins * (s.L.masks + 1)) (entered s x (k.val + 1)) := by
      rw [hback, vec_setSlice, hs2, ha, h9, c4]
      exact (ho.setSlice X1 (by omega)).congr fun i _ => entered_succ x k.val i hr
    cases b
    · have hr' : s.round < s.L.rounds := by have := mt hl.2 (by simp); omega
      simp only [Bool.false_eq_true, if_false]
      step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; rw [hs] at h11
      have : i12.val * size.val = k.val * (s.L.atoms + 55) + (s.L.atoms + 55) := by rw [h12, hs, Nat.succ_mul]
      step as ⟨i13, h13⟩; step as ⟨s3, back1, hs3, _, hback1⟩
      have row := (hc.row hk).one
      rw [if_neg (lt_irrefl _), ← rows_keep x hf hr hk, ← h11, show i11.val + (s.L.atoms + 55) = i13.val by omega, ← hs3, rows, ← join_flat] at row
      have ea : s.L.each s.round = s.L.asked[s.round]! := if_pos hr'
      have := Layout.served_le (L := s.L) (s.round + 1); rw [Layout.served_succ hr'] at this
      step with take_spec (τ := (s.take x).record.t s.L k.val) hL h.tape c2 (c3 ▸ hr') (by rw [c4, c3]) (by rw [c3, ← ea]; exact X1.1.ge)
        (fun j hj => by
          rw [c3] at hj ⊢
          exact Word.congr (X1.2 j (by omega)) (by rw [take_t x hf hk (by omega), if_pos (by omega), Nat.add_sub_cancel_left])) row as ⟨s4, hs4⟩
      refine ⟨_, rfl, ?_, h1, h2, ho', rfl⟩
      rw [Layout.take_map, join_flat, c3] at hs4
      dsimp only
      rw [hback1, h11, vec_setSlice]
      refine (hc.put hs4.one hk).congr fun j _ y _ => ?_
      by_cases q : j = k.val
      · rw [q, Function.update_self, if_pos (by omega), min_eq_left (by omega)]; rfl
      · rw [Function.update_of_ne q]; split <;> split <;> first | rfl | omega
    · have hr' := hl.1 rfl
      refine (spec_ok _).2 ⟨_, rfl, hc.congr fun j hj y _ => ?_, h1, h2, ho', rfl⟩
      by_cases q : j = k.val
      · rw [q, if_neg (lt_irrefl _), if_pos (by omega), min_eq_right (by omega), ← hr', rows_keep x hf hr hk]
      · split <;> split <;> first | rfl | omega
  · rintro it it' ⟨c, r, b⟩ e ⟨hc, h1, h2, ho, -⟩
    simp only [program.Program.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hc.congr fun j hj y _ => by rw [if_pos (by omega)], h1, h2, c1 ▸ ho⟩

theorem program_take {sums : Slice U64} {x} (h : ProgramIs p s) (hr : s.round ≤ s.L.rounds) (hx : Holding sums.val x) (hn : x.length = s.L.openings s.round) :
    p.take sums ⦃ p' => ProgramIs p' (s.take x) ⦄ := by
  unfold program.Program.take
  have hL := h.fits.1
  obtain ⟨c1, c2, c3, c4⟩ := h.counts
  rw [if_neg (by omega), Nat.add_zero] at c4
  have e0 := rounds_len h.tape; have hf := h.record.2.2.2; have := hL.rounds_le; have := Layout.served_each hr; have := hL.masks_le
  have X := Has.of hx; have := X.1; have := sums.property
  unfold Layout.openings at hn
  refine size_spec h fun size hs => ?_
  refine spec_bind (Pₘ := fun y => (y.1 = true ↔ s.round = s.L.rounds) ∧ y.2.val = s.L.each s.round) ?_ ?_
  · unfold Layout.each
    split
    · have : s.round = s.L.rounds := by scalar_tac
      simp [this]
    · have hr' : s.round < s.L.rounds := by scalar_tac
      obtain ⟨lt, hR⟩ := round_at h.tape hr'
      step as ⟨v, hv⟩
      refine ⟨by simp; omega, ?_⟩
      rw [if_pos hr', ← s.L.length_round s.far hr', ← hR.length_eq, hv]; simp [c3]
  rintro ⟨last, each⟩ ⟨hl, he⟩
  dsimp only at hl he
  simp only [Std.uncurry_apply_pair]
  step with take_loop_spec h hr hx (by omega) hs he hl as ⟨c, r, hc, h1, h2, ho⟩
  refine spec_bind (Pₘ := fun y => Holding y.1.val ([] : List F) ∧ y.2.squares = r.squares ∧ y.2.opened = r.opened ∧ Holding y.2.spare.val (s.take x).record.spare) ?_ ?_
  · simp only [Program.take]
    split
    · have z : s.round = 0 := by scalar_tac
      rw [if_pos z] at hn ⊢
      have := holding_length h.record.2.2.1; have := hf.2.2
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair, secret_new]
      step as ⟨i4, h4⟩; rw [c1, he] at h4
      have : i4.val ≤ sums.length := by simp only [Slice.length]; omega
      step as ⟨s3, h3, _⟩
      have : r.spare.slice.length = s3.length := by
        rw [h2]; show p.record.spare.val.length = _; simp only [Slice.length] at *; omega
      step as ⟨s4, h5⟩
      refine ⟨rfl, ?_⟩
      show Holding s4.val _
      rw [h5, h3, h4]
      unfold Holding nats at *
      rw [List.map_drop, List.map_drop, hx]
    · have z : ¬ s.round = 0 := by scalar_tac
      have := h.spare
      rw [if_neg z] at this ⊢
      exact (spec_ok _).2 ⟨this, rfl, rfl, h2 ▸ h.record.2.2.1⟩
  rintro ⟨sp, r'⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  simp only [Std.uncurry_apply_pair]
  step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  refine ⟨⟨hL, Nat.succ_le_succ hr⟩, h.tape, ⟨c1, c2, by rw [h4, c3]; rfl, ?_⟩, ?_, k1, ?_, ?_, k4, hf.1, by simp [Program.take, hf.2.1], ?_⟩
  · show i5.val = s.L.served (s.round + 1) + if s.L.rounds < s.round + 1 then 1 else 0
    rw [h5, c4, he, Layout.each]
    split
    · rename_i q; rw [if_neg (by omega), Layout.served_succ q]; rfl
    · rw [if_pos (by omega), Layout.served_of_le (by omega), Layout.served_of_le (by omega)]
  · simp only [join_rows]; exact hc.holding
  · show Holding r'.squares.val _
    rw [k2, h1]; exact h.record.1
  · show Holding r'.opened.val _
    rw [k3]; exact ho.holding (by simp [Program.take, hf.2.1]) fun i hi => take_opened x hf hi
  · simp only [Program.take]
    split
    · rename_i z; rw [if_pos z] at hn; rw [List.length_drop]; omega
    · exact hf.2.2

theorem record_last {l L r ρ} (k : Usize) (h : LayoutIs l L) (hr : RecordIs r L ρ) (hk : k.val < L.coins) : r.last l k ⦃ x => Word x (ρ.last L k.val) ⦄ := by
  unfold program.Record.last
  have O := Has.of hr.2.1
  rw [hr.2.2.2.2.1] at O
  have := O.1; have := cell_le (L.masks + 1) hk; have := r.opened.property; have := h.fits.masks_le
  step with masks_spec h as ⟨m, hm⟩; step as ⟨i1, h1⟩; rw [hm] at h1
  step as ⟨i2, h2⟩; rw [h1] at h2
  step with masks_spec h as ⟨m', hm'⟩; step as ⟨i4, h4⟩; step as ⟨y, hy⟩
  exact hy ▸ Word.congr (O.get _) (by rw [h4, h2, hm']; rfl)
end Coin

theorem Program.claim : Program.Claim := fun _ =>
  ⟨fun far _ _ _ _ least _ _ => Coin.program_start far least, Coin.program_next, Coin.program_take, fun h => (Aeneas.Std.WP.spec_ok _).2 h.record, Coin.record_last⟩

end Refine.GlazeLasting
