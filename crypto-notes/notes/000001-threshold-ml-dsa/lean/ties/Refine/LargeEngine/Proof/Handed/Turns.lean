import Refine.LargeEngine.Proof.Handed.Take
/-! The frames that a holder keeps, and its slices piece by piece. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {t : Terms} {κ : Kind}

/-- A search for the first place with P, or the end. -/
theorem search {T : Type} (v : alloc.vec.Vec T) (P : T → Prop) (body : alloc.vec.Vec T × Usize → Result (ControlFlow (alloc.vec.Vec T × Usize) (alloc.vec.Vec T × Usize)))
    (test : Usize → Result Bool) (ht : ∀ (i : Usize) (h : i.val < v.val.length), test i ⦃ b => b = true → P v.val[i.val] ⦄)
    (hb : ∀ i, body (v, i) = if i < v.len then (do let b ← test i; if b then ok (done (v, i)) else (do let j ← i + 1#usize; ok (cont (v, j))))
      else ok (done (v, i))) :
    loop body (v, 0#usize) ⦃ r i => r = v ∧ (i = v.len ∨ ∃ h : i.val < v.val.length, P v.val[i.val]) ⦄ := by
  refine loop.spec_decr_nat (fun x => v.val.length - x.2.val) (fun x => x.1 = v ∧ x.2.val ≤ v.val.length) _ _ _ ?_ ⟨rfl, by simp⟩
  rintro ⟨w, i⟩ ⟨e, hi⟩
  obtain rfl : v = w := e.symm
  rw [hb]
  split
  · rename_i c
    have c : i.val < v.val.length := by simpa using c
    refine spec_bind (ht i c) fun b hb => ?_
    split
    · exact (spec_ok _).2 ⟨rfl, .inr ⟨c, hb ‹_›⟩⟩
    · have := v.property
      step as ⟨j, hj⟩
      omega
  · rename_i c
    have c : ¬ i.val < v.val.length := by simpa using c
    exact (spec_ok _).2 ⟨rfl, .inl (by rw [Roots.eq_val]; simp at hi ⊢; omega)⟩
theorem frame_prime {x : supply.Frame} {F : Frame} : IsFrame (if decide (ρ = .Q) then .Q else .Bit) x F ↔ IsFrame ρ x F := by
  cases ρ <;> simp only [reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
theorem turns_of [W : Fact Words64] (v : Valid t) (fr : Framing t) (use : InUse t ρ κ) (start : Usize) (hs : start.val < t.n.val) {x : supply.Turns}
    (hx : TurnsOk t x) (hl : x.val.length < 2 ^ 63) : supply.Turns.of x t ρ κ start ⦃ i x' => TurnsOk t x' ∧ x'.val.length ≤ x.val.length + 1 ∧
      ∃ h : i.val < x'.val.length, IsFrame ρ x'.val[i.val].2 ⟨t, κ, start.val⟩ ⦄ := by
  have := Calls.wide
  unfold supply.Turns.of supply.Turns.of_loop
  simp only [Ring.eq_eq, bind_tc_ok]
  refine spec_bind (search x (fun y => y.1 = decide (ρ = .Q) ∧ y.2.kind = κ ∧ y.2.start = start) _
    (fun i => supply.Turns.holds x i (decide (ρ = .Q)) κ start) (fun i h => ?_) fun _ => rfl) ?_
  · simp only [supply.Turns.holds, vat x i h, bind_tc_ok, Frames.unc, Frames.kind_eq]
    split
    · split <;> simp_all
    · simp
  rintro ⟨w, i⟩ ⟨e, h⟩
  cases (e : w = x)
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i c
    have ok : Frame.Ok ⟨t, κ, start.val⟩ ρ := ⟨v, use, hs⟩
    refine spec_bind (framed_holds W.out t ρ κ start ok (fr _ _ _ ok)) fun f hf => ?_
    step as ⟨u, hu⟩
    have e : i.val = x.val.length := by simpa [Roots.eq_val] using c
    refine ⟨fun y hy => ?_, by simp [hu], by simp [hu, e], by simpa [hu, e] using hf⟩
    rcases List.mem_append.1 (hu ▸ hy) with c | c
    · exact hx y c
    · rw [List.mem_singleton.1 c, hf.head.1, hf.head.2.1]; exact frame_prime.2 hf
  · rename_i c
    obtain ⟨h, a, b, c⟩ := h.resolve_left c
    have := hx _ (List.getElem_mem h)
    rw [a, b, c] at this
    exact (spec_ok _).2 ⟨hx, by omega, h, frame_prime.1 this⟩

/-- One piece at a holder. -/
def turn (t : Terms) (ρ : Ring) (me : ℕ) (κ : Kind) (z : Grid × Bits) (y : ℕ × ℕ × ℕ) : Except Abort (Grid × Bits) :=
  let cols := ownCols ⟨t, κ, y.2.2⟩ ρ me (coords ρ)
  (fun v => (z.1.addAt y.1 (scatter (coords ρ) cols v.1), v.2)) <$> takeGrid ρ (bitsOf ρ) cols.length y.2.1 z.2
theorem takeSlices_eq (me shift : ℕ) (x : Grid) (l : Bits) :
    takeSlices t ρ me κ shift x l = (pieces t ρ κ x.count shift).foldlM (turn t ρ me κ) (x, l) := rfl
theorem turns_shape {me : ℕ} : ∀ {all : List (ℕ × ℕ × ℕ)} {z y : Grid × Bits}, all.foldlM (turn t ρ me κ) z = .ok y →
    y.1.planes = z.1.planes ∧ y.1.count = z.1.count
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | a :: all, z, y, h => by
    rw [List.foldlM_cons, turn] at h
    cases k : takeGrid ρ (bitsOf ρ) (ownCols ⟨t, κ, a.2.2⟩ ρ me (coords ρ)).length a.2.1 z.2 <;> rw [k] at h
    · cases h
    · rename_i v
      exact turns_shape (all := all) (z := (z.1.addAt a.1 (scatter (coords ρ) _ v.1), v.2)) h
theorem turns_take (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (v : Valid t) (fr : Framing t) (use : InUse t ρ κ) (gate : κ ≠ .Gate)
    (shift me : Usize) (hs : shift.val < 2 ^ 62) {turns : supply.Turns} (ht : TurnsOk t turns) (hl : turns.val.length < 2 ^ 62)
    (hme : me.val < t.n.val) {src : text.Text} {l : Bits} (hr : Reads src l) {x : Planes Self (UScalar ty)} {g : Grid} (hx : Holds ρ x g)
    (hg : g.planes = coords ρ) : supply.Turns.take B turns (t, me) (κ, shift) src x ⦃ r turns' src' x' =>
      Took r src' (takeSlices t ρ me.val κ shift.val g l) (Holds ρ x') ∧ TurnsOk t turns' ∧ turns'.val.length ≤ turns.val.length + 16 ⦄ := by
  unfold supply.Turns.take supply.Turns.take_loop
  refine spec_bind (pieces_spec B v use gate x.count shift (hx.count ▸ hx.caps.2) hs) fun all e => ?_
  rw [takeSlices_eq, ← hx.count, ← e]
  have len := (pieces_length t ρ κ x.count.val shift.val).2
  rw [← e, List.length_map] at len
  refine index_loop _ (fun k (s : supply.Turns × text.Text × Planes _ _ × core.result.Result Unit Abort) =>
    Took s.2.2.2 s.2.1 (((all.val.map triple).take k).foldlM (turn t ρ me.val κ) (g, l)) (Holds ρ s.2.2.1) ∧ TurnsOk t s.1 ∧
      s.1.val.length ≤ turns.val.length + k) _ _ _ _ (by simp) ⟨⟨rfl, hr, hx⟩, ht, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨u, s, y, good⟩ hk nx ⟨h, a, b⟩
    have hk : k.val < all.val.length := by simpa using hk
    have mem := pieces_mem (by omega) (e ▸ List.mem_map_of_mem (f := triple) (List.getElem_mem hk))
    simp only [supply.Turns.take_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, vat all k hk]
    simp only [List.take_succ_eq_append_getElem (show k.val < (all.val.map triple).length by simpa using hk), List.foldlM_append, List.getElem_map,
      List.foldlM_cons, List.foldlM_nil, bind_pure]
    generalize all.val[k.val] = p at mem
    obtain ⟨p1, p2, p3⟩ := p
    dsimp only at h a b
    cases z : ((all.val.map triple).take k.val).foldlM (turn t ρ me.val κ) (g, l) <;> rw [z] at h
    · cases h
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨(_, _, _, _), rfl, rfl, a, by dsimp only; omega⟩
    obtain ⟨rfl, h1, h2⟩ := h
    obtain ⟨s1, s2⟩ := turns_shape z
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true, Std.uncurry_apply_pair]
    refine spec_bind (turns_of v fr use p3 mem.2 a (by omega)) fun ⟨i, u'⟩ ⟨a', b', c, hf⟩ => ?_
    simp only [vat u' i c, bind_tc_ok, Frames.unc]
    refine spec_bind (frame_take B hf ⟨v, use, mem.2⟩ me p1 p2 hme h1 h2 (s1.trans hg) (by rw [s2, ← hx.count]; exact mem.1))
      fun ⟨r, s', y'⟩ h => (spec_ok _).2 ⟨(_, _, _, _), rfl, ?_, a', by dsimp only at b' ⊢; omega⟩
    simp only [Taken, s1, hg] at h
    simp only [Bind.bind, Except.bind, turn, triple]
    revert h
    cases takeGrid ρ (bitsOf ρ) _ p2.val _ <;> exact id
  · rintro it it' ⟨u, s, y, good⟩ nx ⟨h, a, b⟩
    simp only [supply.Turns.take_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h, a, by simp at b ⊢; omega⟩

end Refine.LargeEngine.Proof.Slices
