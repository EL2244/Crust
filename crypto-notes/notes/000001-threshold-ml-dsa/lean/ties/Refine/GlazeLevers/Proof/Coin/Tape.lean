import Refine.GlazeLevers.Proof.Coin.Facts
import Refine.GlazeLevers.Proof.Layout.Fours
import Refine.GlazeLasting.Proof.Program
/-! # The tape of a coin -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms Alike need)
open GlazeLasting.Coin hiding Word.congr
open _root_.Glaze.Lasting (root)
open ControlFlow
@[step] theorem formed_spec : program.FORMED ⦃ r => r.val = 55 ⦄ := by unfold program.FORMED; step*
@[step] theorem seven_spec : claims.SEVEN ⦃ r => Word r (7 : F) ⦄ := by
  unfold claims.SEVEN; exact spec_mono (MoulinUnaided.fp_from_i64 _) fun r hr => Word.congr hr (by simp)
theorem weight_spec {l L} (h : LayoutIs l L) (i : Usize) : claims.weight l i ⦃ r => Word r (L.weight i.val) ⦄ := by
  unfold claims.weight Layout.weight Glaze.Lasting.spareWeight
  step with Lay.sevens_spec h
  split
  · rw [if_pos (by scalar_tac)]; exact seven_spec
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 word_one
theorem round_cells {L : Layout} (h : L.Good) (far : ℕ) {w} (hw : w ∈ rounds L.chain L.index L.tree far) :
    ∃ r < 13, w.map Times.cells = productCells L.chain L.index L.tree r := by
  have := joinRound_le L.tree h.1.2.2.2.2.1 h.1.2.2.2.2.2.1
  rw [rounds_eq] at hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact ⟨r, by have := List.mem_range'_1.1 hr; omega, products_cells ..⟩
/-- All cells that the products and E name lie below 55. -/
theorem cells_lt {L : Layout} (h : L.Good) (far : ℕ) :
    (∀ w ∈ rounds L.chain L.index L.tree far, ∀ x ∈ w, x.target < 55 ∧ x.sum.length ≤ 64 ∧ x.squares.length ≤ 64 ∧ ∀ y ∈ x.sum ++ x.squares, y.1 < 55) ∧
      ∀ y ∈ ending L.chain L.index, y.1 < 55 := by
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h.1
  refine ⟨fun w hw x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr, e⟩ := round_cells h far hw
    obtain ⟨a, b, c, f⟩ := (cells_all _ (by omega) c1 _ (by simpa using d) L.tree r hr).1 x.cells (e ▸ List.mem_map_of_mem hx)
    exact ⟨a, by simpa [Times.cells] using b, by simpa [Times.cells] using c, fun y hy => f y.1 (by
      rw [Times.cells, ← List.map_append]; exact List.mem_map_of_mem hy)⟩
  · have := form_length d 0 1
    simp only [ending, List.mem_append, List.mem_map, List.mem_range, List.mem_range'_1] at hy
    rcases hy with (hy | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · have := List.mem_map_of_mem (f := (·.1)) hy
      rw [along_cells, List.mem_cons, List.mem_range'_1] at this
      unfold term high at this; omega
    · unfold half at hi; omega
    · unfold term; omega

def Three (a : Std.Array Usize 3#usize) (y : ℕ × ℕ × ℕ) : Prop := (a.val[0]!.val, a.val[1]!.val, a.val[2]!.val) = y
theorem three_make (a b c : Usize) {y} (h : (a.val, b.val, c.val) = y) : Three (Array.make 3#usize [a, b, c]) y := by simp [Three, Array.make, ← h]
theorem threes_of {l u} (h : List.Forall₂ Three l u) : threes l = u := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [← ih, ← e]; rfl
theorem square_pairs {β : Type} (g : ℕ → ℕ → β) : ∀ n ≤ 4, ((List.range' 0 (n * n - 0)).flatMap fun x => if x / n < x % n then [g (x / n) (x % n)] else []) =
    (List.range n).flatMap fun a => (List.range' (a + 1) (n - (a + 1))).map (g a) := by
  intro n h; interval_cases n <;> rfl
theorem unit_spec (u first size n : Usize) (hf : first.val ≤ 64) (hs : size.val ≤ 4) (hn : n.val = size.val * size.val) (out : alloc.vec.Vec _) {z}
    (ho : List.Forall₂ Three out.val z) (hz : z.length ≤ 2 ^ 12) : program.crosses_loop0_loop0 ⟨0#usize, n⟩ out u first size ⦃ r => List.Forall₂ Three r.val (z ++
      (List.range size.val).flatMap fun a => (List.range' (a + 1) (size.val - (a + 1))).map fun b => (first.val + a, first.val + b,
        if u.val = 0 then high (2 ^ a + 2 ^ b) else if u.val = 1 then low (2 ^ a + 2 ^ b) else first.val + b)) ⦄ := by
  have := Nat.mul_le_mul hs hs; have := low_val
  rw [← square_pairs _ _ hs, ← hn]
  unfold program.crosses_loop0_loop0
  refine push_loop _ _ _ _ _ _ _ (by simp) ho (fun _ => by split <;> simp) (by omega) ?_ ?_
  · intro x it it' v y _ hx e hv hl
    have p : 0 < size.val := Nat.pos_of_ne_zero fun q => by simp [hn, q] at hx
    have := Nat.mod_lt x.val p
    simp only [program.crosses_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    rw [← ha, ← hb]
    split
    · rename_i c
      have c : a.val < b.val := c
      rw [if_pos c]
      step with shl_spec a (by omega) as ⟨i, hi, _⟩; step with shl_spec b (by omega) as ⟨i1, h1, _⟩
      step as ⟨s, hs'⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
      split
      · rename_i c'
        have c' : u.val < 2 := c'
        step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
        have e5 : i5.val = if u.val = 0 then 31 else 23 := by
          rw [h5]; split
          · simp [*]
          · simp [show u.val = 1 by omega]
        have : i5.val ≤ 31 := by rw [e5]; split <;> omega
        step as ⟨i6, h6⟩
        refine spec_bind (push_one hv hl (three_make _ _ _ ?_)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
        rw [h2, h3, h6, e5, hs', hi, h1]
        split_ifs <;> first | rfl | omega
      · rename_i c'
        have c' : ¬ u.val < 2 := c'
        step as ⟨i4, h4⟩
        refine spec_bind (push_one hv hl (three_make _ _ _ ?_)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
        rw [h2, h3, h4, if_neg (by omega), if_neg (by omega)]
    · rename_i c
      rw [if_neg (show ¬ a.val < b.val from c)]
      exact (spec_ok _).2 ⟨v, rfl, by simpa using hv⟩
  · intro it it' v e
    simp only [program.crosses_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem crosses_spec (w : Words64) {l L} (h : LayoutIs l L) : program.crosses l ⦃ r => threes r.val = L.crosses ⦄ := by
  have all := h.good.crosses.1; have := h.good.sources_le
  unfold program.crosses program.crosses_loop0
  step with Lay.units_spec w h as ⟨v, hv⟩
  have lv : v.val.length = L.units.length := by rw [← hv]; simp [twos]
  unfold Layout.crosses at all ⊢
  generalize hg : (fun x : (ℕ × ℕ) × ℕ => match x with
    | ((first, size), u) => (List.range size).flatMap fun a => (List.range' (a + 1) (size - (a + 1))).map fun b =>
      (first + a, first + b, if u = 0 then high (2 ^ a + 2 ^ b) else if u = 1 then low (2 ^ a + 2 ^ b) else first + b)) = g at all ⊢
  refine index_loop _ (fun k (y : alloc.vec.Vec _) => List.Forall₂ Three y.val ((L.units.zipIdx.take k).flatMap g)) _ _ _ _ (by simp) .nil ?_ ?_
  · intro u it it' y hu e hy
    have hu : u.val < L.units.length := by simpa [lv] using hu
    obtain ⟨b1, b2, -⟩ := Lay.unit_sized h.fits.1 hu
    have le : ((L.units.zipIdx.take u.val).flatMap g).length ≤ 31 := le_trans ((List.take_sublist ..).flatMap g).length_le all
    simp only [program.crosses_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨f, hf⟩; step as ⟨s, hs⟩
    have eu : L.units[u.val]'hu = (f.val, s.val) := by simp [← hv, twos, hf, hs, ha]
    rw [getElem!_pos L.units _ hu, eu] at b1 b2
    dsimp only at b1 b2
    have := Nat.mul_le_mul b2 b2
    step as ⟨n, hn⟩
    step with unit_spec u f s n (by omega) b2 hn y hy (by omega) as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hu), List.flatMap_append, List.getElem_zipIdx, eu]
    simpa [← hg] using hz
  · intro it it' y e hy
    simp only [program.crosses_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, threes_of (by rwa [List.take_of_length_le (by simp [lv])] at hy)⟩

theorem tape_new (w : Words64) {l L} (h : LayoutIs l L) (far : U64) (hf : far.val < 2 ^ 63) : program.Tape.new l far ⦃ t => TapeIs t L far.val ⦄ := by
  obtain ⟨-, -, -, -, c1, c2, d, -⟩ := id h.fits.1
  obtain ⟨-, -, -, ec, ei, et⟩ := h.fields
  have := form_length d 0 1
  unfold program.Tape.new
  step with forms_of_spec l.index (ei ▸ d) as ⟨v, hv⟩
  have := hv.1
  step as ⟨a, ha⟩; step as ⟨v1, h1⟩; step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
  step with with_spec i i1 v1.deref (y := form L.index 0 1) (by simpa [h1, ha, ei, alloc.vec.Vec.deref] using (hv.2 0 (by omega)).1) (by omega) as ⟨e0, q0⟩
  step with half_val as ⟨i2, h2⟩
  have : i2.val ≤ 12 := by unfold half at h2; omega
  have l0 : (along i.val i1.val (form L.index 0 1)).length ≤ 17 := by simp [along]; omega
  refine spec_bind (Pₘ := fun r => TermsAre r.val (along i.val i1.val (form L.index 0 1) ++ (List.range' 0 (i2.val - 0)).flatMap fun j => [(j, ln2)])) ?_ fun e1 q1 => ?_
  · unfold program.Tape.new_loop0
    refine push_loop _ _ _ _ _ _ _ (by simp) q0 (by simp) (by omega) ?_ ?_
    · intro j it it' v u _ hj n hv hl
      simp only [program.Tape.new_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step with units_spec as ⟨x, hx⟩
      step with unit_word hx as ⟨f, wf⟩
      exact spec_bind (push_one hv hl (y := (j.val, ln2)) ⟨rfl, wf⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v n
      simp only [program.Tape.new_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  rw [flatMap_one, Nat.sub_zero, ← List.range_eq_range', hi, hi1, h2, ec] at q1
  refine spec_bind (Pₘ := fun r => TermsAre r.val (ending L.chain L.index)) ?_ fun e2 q2 => ?_
  · unfold program.Tape.new_loop1
    refine spec_mono (push_loop _ (fun I => [(term I, (1 : F))]) _ _ _ _ _ (by simp) q1 (by simp) (by simp [along]; unfold half; omega) ?_ ?_)
      fun r hr => by rw [flatMap_one] at hr; exact hr
    · intro j it it' v u _ hj n hv hl
      have hj : j.val < 8 := hj
      simp only [program.Tape.new_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩; step as ⟨y, hy⟩
      exact spec_bind (push_one hv hl (y := (term j.val, 1)) ⟨by rw [hy, hx]; rfl, word_one⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    · intro it it' v n
      simp only [program.Tape.new_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  step with rounds_spec l.chain l.index l.tree far (by omega) (ei ▸ d) hf as ⟨rs, hr⟩
  step with crosses_spec w h as ⟨cs, hcs⟩
  step with Lay.sources_spec w h as ⟨i3, h3⟩
  step with Lay.masks_spec h as ⟨i4, h4⟩
  exact ⟨ec, h3, h4, by rw [← ec, ← ei, ← et]; exact hr, q2, hcs⟩

end Refine.GlazeLevers.Coin
