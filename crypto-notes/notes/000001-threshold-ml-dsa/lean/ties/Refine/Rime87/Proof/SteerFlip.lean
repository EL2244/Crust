import Refine.Rime87.Proof.SteerCells
/-! # steer.rs: the moves of a mask -/
namespace Rime.Mldsa87.MaskedForm.Tie.Steer
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime

theorem at2_set {T : Type} [Inhabited T] (x : List (Array T 256#usize)) (hx : x.length = 8) (l i : Usize) {n : ℕ} (hn : n < 2048)
    (hl : l.val = n / 256) (hi : i.val = n % 256) (v : T) (p : Fin (8 * 256)) :
    at2 (x.set l.val ((x[l.val]!).set i v)) p.divNat p.modNat = if n = p.val then v else at2 x p.divNat p.modNat := by
  have d : p.divNat.val = p.val / 256 := rfl
  have m : p.modNat.val = p.val % 256 := rfl
  rw [at2, get_set x _ _ _ (by omega)]
  by_cases e : p.divNat.val = l.val
  · rw [if_pos e, array_set _ i (by simp; omega), at2, e]
    exact if_congr (by omega) rfl rfl
  · rw [if_neg e, if_neg (by omega), at2]
theorem flipped_spec (w1 : Slice Poly) (off : Slice (Array I16 256#usize)) (near : Array Usize 4#usize) (mask : Usize)
    (lw : w1.val.length = 8) (lo : off.val.length = 8) (N : List (Fin (8 * 256))) (m : Fin 8)
    (hN : ∀ e < 3, ∃ p, N[e]? = some p ∧ (near.val[e]!).val = p.val) (hm : mask.val = m.val)
    (hw : ∀ p, 0 ≤ vz 8 w1.val p ∧ vz 8 w1.val p < 16) (ho : ∀ p, -16384 ≤ off6 off.val p ∧ off6 off.val p < 16384) :
    rime.steer.flipped w1 off near mask ⦃ u z => (u.val.length = 8 ∧ z.val.length = 8) ∧
      (∀ p, vz 8 u.val p = (vz 8 w1.val p + flip N (off6 off.val) m p + 16) % 16) ∧
      ∀ p, off6 z.val p = off6 off.val p - 32768 * flip N (off6 off.val) m p ⦄ := by
  let G (n : ℕ) (p : Fin (8 * 256)) : ℤ :=
    if ∃ e < n, m.val.testBit e ∧ N[e]? = some p then (if 0 ≤ off6 off.val p then 1 else -1) else 0
  have b3 : ¬ m.val.testBit 3 := by rw [Nat.testBit_lt_two_pow m.isLt]; exact Bool.false_ne_true
  have G4 (p) : G 4 p = flip N (off6 off.val) m p :=
    if_congr ⟨fun ⟨e, h, h'⟩ => ⟨⟨e, by by_contra c; exact b3 ((show e = 3 by omega) ▸ h'.1)⟩, h'⟩,
      fun ⟨e, h⟩ => ⟨e, e.isLt.trans (by decide), h⟩⟩ rfl rfl
  have Gs (n p) : G (n + 1) p = if m.val.testBit n ∧ N[n]? = some p then (if 0 ≤ off6 off.val p then 1 else -1) else G n p := by
    simp only [G, Nat.exists_lt_succ_right]
    by_cases h1 : ∃ e < n, m.val.testBit e ∧ N[e]? = some p <;> by_cases h2 : m.val.testBit n ∧ N[n]? = some p <;>
      simp only [h1, h2, or_true, or_false, if_true, if_false, and_self]
  have G0 (p) : G 0 p = 0 := if_neg fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  unfold rime.steer.flipped rime.steer.flipped_loop
  refine spec_bind (copy_spec _ (fun _ => rfl) w1) fun u0 hu0 => spec_bind (copy_spec _ (fun _ => rfl) off) fun z0 hz0 => ?_
  refine range_loop _ 4 (fun n (x : alloc.vec.Vec Poly × alloc.vec.Vec (Array I16 256#usize)) =>
    x.1.val.length = 8 ∧ x.2.val.length = 8 ∧ (∀ p, vz 8 x.1.val p = (vz 8 w1.val p + G n p + 16) % 16) ∧
      ∀ p, off6 x.2.val p = off6 off.val p - 32768 * G n p) _ _ _ rfl (Nat.zero_le _)
    ⟨hu0 ▸ lw, hz0 ▸ lo, fun p => ?w, fun p => ?o⟩ ?_ ?_
  case w =>
    have := hw p
    show vz 8 u0.val p = (_ + G 0 p + 16) % 16
    rw [hu0, G0]; omega
  case o =>
    show off6 z0.val p = _ - 32768 * G 0 p
    rw [hz0, G0]; omega
  · rintro i it it' ⟨w, o⟩ hi e ⟨l1, l2, h1, h2⟩
    unfold rime.steer.flipped_loop.body
    dsimp only at l1 l2 h1 h2 ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨sh, esh⟩
    · rcases System.Platform.numBits_eq with c | c <;> simp only [c] <;> omega
    step as ⟨bit, ebit⟩
    have hb : bit = 1#usize ↔ m.val.testBit i.val := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hm, ← esh, ← ebit]
      simp [UScalar.eq_equiv]
    split
    · rename_i g
      have hi3 : i.val < 3 := by by_contra c; exact b3 ((show i.val = 3 by omega) ▸ hb.1 g)
      obtain ⟨p, hp, ep⟩ := hN _ hi3
      have := p.isLt
      refine spec_bind (array_index near i hi) fun n en => ?_
      step as ⟨l, el⟩
      refine spec_bind (array_index near i hi) fun n' en' => ?_
      step as ⟨k, ek⟩
      rw [en, ep] at el; rw [en', ep] at ek
      have l6 : l.val < 8 := by omega
      have k6 : k.val < (256#usize).val := by simp; omega
      refine spec_bind (slice_index off l (by omega)) fun a ea => spec_bind (array_index a k k6) fun x ex => ?_
      have hx : x.val = off6 off.val p := by rw [ex, ea, el, ek]; rfl
      refine spec_bind (Pₘ := fun (s : I32) => s.val = if 0 ≤ off6 off.val p then 1 else -1) ?_ fun s es => ?_
      · split
        · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
        · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
      refine spec_bind (slice_index w1 l (by omega)) fun b eb => spec_bind (array_index b k k6) fun y ey => ?_
      have hy : y.val = vz 8 w1.val p := by rw [ey, eb, el, ek]; rfl
      have := hw p; have := ho p
      have s1 : s.val = 1 ∧ 0 ≤ off6 off.val p ∨ s.val = -1 ∧ off6 off.val p < 0 := by split_ifs at es <;> omega
      have : 0 ≤ y.val ∧ y.val < 16 ∧ -1 ≤ s.val ∧ s.val ≤ 1 := by omega
      step as ⟨u, eu⟩
      step as ⟨u', eu'⟩
      step as ⟨z, ez⟩
      refine spec_bind (slice_index off l (by omega)) fun a' ea' => spec_bind (array_index a' k k6) fun x' ex' => ?_
      have hx' : x'.val = off6 off.val p := by rw [ex', ea', el, ek]; rfl
      refine spec_bind (IScalar.cast_inBounds_spec .I32 x' (by scalar_tac)) fun c ec => ?_
      step as ⟨d, ed⟩
      have : -32768 ≤ c.val - d.val ∧ c.val - d.val < 32768 := by omega
      step as ⟨f, ef⟩
      refine spec_bind (IScalar.cast_inBounds_spec .I16 f (by scalar_tac)) fun f' ef' => ?_
      refine spec_bind (vec_put' w l (by omega)) ?_
      rintro ⟨r, back⟩ ⟨er, eback⟩
      refine spec_bind (Array.update_spec r k z (by simpa using k6)) fun r' er' => spec_bind (vec_put' o l (by omega)) ?_
      rintro ⟨t, back'⟩ ⟨et, eback'⟩
      refine spec_bind (Array.update_spec t k f' (by simpa using k6)) fun t' et' => ?_
      rw [← getElem!_pos w.val l.val (by omega)] at er
      rw [← getElem!_pos o.val l.val (by omega)] at et
      have hz : z.val = (vz 8 w1.val p + s.val + 16) % 16 := by rw [ez, Int.tmod_eq_emod_of_nonneg (by omega), eu', eu, hy]
      have same (p' : Fin (8 * 256)) : (m.val.testBit i.val ∧ N[i.val]? = some p') ↔ p.val = p'.val := by
        simp [hb.1 g, hp, Fin.ext_iff]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, fun p' => ?_, fun p' => ?_⟩
      · show (back r').val.length = 8
        rw [eback, List.length_set, l1]
      · show (back' t').val.length = 8
        rw [eback', List.length_set, l2]
      · show (at2 (back r').val p'.divNat p'.modNat).val = _
        rw [eback, er', er, at2_set w.val l1 l k p.isLt el ek, Gs, if_congr (same p') rfl rfl]
        split
        · rename_i h; obtain rfl := Fin.ext h; rw [hz, es]
        · exact h1 p'
      · show (at2 (back' t').val p'.divNat p'.modNat).val = _
        rw [eback', et', et, at2_set o.val l2 l k p.isLt el ek, Gs, if_congr (same p') rfl rfl]
        split
        · rename_i h; obtain rfl := Fin.ext h; rw [ef', ef, ec, ed, hx', es]
        · exact h2 p'
    · rename_i g
      have e' (p) : G (i.val + 1) p = G i.val p := by rw [Gs, if_neg fun h => g (hb.2 h.1)]
      exact (spec_ok _).2 ⟨_, rfl, l1, l2, fun p => e' p ▸ h1 p, fun p => e' p ▸ h2 p⟩
  · rintro it ⟨w, o⟩ e ⟨l1, l2, h⟩
    unfold rime.steer.flipped_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨l1, l2⟩, fun p => G4 p ▸ h.1 p, fun p => G4 p ▸ h.2 p⟩
end Rime.Mldsa87.MaskedForm.Tie.Steer
