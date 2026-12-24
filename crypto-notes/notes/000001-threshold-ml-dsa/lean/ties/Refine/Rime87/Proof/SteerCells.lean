import Refine.Rime87.Proof.SteerTable
/-! # steer.rs: the cells under an offset, the places nearest an edge, and the moves of a mask -/
namespace Rime.Mldsa87.MaskedForm.Tie.Steer
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime

/-- A fact on the first i places holds on one more once place i is written. -/
theorem wrote {T : Type} [Inhabited T] {a : List T} {i : ℕ} (h : i < a.length) {x : T} {P : ℕ → T → Prop}
    (h0 : ∀ j < i, P j a[j]!) (hx : P i x) : ∀ j < i + 1, P j (a.set i x)[j]! := fun j hj => by
  rw [get_set _ _ _ _ h]
  split_ifs with e
  · exact e ▸ hx
  · exact h0 j (by omega)
theorem cell_row_spec (w : Array U16 256#usize) (f : Array U16 768#usize) (a0 : Usize) (s : Array U16 768#usize) (a1 : Usize)
    (h0 : a0.val ≤ 512) (h1 : a1.val ≤ 512) (V : ℕ → ℕ)
    (hV : ∀ i < 256, V i = ((w.val[i]!).val + (s.val[a1.val + i]!).val + (f.val[a0.val + i]!).val + 2048) % 65536) :
    rime.steer.cell_row w f a0 s a1 ⦃ u z => (∀ i < 256, (u.val[i]!).val = (V i / 4096 : ℕ)) ∧
      ∀ i < 256, (z.val[i]!).val = 8 * ((V i % 4096 : ℕ) - 2048) ⦄ := by
  unfold rime.steer.cell_row rime.steer.cell_row_loop
  refine range_loop _ 256 (fun n (x : Poly × Array I16 256#usize) => (∀ i < n, (x.1.val[i]!).val = (V i / 4096 : ℕ)) ∧
      ∀ i < n, (x.2.val[i]!).val = 8 * ((V i % 4096 : ℕ) - 2048)) _ _ _ rfl (by simp) ⟨none_yet, none_yet⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨hx, ho⟩
    unfold rime.steer.cell_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_index w i hi) fun y1 e1 => ?_
    step as ⟨j1, ej1⟩
    refine spec_bind (array_index s j1 (by simp; omega)) fun y2 e2 => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨j0, ej0⟩
    refine spec_bind (array_index f j0 (by simp; omega)) fun y3 e3 => ?_
    have hv : (core.num.U16.wrapping_add (core.num.U16.wrapping_add (core.num.U16.wrapping_add y1 y2) y3) 2048#u16).val = V i.val := by
      rw [hV _ hi, ← ej1, ← ej0, ← e1, ← e2, ← e3, add16, add16, add16]
      simp only [UScalar.ofNatCore_val_eq]
      omega
    generalize core.num.U16.wrapping_add (core.num.U16.wrapping_add (core.num.U16.wrapping_add y1 y2) y3) 2048#u16 = v at hv
    step as ⟨d, ed⟩
    step as ⟨x', ex⟩
    step as ⟨m, em⟩
    have hd : (UScalar.hcast .I32 d).val = (V i.val / 4096 : ℕ) := by
      rw [(spec_ok _).1 (UScalar.hcast_inBounds_spec .I32 d (by scalar_tac)), ed, hv]
    have hm : (UScalar.hcast .I16 m).val = (V i.val % 4096 : ℕ) := by
      rw [(spec_ok _).1 (UScalar.hcast_inBounds_spec .I16 m (by scalar_tac)), em, hv]
    have : V i.val % 4096 < 4096 := Nat.mod_lt _ (by decide)
    step as ⟨k, ek⟩
    step as ⟨k', ek'⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ex, Array.set_val_eq]; exact wrote (P := fun i (y : I32) => y.val = (V i / 4096 : ℕ)) (by simpa using hi) hx hd
    · rw [eo, Array.set_val_eq]
      exact wrote (P := fun i (y : I16) => y.val = 8 * ((V i % 4096 : ℕ) - 2048)) (by simpa using hi) ho (by rw [ek', ek, hm])
  · rintro it ⟨x, o⟩ e h
    unfold rime.steer.cell_row_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem zero_rows (n : Usize) : arith.zeros n ⦃ r => r.val.length = n.val ⦄ := rows_spec _ (fun _ => rfl) _ _
theorem cells_spec (t : rime.steer.Table) {A : Mat} {key W : Vec 8 Fq} (ht : IsTable t A key)
    (w : Slice (Array U16 256#usize)) (hw : Phased w.val (phase W)) (kappa : Usize) (κ : Fin 4096) (hk : kappa.val = κ.val) :
    rime.steer.cells t w kappa ⦃ u z => (u.val.length = 8 ∧ z.val.length = 8) ∧
      (∀ p, vz 8 u.val p = (cellV (phases A W) κ p / 4096 : ℕ)) ∧
      ∀ p, off6 z.val p = 8 * ((cellV (phases A W) κ p % 4096 : ℕ) - 2048) ⦄ := by
  have hκ := κ.isLt
  have hn : (Slice.len w).val = 8 := by simpa using hw.1
  have l0 := hw.1
  have l1 := ht.first.1
  have l2 := ht.second.1
  let V (l i : ℕ) : ℕ := if h : l * 256 + i < 8 * 256 then cellV (phases A W) κ ⟨_, h⟩ else 0
  have hV (p : Fin (8 * 256)) : V p.divNat p.modNat = cellV (phases A W) κ p := by
    have e : p.divNat.val * 256 + p.modNat.val = p.val := by simp [Fin.divNat, Fin.modNat, Nat.div_add_mod']
    simp only [V]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext e
  unfold rime.steer.cells rime.steer.cells_loop
  refine spec_bind (zero_rows _) fun u0 hu0 => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun z0 hz0 => ?_
  refine range_loop _ 8 (fun n (x : alloc.vec.Vec Poly × alloc.vec.Vec (Array I16 256#usize)) =>
    (x.1.val.length = 8 ∧ x.2.val.length = 8) ∧ (∀ l < n, ∀ i < 256, ((x.1.val[l]!).val[i]!).val = (V l i / 4096 : ℕ)) ∧
      ∀ l < n, ∀ i < 256, ((x.2.val[l]!).val[i]!).val = 8 * ((V l i % 4096 : ℕ) - 2048)) _ _ _ hn (Nat.zero_le _)
    ⟨⟨hu0.trans hn, hz0.trans hn⟩, none_yet, none_yet⟩ ?_ ?_
  · rintro l it it' ⟨x, o⟩ hl e ⟨⟨lx, lo⟩, hx, ho⟩
    unfold rime.steer.cells_loop.body
    dsimp only at lx lo hx ho ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index w l (by omega)) fun y1 e1 => ?_
    refine spec_bind (vec_index t.first l (by omega)) fun y2 e2 => ?_
    step as ⟨k0, ek0⟩
    refine spec_bind (start_spec k0 (by omega)) fun a0 ea0 => ?_
    refine spec_bind (vec_index t.second l (by omega)) fun y3 e3 => ?_
    step as ⟨k1, ek1⟩
    refine spec_bind (start_spec k1 (by omega)) fun a1 ea1 => ?_
    refine spec_bind (cell_row_spec y1 y2 a0 y3 a1 (ea0 ▸ startAt_le (by omega)) (ea1 ▸ startAt_le (by omega)) (V l.val)
      fun i hi => ?_) ?_
    · let p : Fin (8 * 256) := ⟨l.val * 256 + i, by omega⟩
      have d : p.divNat.val = l.val := by simp only [p, Fin.divNat]; omega
      have m : p.modNat.val = i := by simp only [p, Fin.modNat]; omega
      have t0 := ht.first.turn (e := κ.val % 512) (by omega) p
      have t1 := ht.second.turn (e := κ.val / 512) (by omega) p
      have t2 := hw.2 p
      rw [d, m] at t0 t1 t2
      rw [hk] at ek0 ek1
      rw [← ek0, ← ea0] at t0
      rw [← ek1, ← ea1] at t1
      have : V l.val i = cellV (phases A W) κ p := by rw [← hV p, d, m]
      rw [this, e1, e2, e3]
      simp only [cellV, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
      rw [← ek0, ← ek1, ← t0, ← t1, ← t2]
      refine Eq.trans (congrArg ZMod.val ?_) (ZMod.val_natCast (2 ^ 16) _)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]; rfl
    · rintro ⟨u, z⟩ ⟨hu, hz⟩
      refine spec_bind (vec_put' x l (by omega)) ?_
      rintro ⟨_, b1⟩ ⟨-, h1⟩
      refine spec_bind (vec_put' o l (by omega)) ?_
      rintro ⟨_, b2⟩ ⟨-, h2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · rw [h1, List.length_set, lx]
      · rw [h2, List.length_set, lo]
      · rw [h1]; exact wrote (P := fun l (y : Poly) => ∀ i < 256, (y.val[i]!).val = (V l i / 4096 : ℕ)) (by omega) hx hu
      · rw [h2]; exact wrote (P := fun l (y : Array I16 256#usize) => ∀ i < 256, (y.val[i]!).val = 8 * ((V l i % 4096 : ℕ) - 2048))
          (a := o.val) (i := l.val) (by omega) ho hz
  · rintro it ⟨x, o⟩ e ⟨hl, hx, ho⟩
    unfold rime.steer.cells_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, fun p => hV p ▸ hx _ p.divNat.isLt _ p.modNat.isLt, fun p => hV p ▸ ho _ p.divNat.isLt _ p.modNat.isLt⟩

theorem size_abs (x : I32) (h : -2 ^ 31 < x.val) : rime.steer.size x ⦃ r => r.val = |x.val| ⦄ := by
  unfold rime.steer.size
  split
  · step as ⟨r, hr⟩
    rw [hr, abs_of_neg (by scalar_tac)]
  · exact (spec_ok _).2 (abs_of_nonneg (by scalar_tac)).symm
theorem least_but_spec (off : Slice (Array I16 256#usize)) (hl : off.val.length = 8) (a b c : Usize) :
    rime.steer.least_but off a b c ⦃ r => ∃ p : Fin (8 * 256), r.val = p.val ∧ Nearest (off6 off.val) a.val b.val c.val p ⦄ := by
  let S (p : ℕ) : ℤ := |(at2 off.val (p / 256) (p % 256)).val|
  have hn : (Slice.len off).val = 8 := by simpa using hl
  unfold rime.steer.least_but rime.steer.least_but_loop
  dsimp only
  step as ⟨n, en⟩
  refine range_loop _ 2048 (fun n (x : I32 × Usize) => (x.1.val = -1 ∧ ∀ p < n, p = a.val ∨ p = b.val ∨ p = c.val) ∨
    (x.2.val < n ∧ x.2.val ≠ a.val ∧ x.2.val ≠ b.val ∧ x.2.val ≠ c.val ∧ x.1.val = S x.2.val ∧
      ∀ p < n, p ≠ a.val → p ≠ b.val → p ≠ c.val → S p < x.1.val ∨ S p = x.1.val ∧ x.2.val ≤ p)) _ _ _ (by dsimp only; omega)
    (Nat.zero_le _) (.inl ⟨rfl, none_yet⟩) ?_ ?_
  · rintro i it it' ⟨most, at'⟩ hi e h
    unfold rime.steer.least_but_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    step as ⟨l, el⟩
    step as ⟨k, ek⟩
    refine spec_bind (slice_index off l (by omega)) fun y ey => ?_
    refine spec_bind (array_index y k (by simp; omega)) fun z ez => ?_
    refine spec_bind (IScalar.cast_inBounds_spec .I32 z (by scalar_tac)) fun u eu => ?_
    refine spec_bind (size_abs u (by scalar_tac)) fun s es => ?_
    have hs : s.val = S i.val := by rw [es, eu, ez, ey, el, ek]; rfl
    have h0 : 0 ≤ S i.val := abs_nonneg _
    have keep (hk : ¬ most.val < s.val ∨ i.val = a.val ∨ i.val = b.val ∨ i.val = c.val) :
        (most.val = -1 ∧ ∀ p < i.val + 1, p = a.val ∨ p = b.val ∨ p = c.val) ∨
        (at'.val < i.val + 1 ∧ at'.val ≠ a.val ∧ at'.val ≠ b.val ∧ at'.val ≠ c.val ∧ most.val = S at'.val ∧
          ∀ p < i.val + 1, p ≠ a.val → p ≠ b.val → p ≠ c.val → S p < most.val ∨ S p = most.val ∧ at'.val ≤ p) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h3', h4, h5⟩
      · refine .inl ⟨h1, fun p hp => ?_⟩
        by_cases e : p = i.val
        · omega
        · exact h2 p (by omega)
      · refine .inr ⟨by omega, h2, h3, h3', h4, fun p hp ha hb hc => ?_⟩
        by_cases e : p = i.val
        · subst e; omega
        · exact h5 p (by omega) ha hb hc
    split
    · split
      · split
        · split
          · rename_i g1 g2 g3 g4
            have g1 : most.val < s.val := by scalar_tac
            refine (spec_ok _).2 ⟨_, rfl, .inr ⟨Nat.lt_succ_self _, by scalar_tac, by scalar_tac, by scalar_tac, hs,
              fun p hp ha hb hc => ?_⟩⟩
            dsimp only
            by_cases e : p = i.val
            · subst e; omega
            · rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h3', h4, h5⟩
              · have := h2 p (by omega); omega
              · have := h5 p (by omega) ha hb hc; omega
          · exact (spec_ok _).2 ⟨_, rfl, keep (by scalar_tac)⟩
        · exact (spec_ok _).2 ⟨_, rfl, keep (by scalar_tac)⟩
      · exact (spec_ok _).2 ⟨_, rfl, keep (by scalar_tac)⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep (by scalar_tac)⟩
  · rintro it ⟨most, at'⟩ e h
    unfold rime.steer.least_but_loop.body
    dsimp only at h ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h3', h4, h5⟩
    · have := h2 0 (by omega); have := h2 1 (by omega); have := h2 2 (by omega); have := h2 3 (by omega); omega
    · exact ⟨⟨_, h1⟩, rfl, h2, h3, h3', fun p ha hb hc => by have := h5 p p.isLt ha hb hc; rw [h4] at this; exact this⟩
theorem nearest_spec (off : Slice (Array I16 256#usize)) (hl : off.val.length = 8) :
    rime.steer.nearest off ⦃ r => ∀ e < 3, ∃ p, (nearest (off6 off.val))[e]? = some p ∧ (r.val[e]!).val = p.val ⦄ := by
  have hn : (Slice.len off).val = 8 := by simpa using hl
  unfold rime.steer.nearest
  dsimp only
  step as ⟨n, en⟩
  refine spec_bind (least_but_spec off hl _ _ _) ?_
  rintro a ⟨p0, e0, h0⟩
  refine spec_bind (least_but_spec off hl _ _ _) ?_
  rintro b ⟨p1, e1, h1⟩
  refine spec_bind (least_but_spec off hl _ _ _) ?_
  rintro c ⟨p2, e2, h2⟩
  refine spec_bind (least_but_spec off hl _ _ _) fun d _ => (spec_ok _).2 fun e he => ?_
  rw [e0] at h1 h2; rw [e1] at h2
  rw [show n.val = 2048 by omega] at h0
  rw [nearest_eq h0 h1 h2]
  interval_cases e
  exacts [⟨_, rfl, e0⟩, ⟨_, rfl, e1⟩, ⟨_, rfl, e2⟩]
end Rime.Mldsa87.MaskedForm.Tie.Steer
