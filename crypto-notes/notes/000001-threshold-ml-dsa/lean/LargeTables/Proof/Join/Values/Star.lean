import LargeTables.Proof.Join.Values.Sketch

/-! # The products of a star, and sums of lifted bits -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.Negacyclic Finset Function Classical SeedEngine LargeTables.Setting Frame LargeTables.Setting.Program
open MoulinTables (cross)
open MoulinCores.Circuits (Bit)
variable {p : Profile} {F : Frame p} {ρ : Rg}

theorem twisted {k : ℕ} (x s : Vec k ℤ) (c : Fin 256) :
    ∑ i : Fin (k * 256), (if c ≤ i.modNat then 1 else -1) * (x i * s (finProdFinEquiv (i.divNat, i.modNat - c))) = cross x s c := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, cross, Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [mul, ← (Equiv.subLeft c).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  have d (a : Fin k) (b : Fin 256) : (finProdFinEquiv (a, b)).divNat = a := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  have m (a : Fin k) (b : Fin 256) : (finProdFinEquiv (a, b)).modNat = b := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [d, m, Equiv.subLeft_apply, conj, elt, sub_sub_cancel_left]
  by_cases h0 : e = 0
  · subst h0; simp
  · have : e ≤ c ↔ ¬ c ≤ c - e := by
      have : e.val ≠ 0 := fun z => h0 (Fin.ext z)
      have := c.2; have := e.2
      simp only [Fin.le_def, Fin.sub_def]; omega
    by_cases h1 : e ≤ c
    · simp [h0, h1, this.1 h1]
    · simp [h0, h1, not_not.1 (mt this.2 h1)]
theorem out_mul_int {H σ : Type} (k : Ring H σ) (y : k.P) (c : ℤ) (b) : k.out (y * c) b = k.out y b * c := by
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul]; simp [mul_comm]
theorem star_value {v : F.setting.Vals} {x s : Entry → F.setting.Line ρ} (k : ℤ) {a : F.setting.Pos ρ} (c : Fin 256) {X S : Pair}
    (hx : ∀ e, (F.kind ρ).out ((x e).at (v.1 ρ · a.1)) a.2 = (coefficient X e : ℤ)) (hs : ∀ e, (s e).at (v.1 ρ · a.1) = (coefficient S e : ℤ)) :
    ((star x s k a c).map fun t => t.1 * t.2.2.value v t.2.1).sum = ((cross X.1 S.1 c + k * cross X.2 S.2 c : ℤ) : F.setting.V ρ) := by
  have pr (e e') : (Term.prod (x e) (s e')).value v a = ((coefficient X e * coefficient S e' : ℤ) : F.setting.V ρ) := by
    show (F.kind ρ).out (_ * _) a.2 = _
    rw [hs, out_mul_int, hx, Int.cast_mul]
  simp only [Frame.star, List.map_append, List.sum_append, List.map_map, Function.comp_def, pr, ← Fin.sum_univ_def, ← twisted, coefficient, Sum.elim_inl,
    Sum.elim_inr, mul_sum]
  push_cast; simp only [mul_assoc]
/-- A lifted value, for a lift whose bits are β. -/
theorem lifted_value {v : F.setting.Vals} {l : F.Lifts ρ} {a : F.setting.Pos ρ} {β : Bit} (h : v.2 ρ l a.1 ((F.setting.down ρ l).lane a.2) = up F β) (c) :
    (Term.lifted l c).value v a = c * (β.val : ℕ) := by
  show c * _ = _; rw [h, val_up]
theorem last_lift_form {s : F.Sketch} {L : F.Layout} (hP : (s.program L).Sane) {w} {l : F.Lifts ρ} {m r φ} (h : s.lift ρ l = some ⟨m, r, some φ⟩) (z b) :
    ((s.program L).last w).2 ρ l z b = (φ.map fun t => Term.value (G := F.setting) (ρ := .bit) ((s.program L).last w) (z, b) t).sum := by
  rw [last_lift hP h]; rfl
theorem last_lift_source {s : F.Sketch} {L : F.Layout} (hP : (s.program L).Sane) {w} {l : F.Lifts ρ} {m r} (h : s.lift ρ l = some ⟨m, r, none⟩) (z b) :
    ((s.program L).last w).2 ρ l z b = up F (liftAt w ρ l (z, b)) := by
  rw [last_lift hP h, liftAt, up_down]; rfl
/-- A drawn wire of bits, and the parity of a lifted source, as sums in lanes. -/
theorem laned_drawn (ok : F.Ok) {s : F.Sketch} {L : F.Layout} {w} (hw : (s.program L).Begins w) {x : F.BitWire} {o}
    (e : s.made .bit x = some (.laned, .source .drawn, o)) (z) : Laned (wire x) (((s.program L).last w).1 .bit · z) fun b => bitAt w x (z, b) := by
  have k : ((s.program L).last w).1 .bit x = w.1 .bit x := run_source (by simp [role_source e]) (by simp [role_source e]) _
  have := laned_of_inn (x := x) (y := (((s.program L).last w).1 .bit · z)) (by simpa only [k] using start_within ok hw e z)
  simpa only [k, bitAt] using this
theorem laned_parity {s : F.Sketch} {L : F.Layout} (hP : (s.program L).Sane) {w} {x : F.BitWire} {l : F.Lifts ρ} {o m r}
    (e : s.made .bit x = some (.laned, .source (.parity ρ l rfl), o)) (h : s.lift ρ l = some ⟨m, r, none⟩) (z) :
    Laned (wire x) (((s.program L).last w).1 .bit · z) fun b => liftAt w ρ l (z, b) := by
  simp only [Laned, at_wire, Int.cast_zero, add_zero]
  rw [last_parity hP (role_source e)]
  exact congrArg _ (funext fun b => last_lift_source hP h z b)

end LargeTables.Run.Over
