import NunatakCores.Proof.Local.Basic
/-! # The same draws in another order -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly Local
open scoped ENNReal
variable {p : Profile}

theorem rounding : Rounding := fun p v rest => ext_mean fun φ => by
  simp only [newNonce, Birth.again, mean_map, mean_bind, mean_bind', mean_pure']
  rw [mean_comm (unif (Vec 5 (ZMod 8)))]
  refine congrArg _ (funext fun ξ => ?_)
  rw [mean_comm (unif (Vec 5 (ZMod 8)))]
  refine congrArg _ (funext fun ω => ?_)
  refine (mean_unif_equiv (Equiv.addRight fun i => (p.lift v ξ ω i : ZMod 8) - rest i) _).symm.trans ?_
  refine congrArg _ (funext fun g => congrArg φ (Prod.ext (funext fun i => ?_) (congrArg (Nonce.mk ξ ω) (funext fun i => ?_))))
  · simp only [Nonce.arc, Equiv.coe_addRight, Pi.add_apply]; ring
  · simp only [Equiv.coe_addRight, Pi.add_apply]; ring

namespace Local
/-- The residues that `solved` plants. -/
def residue (σ : Setting p) (A : Mat) (x : Nonce p) (u' : High) (b d : Vec 6 Fq) : Vec 6 Fq :=
  (16 : Fq) • (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - b + σ.R - d) + up u'
theorem mean_solved (σ : Setting p) (A : Mat) (m : Pair) (b d : Vec 6 Fq) (φ : Draw p → ℝ≥0∞) :
    mean (σ.solved A m b d) φ = mean σ.birth.again fun x => mean (unif High) fun u' =>
      mean (planted σ.named (residue σ A x u' b d)) fun cores => φ ⟨(x, cores), m, u'⟩ := by
  simp only [Setting.solved, mean_bind', mean_pure', residue]
theorem mean_fresh (σ : Setting p) (φ : Draw p → ℝ≥0∞) :
    mean (σ.fresh >>= onItems) φ = mean Stock.key fun m => mean σ.birth.again fun x => mean (unif High) fun u' =>
      mean (unif (Vec 6 Fq)) fun ξ' => mean (planted σ.named ξ') fun cores => φ ⟨(x, cores), m, u'⟩ := by
  simp only [Setting.fresh, onItems, mean_bind', mean_pure', ← mean_cores]
  rw [mean_comm Stock.key]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_comm]
  exact congrArg _ (funext fun m => mean_comm ..)
theorem image_neg_mask (A : Mat) (m : Pair) : image A (m.1, -m.2) = A.app (modq m.1) - modq m.2 := by
  simp only [Common.image, modq_neg, sub_eq_add_neg]
theorem image_mask (A : Mat) (m : Pair) (e : Vec 6 ℤ) : image A (m.1, e - m.2) = A.app (modq m.1) + modq e - modq m.2 := by
  simp only [Common.image, modq_sub, add_sub_assoc]
/-- The term of a draw whose residues solve for `d` is `d`. -/
theorem term_eq (σ : Setting p) (A : Mat) (x : Draw p) (d : Vec 6 Fq) :
    x.term A σ.R = d ↔ x.xi' = residue σ A x.items.1 x.dither (image A (x.masks.1, -x.masks.2)) d := by
  have e : x.term A σ.R = A.app ((8⁻¹ : Fq) • (x.items.1.xi - up x.items.1.u)) - image A (x.masks.1, -x.masks.2) + σ.R -
      (16⁻¹ : Fq) • (x.xi' - up x.dither) := by
    simp only [Draw.term, image_neg_mask, smul_sub, app_add, app_sub]; abel
  rw [e, residue]
  constructor
  · rintro rfl
    simp only [sub_sub_cancel, smul_inv16', sub_add_cancel]
  · intro h
    rw [h, add_sub_cancel_right, smul_inv16, sub_sub_cancel]

theorem cell_mul (h : p.r ≤ 13) : p.cell * 2 ^ p.r = 8380416 := by
  have : 2 ^ p.r ∣ q - 1 := (pow_dvd_pow 2 h).trans (by norm_num)
  exact Nat.div_mul_cancel this
theorem cell_pos (h : p.r ≤ 13) : 0 < p.cell := Nat.pos_of_ne_zero fun e => by
  have := cell_mul h; rw [e] at this; omega
theorem val_lt_of_ne {x : Fq} (h : x ≠ -1) : x.val < 8380416 := by
  have := ZMod.val_lt x
  by_contra c
  have e : x.val = 8380416 := by simp only [q] at this; omega
  exact h (by rw [← ZMod.natCast_zmod_val x, e]; decide)
theorem cells_some {d : Vec 6 Fq} {own : Vec 6 ℕ} : p.cells d = some own ↔ ∀ i, d i ≠ -1 ∧ (d i).val / p.cell = own i := by
  unfold Profile.cells
  split_ifs with h
  · exact ⟨nofun, fun c => by obtain ⟨i, e⟩ := h; exact absurd e (c i).1⟩
  · push Not at h
    simp only [Option.some.injEq, funext_iff]
    exact ⟨fun c i => ⟨h i, c i⟩, fun c i => (c i).2⟩
/-- Given cells that occur, the term is uniform on the values with these cells. -/
theorem fill_eq (h : p.r ≤ 13) (d₀ : Vec 6 Fq) : p.fill (p.cells d₀) = given (unif _) (p.cells · = p.cells d₀) := by
  rcases e : p.cells d₀ with _ | own
  · rfl
  have pos := cell_pos h
  have top (i) : p.cell * own i + p.cell ≤ 8380416 := by
    obtain ⟨a, b⟩ := cells_some.1 e i
    have : own i < 2 ^ p.r := by
      rw [← b, Nat.div_lt_iff_lt_mul pos, mul_comm, cell_mul h]; exact val_lt_of_ne a
    rw [← cell_mul h, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  let f (v : Vec 6 (Fin (p.cell - 1 + 1))) : Vec 6 Fq := fun i => ((p.cell * own i + (v i).val : ℕ) : Fq)
  have val (v i) : (f v i).val = p.cell * own i + (v i).val := by
    have := (v i).2; have := top i
    exact ZMod.val_cast_of_lt (by simp only [q]; omega)
  have into (v) : p.cells (f v) = some own := cells_some.2 fun i => by
    have := (v i).2; have := top i
    refine ⟨fun c => ?_, by rw [val, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), add_zero]⟩
    have c' := val v i
    rw [c, show (-1 : Fq).val = 8380416 by decide] at c'
    omega
  have e1 : p.fill (some own) = (unif _).map f := by
    simp only [Profile.fill, Profile.error, boxInt, PMF.monad_map_eq_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext₂ fun v i => ?_)
    simp [f, Profile.moved, modq]
  have nz : (unif (Vec 6 Fq)).toOuterMeasure {d | p.cells d = some own} ≠ 0 :=
    event_ne_zero_iff.2 ⟨d₀, e, PMF.mem_support_uniformOfFintype _⟩
  refine eq_of_flat (S := fun d => p.cells d = some own) (c := (Fintype.card (Vec 6 (Fin (p.cell - 1 + 1))) : ℝ≥0∞)⁻¹)
    (c' := (Fintype.card (Vec 6 Fq) : ℝ≥0∞)⁻¹ * ((unif (Vec 6 Fq)).toOuterMeasure {d | p.cells d = some own})⁻¹) (fun d => ?_) fun d => ?_
  · rw [e1]
    split_ifs with c
    · have c' := cells_some.1 c
      let v : Vec 6 (Fin (p.cell - 1 + 1)) := fun i => ⟨(d i).val % p.cell, by have := Nat.mod_lt (d i).val pos; omega⟩
      have fv : f v = d := funext fun i => by
        simp only [f, v]; rw [← (c' i).2, Nat.div_add_mod, ZMod.natCast_zmod_val]
      rw [map_apply_of_unique _ f fv fun w hw => funext fun i => Fin.ext ?_, unif_apply]
      have a := val w i; have b := val v i
      rw [hw] at a; rw [fv] at b; omega
    · rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨v, -, rfl⟩; exact c (into v)
  · rw [given_apply nz, unif_apply, ite_mul, zero_mul]
end Local

theorem behind : Behind := fun p σ A ok => by
  refine ⟨ext_mean fun φ => ?_, ?_⟩
  · rw [mean_map, mean_fresh]
    simp only [mean_map, mean_bind, Setting.behind, mean_bind', mean_solved]
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun u' => ?_)
    refine (mean_unif_equiv (turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - image A (m.1, -m.2) + σ.R) 0 (up u')) _).symm.trans ?_
    refine congrArg _ (funext fun d => ?_)
    have e : turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u)) - image A (m.1, -m.2) + σ.R) 0 (up u') d =
        residue σ A x u' (image A (m.1, -m.2)) d := by simp only [turn16, residue, Equiv.coe_fn_mk, add_zero]
    rw [e]
    refine mean_congr _ fun cores hc => ?_
    rw [(term_eq σ A ⟨(x, cores), m, u'⟩ d).2 (funext fun i => planted_xi hc i)]
  · rw [map_given]
    refine bind_congr_support _ fun o ho => ?_
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    rw [fill_eq ok.cell]

theorem uniformViews : UniformViews := fun p σ A own => by
  have two : (unif _).bind (σ.probe A own) = (σ.fresh >>= onItems).map fun x => { x with masks := 0 } := ext_mean fun φ => by
    rw [mean_map, mean_fresh]
    simp only [mean_bind, Setting.probe, mean_solved, mean_const]
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_comm (unif (Vec 6 Fq))]
    refine congrArg _ (funext fun u' => ?_)
    refine Eq.trans ?_ (mean_unif_equiv (turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u))) (σ.R - p.moved own) (up u')) _)
    refine congrArg _ (funext fun b => ?_)
    have e : turn16 (A.app ((8⁻¹ : Fq) • (x.xi - up x.u))) (σ.R - p.moved own) (up u') b = residue σ A x u' b (p.moved own) := by
      simp only [turn16, residue, Equiv.coe_fn_mk, add_sub_assoc]
    rw [e]
  refine ⟨ext_mean fun φ => ?_, two, fun s ρ c => ext_mean fun φ => ?_⟩
  · simp only [Profile.mask, Setting.real, Profile.fill, Setting.behind, Setting.probe, mean_map, mean_map', mean_bind, mean_bind',
      mean_pure', mean_solved]
    rw [mean_comm]
    refine congrArg _ (funext fun e => congrArg _ (funext fun m => congrArg _ (funext fun x => congrArg _ (funext fun u' => ?_))))
    have : residue σ A x u' (image A (m.1, e - m.2)) (p.moved own) =
        residue σ A x u' (image A (m.1, -m.2)) (p.moved own + modq e) := by
      simp only [residue, image_mask, image_neg_mask]
      exact congrArg (fun v => (16 : Fq) • v + up u') (by abel)
    rw [this]
  · rw [two, mean_map, mean_map, mean_fresh]
    simp only [mean_const, Birth.again, mean_bind', mean_pure', mean_unif_prod]
    have step (ξ : Vec 5 Fq) (ω) : (mean (unif High) fun u' => mean (unif (Vec 6 Fq)) fun ξ' => mean (planted σ.named ξ') fun cores =>
        φ (Draw.view ⟨(⟨ξ, ω, fun i => σ.birth.g i - σ.birth.rest i + p.lift σ.birth.named ξ ω i⟩, cores), 0, u'⟩ s σ ρ c)) =
        mean (unif High) fun w => mean (unif (Vec 6 Fq)) fun ψ' => φ (w, ψ', ξ + (8 : Fq) • scale c (modq s.1)) := by
      rw [mean_comm, mean_comm (unif High)]
      refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight ((16 : Fq) • p.moved ρ.J - (16 : Fq) • scale c (modq s.2))) _)
      refine congrArg _ (funext fun ξ' => ?_)
      rw [mean_comm]
      refine (mean_congr _ fun cores hc => ?_).trans (mean_const _ _)
      refine Eq.trans ?_ (mean_unif_equiv (Equiv.addRight fun i => ρ.turn i - (p.lift' (σ.named (p.slot i)) ρ.late ρ.J
        (cores (p.slot i)).xi (cores (p.slot i)).coins i : ZMod 16)) _)
      refine congrArg _ (funext fun u' => congrArg φ (Prod.ext (funext fun i => ?_) (Prod.ext ?_ rfl)))
      · simp only [Draw.view, Draw.top, Equiv.coe_addRight, Pi.add_apply, add_sub_assoc]
      · have : Draw.xi' ⟨(⟨ξ, ω, fun i => σ.birth.g i - σ.birth.rest i + p.lift σ.birth.named ξ ω i⟩, cores), 0, u'⟩ = ξ' :=
          funext fun i => planted_xi hc i
        simp only [Draw.view, Draw.low, Draw.point, this, Equiv.coe_addRight, add_sub_assoc]
    simp only [step, mean_const]
    refine (mean_unif_equiv (Equiv.addRight ((8 : Fq) • scale c (modq s.1))) fun ψ => mean (unif High) fun w =>
      mean (unif (Vec 6 Fq)) fun ψ' => φ (w, ψ', ψ)).trans ?_
    rw [mean_comm]
    exact congrArg _ (funext fun w => mean_comm ..)

theorem widens : Widens := fun p => ext_mean fun φ => by
  have neg (ψ : Vec 6 ℤ → ℝ≥0∞) : mean (boxInt 6 (-4) 8) (fun v => ψ (-v)) = mean (boxInt 6 (-4) 8) ψ := by
    simp only [boxInt, mean_map']
    refine (mean_unif_equiv (Equiv.piCongrRight fun _ => Fin.revPerm) _).symm.trans ?_
    refine congrArg _ (funext fun v => congrArg ψ (funext fun i => ?_))
    have := (v i).2
    simp only [Pi.neg_apply, Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Profile.mask, conv, Stock.key, mean_bind', mean_pure', mean_map']
  refine congrArg _ (funext fun m => ?_)
  rw [← neg fun v => mean p.error fun e => φ ((m, v) + (0, e))]
  refine congrArg _ (funext fun v => congrArg _ (funext fun e => congrArg φ (Prod.ext (add_zero _).symm ?_)))
  simp only [Prod.snd_add]; abel
end NunatakCores
