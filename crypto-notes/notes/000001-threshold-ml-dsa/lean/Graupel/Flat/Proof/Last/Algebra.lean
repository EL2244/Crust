import Graupel.Flat.Proof.Last.Defs
/-! # The last lock secret: planted streams and their samples -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
open Common.Reprogram (unif_equiv unif_update)
open Graupel.Lock (unif_each each_bind each_pmf_map each_restrict unif_same sampled_eq)
abbrev Line := Fin 43 → LockRow ZP
theorem plant_cases (d : GateKey) : (d = 0 ∧ ∀ S₀ S₁ U, plantLine d S₀ S₁ U = update U 0 S₀) ∨ ∃ n, d n ≠ 0 ∧
    ∀ S₀ S₁ U, plantLine d S₀ S₁ U =
      update (update U 0 (S₀ - S₁)) n.succ ((d n)⁻¹ • (S₁ - ∑ m ∈ univ.erase n, d m • U m.succ)) := by
  cases e : (List.finRange 42).find? (d · ≠ 0) with
  | none =>
    refine .inl ⟨funext fun n => ?_, fun _ _ _ => by simp only [plantLine, e]⟩
    exact not_not.1 fun ne => List.find?_eq_none.1 e n (List.mem_finRange n) (decide_eq_true ne)
  | some n =>
    exact .inr ⟨n, of_decide_eq_true (List.find?_some (p := fun x => decide (d x ≠ 0)) e), fun _ _ _ => by simp only [plantLine, e]⟩
theorem plant_fits (d : GateKey) (S₀ S₁ : LockRow ZP) (U : Line) :
    S₀ = plantLine d S₀ S₁ U 0 + ∑ n, d n • plantLine d S₀ S₁ U n.succ ∧
      (d ≠ 0 → S₁ = ∑ n, d n • plantLine d S₀ S₁ U n.succ) := by
  obtain ⟨rfl, e⟩ | ⟨n, ne, e⟩ := plant_cases d
  · rw [e]; simp
  · rw [e]
    have sum : ∑ m, d m • update (update U 0 (S₀ - S₁)) n.succ
        ((d n)⁻¹ • (S₁ - ∑ m ∈ univ.erase n, d m • U m.succ)) m.succ = S₁ := by
      rw [← add_sum_erase _ _ (mem_univ n), update_self, smul_inv_smul₀ ne, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      refine congrArg _ (sum_congr rfl fun m hm => ?_)
      rw [update_of_ne fun e => (mem_erase.1 hm).1 (Fin.succ_injective _ e), update_of_ne (Fin.succ_ne_zero m)]
    rw [sum, update_of_ne (Fin.succ_ne_zero n).symm, update_self]
    exact ⟨(sub_add_cancel ..).symm, fun _ => rfl⟩
theorem redraw {I Y γ : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y] (i : I) (F : (I → Y) → PMF γ) :
    ((unif (I → Y)).bind fun f => (unif Y).bind fun y => F (update f i y)) = (unif (I → Y)).bind F :=
  (PMF.bind_comm ..).trans (unif_update i F)
theorem plant_unif (d : GateKey) :
    ((unif Line).bind fun U => (unif (LockRow ZP × LockRow ZP)).map fun y => plantLine d y.1 y.2 U) = unif Line := by
  obtain ⟨-, e⟩ | ⟨n, ne, e⟩ := plant_cases d
  · have step (U : Line) : ((unif (LockRow ZP × LockRow ZP)).map fun y => plantLine d y.1 y.2 U) =
        (unif (LockRow ZP)).bind fun a => PMF.pure (update U 0 a) := by
      simp only [e]
      exact (Reprogram.unif_prod fun y : LockRow ZP × LockRow ZP => PMF.pure (update U 0 y.1)).trans
        (congrArg _ (funext fun a => PMF.bind_const _ (PMF.pure (update U 0 a))))
    simp only [step]
    rw [redraw 0 PMF.pure, PMF.bind_pure]
  · have step (U : Line) : ((unif (LockRow ZP × LockRow ZP)).map fun y => plantLine d y.1 y.2 U) =
        (unif (LockRow ZP)).bind fun a => (unif (LockRow ZP)).bind fun c => PMF.pure (update (update U 0 a) n.succ c) := by
      let T := ∑ m ∈ univ.erase n, d m • U m.succ
      let f : LockRow ZP × LockRow ZP ≃ LockRow ZP × LockRow ZP :=
        ⟨fun y => (y.1 - y.2, (d n)⁻¹ • (y.2 - T)), fun y => (y.1 + (d n • y.2 + T), d n • y.2 + T),
          fun y => by simp [smul_inv_smul₀ ne], fun y => by simp [inv_smul_smul₀ ne]⟩
      simp only [e]
      exact (unif_equiv f fun y => PMF.pure (update (update U 0 y.1) n.succ y.2)).trans (Reprogram.unif_prod _)
    simp only [step]
    rw [redraw 0 fun V : Line => (unif (LockRow ZP)).bind fun c => PMF.pure (update V n.succ c), redraw n.succ PMF.pure,
      PMF.bind_pure]
theorem unif_stream : unif LastStream = each 6 fun _ => unif Line := (unif_same ..).trans (unif_each 6 Line)
theorem unif_halves : unif Halves = each 6 fun _ => unif (LockRow ZP × LockRow ZP) := (unif_same ..).trans (unif_each 6 _)
theorem sown_unif (d : GateKey) : ((unif LastStream).bind fun U => (unif Halves).map (sown d U)) = unif LastStream := by
  have := each_bind (fun _ : Fin 6 => unif Line) fun _ U =>
    (unif (LockRow ZP × LockRow ZP)).map fun y => plantLine d y.1 y.2 U
  simp only [plant_unif, each_pmf_map] at this
  rw [unif_stream, unif_halves]
  exact this.symm
variable (C : Caps) (D : LockSecret)
theorem sown_fits (d : GateKey) (U : LastStream) (y : Halves) : Fits d (sown d U y) y := fun l =>
  plant_fits d (y l).1 (y l).2 (U l)
theorem first_fst (K : Option (Fin 7 → GateKey)) (z : Point) : (first K z).map (·.1) = unif LastStream := by
  have plain : ((unif LastStream).bind fun U => (PMF.pure (U, (none : Option Halves))).map (·.1)) = unif LastStream := by
    simp only [PMF.pure_map]; exact PMF.bind_pure _
  rw [first, PMF.map_bind]
  cases K with
  | none => exact plain
  | some gk =>
    by_cases f : z.2.2.Formed
    · simp only [if_pos f, PMF.map_comp]; exact sown_unif _
    · simp only [if_neg f]; exact plain
theorem samples_eq (b : Bool) :
    (each 6 fun _ => (gridSample (2 ^ C.bits) b D).bind fun a => (gridSample (2 ^ C.bits) b D).map (a, ·)) =
      (unif Halves).bind fun y => (rests C b).map (paired C b D y) := by
  have one : ((gridSample (2 ^ C.bits) b D).bind fun a => (gridSample (2 ^ C.bits) b D).map (a, ·)) =
      (unif (LockRow ZP × LockRow ZP)).bind fun y => ((each 256 fun _ => coin (2 ^ C.bits) b).bind fun w =>
        (each 256 fun _ => coin (2 ^ C.bits) b).map (w, ·)).map fun w => (joined b y.1 D w.1, joined b y.2 D w.2) := by
    refine ext_mean fun g => ?_
    simp only [sampled_eq, mean_bind, mean_map, mean_unif_prod]
    exact congrArg _ (funext fun a => mean_comm ..)
  simp only [one]
  rw [each_bind, unif_halves]
  simp only [each_pmf_map]
  rfl
theorem each_flat {α : Type} (m : ℕ) (p : PMF α) :
    (each m fun _ => each 256 fun _ => p).map (fun y (x : Fin (m * 256)) => y x.divNat x.modNat) =
      each (m * 256) fun _ => p := by
  ext v
  rw [PMF.map_apply, tsum_eq_single fun r i => v (finProdFinEquiv (r, i)), if_pos, each_apply, each_apply,
    ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  · simp only [each_apply]
  · exact funext fun x => congrArg v (finProdFinEquiv.apply_symm_apply x).symm
  · exact fun y hy => if_neg fun e => hy (by
      rw [e]; funext r i
      exact congrArg (fun z : Fin m × Fin 256 => y z.1 z.2) (finProdFinEquiv.symm_apply_apply (r, i)).symm)
theorem rests_side (b : Bool) (c : Prop) [Decidable c] : (rests C b).map (fun w l => if c then (w l).1 else (w l).2) =
    each 6 fun _ => each 256 fun _ => coin (2 ^ C.bits) b := by
  rw [rests, ← each_pmf_map _ fun _ (v : _ × _) => if c then v.1 else v.2]
  refine congrArg _ (funext fun _ => ext_mean fun g => ?_)
  by_cases e : c <;> simp only [e, mean_bind, mean_map, if_true, if_false, mean_const]
theorem rests_at (b : Bool) (c : Prop) [Decidable c] {n : ℕ} (le : n ≤ 6 * 256) :
    (rests C b).map (fun w (π : Fin n) => (if c then (w (.ofNat 6 (π / 256))).1 else (w (.ofNat 6 (π / 256))).2) (.ofNat 256 π)) =
      each n fun _ => coin (2 ^ C.bits) b := by
  rw [← each_restrict _ (Fin.castLE_injective le), ← each_flat, ← rests_side C b c, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun w => funext fun π => ?_)
  have a : (Fin.ofNat 6 (π / 256)) = (π.castLE le).divNat := Fin.ext (Nat.mod_eq_of_lt (by have := π.2; omega))
  rw [a]; rfl
variable {C} (x : Close) (d : Try) (h : Held) (M : LockPlace → ℝ) (a : Halves) (X : LastStream)
theorem use_eq (b : Bool) : ((rests C b).bind fun w => symbols C x d h M (paired C b D a w)) =
    each (x.ask d.uk).n fun π => (coin (2 ^ C.bits) b).bind fun v => Lock.noisyMod x.rest
      (M ((x.ask d.uk).place π) + (x.ask d.uk).offset π + (gridPoint v.1 + ((if b then lockDot
        (if h.2.1.rejected x.value ≠ 0 then (a (.ofNat 6 (π / 256))).1 else (a (.ofNat 6 (π / 256))).2)
        (fun k => (D k : ZP)) (.ofNat 256 π) else 0) + v.2).val) / P) := by
  rw [each_bind, ← rests_at C b (h.2.1.rejected x.value ≠ 0) ((lockLength_le x.size).trans (by decide)), PMF.bind_map]
  refine congrArg _ (funext fun w => ?_)
  simp only [comp_def, symbols]
  refine congrArg _ (funext fun π => ?_)
  by_cases c : h.2.1.rejected x.value ≠ 0
  · simp only [if_pos c]; rfl
  · simp only [if_neg c]; rfl
theorem use_false (grid : 11 ≤ C.bits) :
    ((rests C false).bind fun w => symbols C x d h M (paired C false D a w)) = unif _ := by
  rw [use_eq, unif_each]
  refine congrArg _ (funext fun π => ?_)
  simp only [coin, Bool.false_eq_true, if_false, zero_add]
  exact Lock.wire_uniform x.pos.1.ne' _ _ (pow_dvd_pow 2 grid)
theorem names_iff {r : Report} (formed : r.Formed) (gk : GateKey) (e : gk - r.key = 0) : r.Names gk := fun n => by
  rw [sub_eq_zero.1 e]; exact (ZMod.val_cast_of_lt (formed n)).symm
theorem use_true (fits : Fits (d.gk - d.report.key) X a) (shut : Shut x d h) (formed : d.report.Formed) :
    ((rests C true).bind fun w => symbols C x d h M (paired C true D a w)) = led C true D x d h M X := by
  rw [use_eq, led, if_pos rfl, placed]
  refine congrArg _ (funext fun π => ?_)
  refine Lock.place_real (2 ^ C.bits) x.pos.1.ne' _ ⟨0, ?_⟩
  have lt : π.val / 256 < 6 := by have : π.val < lockLength x.size := π.2; have := lockLength_le x.size; omega
  have line : Fin.ofNat 6 (π / 256) = ⟨π / 256, lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
  have row : (if h.2.1.rejected x.value ≠ 0 then (a ⟨_, lt⟩).1 else (a ⟨_, lt⟩).2) =
      ((h.2.1.rejected x.value : ℤ) : ZP) • X ⟨_, lt⟩ 0 + ∑ n, (d.gk - d.report.key) n • X ⟨_, lt⟩ n.succ := by
    by_cases c : h.2.1.rejected x.value = 0
    · rw [if_neg (not_not.2 c), c, Int.cast_zero, zero_smul, zero_add]
      exact (fits _).2 fun e => shut.elim (· (names_iff formed _ e)) (· c)
    · have one : h.2.1.rejected x.value = 1 := by
        unfold Lock.Picked.rejected at c ⊢; split_ifs at c ⊢ <;> simp_all
      rw [if_pos c, one, Int.cast_one, one_smul]; exact (fits _).1
  rw [if_pos rfl, line, row, Pi.add_apply, lastTerm, dif_pos (show ((x.ask d.uk).place π).val / 256 < 6 from lt),
    add_sub_cancel_left, Int.cast_zero]
  exact sub_self _
theorem lastTerm_open (op : ¬ Shut x d h) : lastTerm X D (h.2.1.rejected x.value) (d.gk - d.report.key) = 0 := by
  obtain ⟨names, r⟩ := not_or.1 op
  have e : d.gk - d.report.key = 0 := sub_eq_zero.2 (funext fun n => by
    rw [Report.key, not_not.1 names n, ZMod.natCast_zmod_val])
  funext π
  rw [e, not_not.1 r, lastTerm]
  split_ifs
  · simp [lockDot, ringMul]
  · rfl
end Graupel.Flat.Signer.Fifth
