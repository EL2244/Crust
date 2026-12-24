import LargeTables.Proof.Join.Values.Star

/-! # The values of the first batch of key generation -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame LargeTables.Setting.Program
open MoulinTables (gram cross)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {L : F.Layout} {w : F.setting.Vals}

theorem out_int {H σ : Type} (k : Ring H σ) (c : ℤ) (b) : k.out (c : k.P) b = c := by
  rw [← map_intCast (algebraMap k.A k.P), Ring.out_algebraMap]
theorem sum_filter_finRange {n : ℕ} {M : Type} [AddCommMonoid M] (q : Fin n → Prop) [DecidablePred q] (f : Fin n → M) :
    (((List.finRange n).filter fun k => decide (q k)).map f).sum = ∑ k with q k, f k := by
  rw [← List.sum_toFinset f ((List.nodup_finRange n).filter _), List.toFinset_filter, List.toFinset_finRange]
  exact sum_congr (filter_congr fun _ _ => by simp) fun _ _ => rfl
theorem secret_add (e : Entry) : coefficient (secretOf w) e + 4 = (drawnAt w (F.keyAt e).1 (F.keyAt e).2 : ℕ) := by
  cases e <;> simp [coefficient, secretOf]

variable (ok : F.Ok) (hP : (F.firstBatch.program L).Sane) (hw : (F.firstBatch.program L).Begins w)
include ok hP hw
theorem key_laned (t z u) : Laned (F.keyWire t u) (((F.firstBatch.program L).last w).1 .bit · z)
    fun b => F.key.gates.wires () (fun k => bitAt w (.keyIn t k) (z, b)) u :=
  circuit_laned ok.circuits.2.2.2.1.1 (β := fun k b => bitAt w (.keyIn t k) (z, b)) (name := .keyGate t) (fun _ => laned_drawn ok hw rfl z)
    (fun _ => rfl) (fun x => congrFun (gate_laned (ρ := .bit) (x := .keyGate t x) ok hP hw rfl) z) u
theorem first_packed' (t) : ((F.firstBatch.program L).last w).1 .long (.packed t) = fun s => F.long.inn fun b => (drawnAt w t (s, F.downL.lane b) : ℕ) := by
  refine (gate_laned (ρ := .long) (x := .packed t) ok hP hw rfl).trans (funext fun z => congrArg _ (funext fun b => ?_))
  have t' (k) := lifted_value (ρ := .long) (a := (z, b)) ((last_lift_form (w := w) (ρ := .long) hP (l := .key t k) rfl z (F.downL.lane b)).trans
    (quad_value (key_laned ok hP hw t z) _ _))
  simp only [List.map_map, Function.comp_def, t', ← Fin.sum_univ_def, drawnAt, KeyGates.value, MoulinCores.Circuits.number]
  push_cast; rfl
theorem first_equal' (e) : ((F.firstBatch.program L).last w).1 .long (.equal e) = fun _ => ((coefficient (secretOf w) e + 4 : ℤ) : F.long.P) := by
  refine (sums_plain (ρ := .long) (x := .equal e) ok hP hw rfl).trans (funext fun _ => ?_)
  have : (Term.prod (wire (F := F) (ρ := .long) (.packed (F.keyAt e).1)) one).value ((F.firstBatch.program L).last w) (pos .long (F.keyAt e).2) =
      (drawnAt w (F.keyAt e).1 (F.keyAt e).2 : ℕ) := by
    show F.long.out (_ * _) _ = _
    rw [at_one, mul_one, at_wire, Int.cast_zero, add_zero, first_packed' ok hP hw, Ring.out_inn]
    simp only [pos, Frame.lane, Equiv.apply_symm_apply]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, this, secret_add, map_natCast, Int.cast_natCast]
theorem first_gramEq' (k) : ((F.firstBatch.program L).last w).1 .long (.gramEq k) = fun _ => ((gram (secretOf w) k : ℤ) : F.long.P) := by
  refine (sums_plain (ρ := .long) (x := .gramEq k) ok hP hw rfl).trans (funext fun _ => ?_)
  have hs (e : Entry) (z) : (wire (F := F) (ρ := .long) (.equal e) (-4)).at (((F.firstBatch.program L).last w).1 .long · z) =
      ((coefficient (secretOf w) e : ℤ) : F.long.P) := by
    rw [at_wire, first_equal' ok hP hw]; push_cast; ring
  rw [star_value 12 k (X := secretOf w) (S := secretOf w) (fun e => by rw [hs, out_int]) fun e => hs e _, map_intCast]
  simp only [gram, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
theorem first_gram' (k) : ((F.firstBatch.program L).last w).1 .long (.gram k) = Pi.single F.base ((gram (secretOf w) k : ℤ) : F.long.P) := by
  refine (sums_one (ρ := .long) (x := .gram k) ok hP hw rfl).trans (congrArg _ ?_)
  have : (Term.prod (wire (F := F) (ρ := .long) (.gramEq k)) one).value ((F.firstBatch.program L).last w) (pos .long (F.base, F.first)) =
      (gram (secretOf w) k : ℤ) := by
    show F.long.out (_ * _) _ = _
    rw [at_one, mul_one, at_wire, Int.cast_zero, add_zero, first_gramEq' ok hP hw, out_int]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, this, map_intCast]
theorem first_squares' : ((F.firstBatch.program L).last w).1 .long .squares = Pi.single F.base ((sideSquares (gram (secretOf w)) : ℤ) : F.long.P) := by
  refine (sums_one (ρ := .long) (x := .squares) ok hP hw rfl).trans (congrArg _ ?_)
  have this (k : Fin 256) : (Term.prod (wire (F := F) (ρ := .long) (.gramEq k)) (wire (.gramEq k))).value ((F.firstBatch.program L).last w) (pos .long (F.base, F.first)) =
      (gram (secretOf w) k ^ 2 : ℤ) := by
    show F.long.out (_ * _) _ = _
    rw [at_wire, Int.cast_zero, add_zero, first_gramEq' ok hP hw, ← Int.cast_mul, out_int, sq]
  simp only [List.map_map, Function.comp_def, one_mul, this]
  rw [sum_filter_finRange, ← Int.cast_sum, map_intCast, sideSquares]
theorem first_masks' : ((F.firstBatch.program L).last w).1 .long .masks = Pi.single F.base (mixed (ρ := .long) (fun _ : Bool => True)
      (fun i => pos .long (F.base, F.maskLane i)) (fun i => (maskOf w (F.maskAt i) : ℕ)) (w.1 .long .masks) F.base) := by
  refine sums_lanes (ρ := .long) (x := .masks) ok hP hw rfl fun i _ => ?_
  have o (b) := lifted_value (ρ := .long) (a := pos .long (F.maskAt i)) (l := .mask b) (β := liftAt w .long (.mask b) (F.maskAt i))
    (v := (F.firstBatch.program L).last w) (by
      have := last_lift_source (w := w) hP (ρ := .long) (l := .mask b) rfl (F.maskAt i).1 (F.maskAt i).2
      simpa only [pos, Frame.lane, Equiv.apply_symm_apply] using this)
  simp only [List.map_map, Function.comp_def, o, one_mul, ← Fin.sum_univ_def, maskOf, MoulinCores.Circuits.number]
  push_cast; rfl
omit ok hw in
theorem first_maskBit' (b) : ((F.firstBatch.program L).last w).1 .bit (.maskBit b) = fun s => F.bits.inn (w.2 .long (.mask b) s) := by
  rw [last_parity hP (role_source (ρ := .bit) (x := .maskBit b) rfl), last_lift (G := F.setting) hP (ρ := Rg.long) (l := LongLift.mask b) rfl]; rfl

end LargeTables.Run.Over
