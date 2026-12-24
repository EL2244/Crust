import Refine.GlazeNamed.Proof.Own.SteerParts
/-! # SteerC on a file -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Out Pad rot ringMul lowBits highBits low Mat modq)
open Common.KeyOnly (Public)
open Fips204 (R ml65)
open Mldsa (used intProduct)
open _root_.JointTest (Chal Rules offsetOf summed seedOf Fit polyMul conjugate largest bySize trim edges least column onColumn rowZero)
open Finset

variable {k : Public} {col : ℕ → ℕ → ℕ → ℤ} {t0 : List R} {n dev : ℕ} {w : Pad 11}

theorem number_slice (b : Bytes) : ∀ m i, number ((b.drop i).take m) = ∑ j ∈ range m, (b.getD (i + j) 0).val * 256 ^ j
  | 0, _ => by simp [number]
  | m + 1, i => by
    have ih := number_slice b m (i + 1)
    rw [sum_range_succ', pow_zero, mul_one, show i + 0 = i from rfl]
    simp only [pow_succ, ← mul_assoc, ← sum_mul, ← add_assoc, show ∀ j, i + j + 1 = i + 1 + j by omega, ← ih]
    by_cases h : i < b.length
    · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.getD_eq_getElem _ _ h]
      simp only [number, List.map_cons, Nat.ofDigits_cons]; ring
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]
      simp [number]
/-- The two files have the same parts. -/
structure SameFile (F : Steering.File) (G : JointTest.File) : Prop where
  (dual : F.dual = G.dual) (mu : F.mu = G.mu) (y : F.y = G.y) (v0 : ∀ p : Fin 256, F.v0 p = G.v₀ p)
theorem sameFile (b : Bytes) : SameFile (Centred.decode b) (.read b) := by
  have s (i m) : Centred.signed b i m = JointTest.sgn (8 * m) (∑ j ∈ range m, (b.getD (i + j) 0).val * 256 ^ j) := by
    rw [Centred.signed, number_slice]; push_cast; rfl
  refine ⟨funext₂ fun j p => ?_, funext₂ fun j i => s .., funext₂ fun j p => s .., fun p => s ..⟩
  simp only [Centred.decode, JointTest.File.read, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl
variable {F : Steering.File} {G : JointTest.File} (hF : SameFile F G)
include hF
theorem centre_eq (v : Fin 256 → Fq) (f : ℕ → ℤ) (hf : ∀ p : Fin 256, f p = (v p).val) (p : Fin 256) : F.centre f p = G.centre v p := by
  have st : F.start f = G.start v := funext fun j => by
    rw [Steering.File.start, JointTest.File.start, ← Fin.sum_univ_eq_sum_range fun p => F.dual j p * ((Steering.phase (f p) + 128) / 256 % 16),
      hF.dual]
    refine congrArg (fun x => (x + 8) % 16 - 8) (sum_congr rfl fun p _ => congrArg _ ?_)
    rw [hf, Steering.phase, JointTest.File.place]
    push_cast; rfl
  have pl : F.plane = G.plane := funext₂ fun g j => by rw [Steering.File.plane, JointTest.File.plane, hF.mu]; rfl
  rw [Steering.File.centre, JointTest.File.centre, JointTest.File.coordinates, st, pl, hF.y]; rfl
omit hF in
theorem centred_index : (Rules.centred n dev G).index k w = least fun o => edges dev (JointTest.phase (summed false n w +
    rot o.2.val (column k.1.2 1) + onColumn k.1.2 (G.centring n k.1.2 (rowZero w) o.2))) (JointTest.phase (onColumn k.1.2 G.v₀)) o.1 := by
  simp only [Rules.centred, Rules.ending]
omit hF in
theorem centred_offset : (Rules.centred n dev G).offset k w = offsetOf (fun p => ((G.centring n k.1.2 (rowZero w) ((Rules.centred n dev G).index k w).2 p +
    JointTest.turn ((Rules.centred n dev G).index k w).1 G.v₀ p : ℤ) : Fq).valMinAbs) ((Rules.centred n dev G).index k w).2 := by
  simp only [Rules.offset, Rules.centred, Rules.ending, trim, Bool.false_eq_true, if_false]
omit hF in
theorem centred_point : (Rules.centred n dev G).point k w = summed false n w + k.1.2.app (modq ((Rules.centred n dev G).offset k w)) := by
  simp only [Rules.point, Rules.offset, Rules.centred, Rules.ending]
omit hF in
theorem placed_some (S : Steering.Key) (hS : S.file = some F) (W o) (e : ((Steering.grid 8 512).argmin (Steering.centredScore S W F)).getD (0, 0) = o)
    (U : ℕ → ℤ) (hU : U = fun i => Common.modpm (Steering.centring S W F o.1 i + Steering.sign o.2 * Steering.turn F.v0 (o.2 % 256) i) q) :
    Steering.placed S W = (o, fun a i => (W a i + Steering.product (S.col 0 a) U i + Steering.turn (S.col 1 a) o.1 i) % q, some (.ofFn fun i => U i)) := by
  simp only [Steering.placed, hS, e, hU]
variable (h : Cols k col) {W : ℕ → ℕ → ℤ} (im : ∀ x : Fin (6 * 256), W (x.val / 256) (x.val % 256) = (summed false n w x).val)
include h im
theorem centring_eq (b : Fin 8) (p : Fin 256) : Steering.centring (key65 4092 dev col t0 (some F)) W F b p = G.centring n k.1.2 (rowZero w) b p := by
  rw [Steering.centring, JointTest.File.centring]
  refine centre_eq hF _ _ (fun p => ?_) p
  have := p.isLt
  have a := im (p.castLE (by norm_num))
  have e := rot_low b (column k.1.2 1) (p.castLE (by norm_num)) _ (column_get h 1 _)
  simp only [Fin.val_castLE, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this] at a e
  rw [← cast_val, Int.cast_add, a, rowZero, rowZero, e, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [summed, trim, Bool.false_eq_true, if_false]
  rfl
theorem centred_best : ((Steering.grid 8 512).argmin (Steering.centredScore (key65 4092 dev col t0 (some F)) W F)).getD (0, 0) =
    indexOf ((Rules.centred n dev G).index k w) := by
  rw [centred_index]
  refine least_eq _ _ fun o => ?_
  rw [Steering.centredScore]
  refine edges_eq _ _ _ (fun a i => Steering.phase ((W a i + Steering.turn (col 1 a) o.2 i +
      Steering.product (col 0 a) (Steering.centring (key65 4092 dev col t0 (some F)) W F o.2) i) % q))
    (fun a j => Steering.phase (Steering.product (col 0 a) F.v0 j)) (fun x => ?_) fun x i => ?_
  · rw [phase_eq, Pi.add_apply, Pi.add_apply, rot_low o.2 (column k.1.2 1) x (col 1 (x.val / 256)) (column_get h 1 x),
      onColumn_get h _ _ (centring_eq (dev := dev) (t0 := t0) hF h im o.2), ← cast_val, im]
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [phase_eq, onColumn_get h _ _ hF.v0, cast_val, show (finProdFinEquiv (x.divNat, i)).val / 256 = x.val / 256 from
      congrArg Fin.val (Fips204.Ntt.divNat_pair _ _), show (finProdFinEquiv (x.divNat, i)).val % 256 = i.val from
      congrArg Fin.val (Fips204.Ntt.modNat_pair _ _), Steering.product, Int.emod_emod_of_dvd _ dvd_rfl]
omit hF h im in
theorem modpm_eq (x : ℤ) : Common.modpm x q = (x : Fq).valMinAbs := by
  rw [ZMod.valMinAbs_def_pos, cast_val, Common.modpm]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [← cast_val]
  generalize (x : Fq).val = v
  simp only [Common.q]; omega
omit hF h im in
theorem offsetOf_low (u : Fin 256 → ℤ) (b) (i : Fin 256) : offsetOf u b (i.castLE (by norm_num)) = u i := by
  have := i.isLt
  rw [offsetOf, if_pos (Fin.ext (Nat.div_eq_of_lt this))]
  exact congrArg u (Fin.ext (Nat.mod_eq_of_lt this))
theorem placed_at (o : ZMod 512 × Fin 8) (eo : ((Steering.grid 8 512).argmin (Steering.centredScore (key65 4092 dev col t0 (some F)) W F)).getD (0, 0) = indexOf o)
    (u : Fin 256 → ℤ) (hu : ∀ p, u p = ((G.centring n k.1.2 (rowZero w) o.2 p + JointTest.turn o.1 G.v₀ p : ℤ) : Fq).valMinAbs) :
    ∃ V, Steering.placed (key65 4092 dev col t0 (some F)) W = (indexOf o, V, some (.ofFn u)) ∧
      ∀ x : Fin (6 * 256), (V (x.val / 256) (x.val % 256) : Fq) = summed false n w x + k.1.2.app (modq (offsetOf u o.2)) x := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℤ, U = fun i => Common.modpm (Steering.centring (key65 4092 dev col t0 (some F)) W F o.2 i +
    Steering.sign o.1.val * Steering.turn F.v0 (o.1.val % 256) i) q := ⟨_, rfl⟩
  have e (i : Fin 256) : U i = u i := by rw [hu, ← centring_eq hF h im, turn_eq _ _ _ hF.v0, ← modpm_eq, hU]
  refine ⟨fun a i => (W a i + Steering.product (col 0 a) U i + Steering.turn (col 1 a) o.2 i) % q, ?_, fun x => ?_⟩
  · rw [placed_some _ rfl W _ eo U hU, show (fun i : Fin 256 => U i) = u from funext e]; rfl
  · rw [ZMod.intCast_mod, offset_get h u U e, im]
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_assoc]
/-- Lines 3 and 4 of SteerC. -/
theorem placed_centred : ∃ V, Steering.placed (key65 4092 dev col t0 (some F)) W = (indexOf ((Rules.centred n dev G).index k w), V,
      some (.ofFn fun i => (Rules.centred n dev G).offset k w (i.castLE (by norm_num)))) ∧
    ∀ x : Fin (6 * 256), (V (x.val / 256) (x.val % 256) : Fq) = (Rules.centred n dev G).point k w x := by
  obtain ⟨V, a, b⟩ := placed_at (t0 := t0) hF h im _ (centred_best hF h im) _ fun _ => rfl
  refine ⟨V, a.trans ?_, fun x => (b x).trans ?_⟩
  · rw [centred_offset]
    simp only [offsetOf_low]
  · rw [centred_point, centred_offset, Pi.add_apply]

end Refine.Glaze.Play
