import Ml87.Glaze.Centred.Statement.Files
-- A copy of `Glaze.Centred.Proof.Files.Offsets` at the constants of ML-DSA-87.
/-! # The offsets under a fixed file and under a late one -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest
open Finset hiding image

theorem fewOffsets : FewOffsets := fun R k a => by
  refine (Set.ncard_le_ncard (t := R.offsets k a '' Set.univ) ?_).trans ((Set.ncard_image_le).trans (by simp [Set.ncard_univ]))
  rintro _ ⟨x, rfl, rfl⟩
  exact ⟨_, trivial, rfl⟩

/-- The bytes of the file with `v₀ = u` and zero in all other parts. -/
def lateBytes (u : Fin 256 → ℤ) (i : ℕ) : Fin 256 :=
  if i < 618304 then 0 else .ofNat _ (u (.ofNat _ ((i - 618304) / 3)) % 2 ^ 24 / 256 ^ ((i - 618304) % 3)).toNat
theorem late_get (u : Fin 256 → ℤ) {n i : ℕ} (h : i < n) : ((List.range n).map (lateBytes u)).getD i 0 = lateBytes u i := by
  simp [List.getD, h]

theorem lateFile : LateFile := by
  intro T dev k x u small
  obtain ⟨n, hn⟩ : ∃ n, n = 619072 := ⟨_, rfl⟩
  let F := File.read ((List.range n).map (lateBytes u))
  have y (j) (hj : j ∈ range 512) (p : Fin 256) : F.y j p = 0 := by
    have := mem_range.1 hj
    have z (i) (hi : i ∈ range 3) : ((List.range n).map (lateBytes u)).getD (225088 + 768 * j + 3 * p + i) 0 = 0 := by
      have := mem_range.1 hi
      rw [late_get u (by omega), lateBytes, if_pos (by omega)]
    simp only [F, File.read]
    rw [sum_eq_zero fun i hi => by rw [z i hi]; simp]; rfl
  have c (w p) : F.centre w p = 0 := by rw [File.centre, sum_eq_zero fun j hj => by rw [y j hj, mul_zero]]; rfl
  have v : F.v₀ = u := funext fun p => by
    have z (i) (hi : i < 3) : ((((List.range n).map (lateBytes u)).getD (618304 + 3 * p + i) 0).val : ℤ) = u p % 2 ^ 24 / 256 ^ i % 256 := by
      rw [late_get u (by omega), lateBytes, if_neg (by omega), show (618304 + 3 * p + i - 618304) / 3 = p by omega,
        show (618304 + 3 * p + i - 618304) % 3 = i by omega, Fin.ofNat_val_eq_self, Fin.val_ofNat, Int.natCast_mod,
        Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by positivity))]; rfl
    have := abs_lt.1 (small p)
    simp only [F, File.read, sum_range_succ, sum_range_zero, z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num), sgn]
    omega
  refine ⟨(List.range n).map (lateBytes u), by simpa using hn, ?_⟩
  change ∃ e, ∀ p : Fin 256, (Rules.centred T dev F).offset k x _ = _
  clear_value F
  refine ⟨((Rules.centred T dev F).index k (trim false x)).1, fun p => ?_⟩
  have a : (p.castLE (by norm_num) : Fin (7 * 256)).divNat = 0 := Fin.ext (Nat.div_eq_of_lt p.isLt)
  have b : (p.castLE (by norm_num) : Fin (7 * 256)).modNat = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  have t : (Rules.centred T dev F).ten = false := rfl
  have o (x o) : (Rules.centred T dev F).offsets k x o =
    offsetOf (fun p => ((F.centring T k.1.2 x o.2 p + turn o.1 F.v₀ p : ℤ) : Fq).valMinAbs) o.2 := rfl
  rw [Rules.offset, t, o]
  generalize ((Rules.centred T dev F).index k (trim false x)).1 = e
  rw [offsetOf, if_pos a, b, File.centring, c, zero_add, v]
  have : |turn e u p| < 2 ^ 21 := by
    rw [turn, abs_mul]
    split <;> split <;> simpa using small _
  rw [abs_lt] at this
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [q]; omega, by simp only [q]; omega⟩

end Glaze.Game.Named
