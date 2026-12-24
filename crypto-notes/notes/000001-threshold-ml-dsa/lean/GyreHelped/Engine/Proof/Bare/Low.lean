import GyreHelped.Engine.Statement.Bare
/-! # The layer reads `D` only modulo 1024

Since `q ≡ 1 (mod 1024)`, the offset `o = D + 1024 ⌊(q - D + 512)/1024⌋ - q` is the residue of `D - 1` in `[-511, 512]`, a function of
`D mod 1024`, and the high bits read `D` modulo 16, which divides 1024. -/
namespace GyreHelped.Engine.Bare
open Common

/-- The value of `lowD d` at a coefficient is that of `d` modulo 1024. -/
theorem val_lowD (d : Vec 6 Fq) (k : Fin (6 * 256)) : (lowD d k).val = (d k).val % 1024 := by
  unfold lowD
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

/-- The offset of `D` depends on `D mod 1024` alone. -/
theorem offset_lowD (d : Vec 6 Fq) (k : Fin (6 * 256)) : offset (d k) = offset (lowD d k) := by
  unfold offset
  rw [val_lowD]
  have h := (d k).val_lt
  generalize (d k).val = a at h ⊢
  simp only [q] at h ⊢
  omega

/-- The lift of `x` depends on `D mod 1024` alone. -/
theorem lift_lowD (d : Vec 6 Fq) (k : Fin (6 * 256)) (x : Fq) : lift (d k) x = lift (lowD d k) x := by
  unfold lift; rw [offset_lowD]

/-- A residue modulo 16 of `D` is that of `D mod 1024`. -/
theorem cast_lowD (d : Vec 6 Fq) (k : Fin (6 * 256)) :
    (((lowD d k).val : ℕ) : ZMod 16) = (((d k).val : ℕ) : ZMod 16) := by
  rw [val_lowD, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (by norm_num)

/-- **The layer reads `D` only modulo 1024.** -/
theorem readsLow : ReadsLow := by
  intro d
  refine ⟨offset_lowD d, lift_lowD d, ?_, ?_, ?_, ?_, ?_⟩
  · funext x u k; unfold rounded; rw [lift_lowD]
  · funext w k; unfold digits; rw [cast_lowD]
  · funext e k; unfold highOf; rw [cast_lowD]
  · funext y k; unfold Layer.highOfPacked; rw [cast_lowD]
  · funext t c v; unfold Passes; simp only [offset_lowD d]
end GyreHelped.Engine.Bare
