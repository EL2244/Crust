import NistP.Models.P384Adx.Base
import NistP.Word.TableCheckSound

/-!
# P-384 with 64-bit multiplications: from checked numbers to the tables of the model
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Adx
open NistP.Sched NistP.Word

/-- The offset of the stored y-coordinates: `2 H = 2 ^ 384 - 1 - p`. -/
def offset : ℕ := (2 ^ 384 - params384.p - 1) / 2

/-- A stored pair `(X, Y)` stands for the point `(2 X, 2 (Y - H))`. -/
def scale : Scale := ⟨2, 0, 2, -2 * offset⟩

/-- The model with the constants of the method and the tables `ls`. -/
def combOf (ls : List (List (ℤ × ℤ))) (twin : Bool) : Comb P384.F where
  half := ((params384.p + 1) / 2 : ℕ)
  H := (offset : ℕ)
  ones := (2 ^ 384 - 1 : ℕ)
  tab e i := let t := (ls.getD e []).getD i (0, 0); ((t.1 : P384.F), (t.2 : P384.F))
  twin := twin

theorem half_ok : 2 * (((params384.p + 1) / 2 : ℕ) : P384.F) = 1 := by
  have : ((2 * ((params384.p + 1) / 2) : ℕ) : P384.F) = ((1 : ℕ) : P384.F) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide +kernel)
  exact_mod_cast this

/-- STATUS: Numbers that the table checker accepts for a schedule with four tables meet the assumptions of the
fixed-base model. -/
theorem combOf_ok {S : Schedule} (h4 : S.tables.length = 4) {ls : List (List (ℤ × ℤ))}
    (h : areCombs params384 scale (params384.gx, params384.gy) S.tables ls = true) (twin : Bool) :
    (combOf ls twin).Ok S where
  half := half_ok
  ones := by
    have : ((2 ^ 384 - 1 : ℕ) : P384.F) = ((2 * offset : ℕ) : P384.F) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide +kernel)
    exact this.trans (by rw [Nat.cast_mul]; rfl)
  tab e he i hi := by
    obtain ⟨h1, h2⟩ := areCombs_sound (C := P384) P384.G_isAff h e (by omega)
    rw [← h1] at hi
    have := h2 i ((ls.getD e []).getD i (0, 0))
      (by rw [List.getD_eq_getElem?_getD (l := ls.getD e []), List.getElem?_eq_getElem hi]; rfl)
    convert this using 1 <;> simp [combOf, scale, Scale.x, Scale.y]
    ring

end NistP.Models.P384Adx
