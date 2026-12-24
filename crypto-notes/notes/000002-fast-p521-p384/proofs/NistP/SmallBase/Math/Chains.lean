import NistP.SmallBase.Check.ChainSteps
import NistP.SmallBase.Math.Windows
/-! # What a chain has to do -/
namespace NistP.SmallBase
variable {K : Type} [Field K] [DecidableEq K] {b : K}

/-- No doubling of R meets the point at infinity. -/
def Lasts (R : Pt (-3 : K) b) : Prop := ∀ i, (2 : ℤ) ^ i • R ≠ 0
/-- q is X and Z² for the abscissa of P over F·Z. -/
def Across (F : K) (P : Pt (-3 : K) b) (q : K × K) : Prop := ∃ x y Z, IsAff P x y ∧ Z ≠ 0 ∧ q = (x * (F * Z) ^ 2, Z ^ 2)

/-- I F R r: the room r holds R, among columns over F. -/
structure Chain.Follows (h : Chain) (b : K) (I : K → Pt (-3 : K) b → List K → Prop) : Prop where
  opening : ∀ {F T U t u}, F ≠ 0 → Over F T t → Lasts T → (h.parts → Over F U u ∧ Lasts U ∧ Fine T U ∧ Lasts (T + U)) → I F (if h.parts then T + U else T) ((ringOps K).opening h t u (F ^ 2))
  window : ∀ {F R T r t}, F ≠ 0 → I F R r → Lasts R → Over F T t → Fine ((2 : ℤ) ^ h.width • R) T → (h.parts → Lasts ((2 : ℤ) ^ h.width • R + T)) → I F ((2 : ℤ) ^ h.width • R + T) ((ringOps K).window h r t)
  closing : ∀ {F R T r t}, F ≠ 0 → I F R r → Lasts R → Over F T t → let q := (ringOps K).closing h r t
    if h.selected then (Fine ((2 : ℤ) ^ h.width • R) T → Across F ((2 : ℤ) ^ h.width • R + T) q.1) ∧ Across F ((2 : ℤ) ^ (h.width + 1) • R) q.2
    else ∃ Z, Z ≠ 0 ∧ q.2 = (Z ^ 2, Z ^ 3) ∧ Over (F * Z) ((2 : ℤ) ^ (h.width - 1) • R) q.1

/-- In fields where 2 and 3 are not zero -/
def Chain.Sound (h : Chain) : Prop := ∀ (K : Type) [Field K] [DecidableEq K] (b : K), (2 : K) ≠ 0 → (3 : K) ≠ 0 → ∃ I, h.Follows b I

end NistP.SmallBase
