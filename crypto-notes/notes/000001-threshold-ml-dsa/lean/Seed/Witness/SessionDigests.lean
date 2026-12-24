import Seed.Statement.SessionDigests
import Seed.Witness.SessionFrame
/-! # Digests of 48 bytes meet the premises of the layer with real digests, and the term Collide is small -/
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Seed.Session

/-- Digests of 48 bytes. -/
abbrev Digest := Fin (2 ^ 384)
/-- With up to 128 parties, 36 rows of the check and one row of the table or more, there are free places, and a digest
fits in a point and in a slice. -/
theorem digests_fit {U V : Type} [Fintype V] [Nonempty V] (n f T c : ℕ) (hn : n ≤ 128) (row : U → V)
    (keyed : V → Prop) :
    2 * n < Fintype.card Zp ∧
    Fintype.card Digest ≤ Fintype.card (Point (sized n f T row keyed) (sizedFrame n f T c row keyed).τ) ∧
    Fintype.card Digest ≤ Fintype.card (Fin (cols (sized n f T row keyed)) → Zp) := by
  refine ⟨by rw [ZMod.card]; omega, le_trans ?_ (Fintype.card_le_of_injective (fun y : Fin 36 → Zp => (0, y))
    fun _ _ e => (Prod.mk.inj e).2), le_trans ?_ (Fintype.card_le_of_injective
      (fun y : (Fin 21 → Zp) × (Fin 21 → Zp) => entryVec (sized n f T row keyed) fun _ _ => ((y.1, 0), y.2))
      fun a b e => ?_)⟩
  · simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]; decide +kernel
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, ZMod.card]; decide +kernel
  · have := congrFun (congrFun ((entryVec _).injective e) (Classical.arbitrary V)) 0
    exact Prod.ext (congrArg (·.1.1) this) (congrArg (·.2) this)
/-- At 128 parties, 2^64 calls and 2^40 rounds the term Collide is below 2^-241. -/
theorem collide_small : Real.collide Digest 128 (2 ^ 64) (2 ^ 40) ≤ 1 / 2 ^ 241 := by
  rw [Real.collide, Fintype.card_fin, show 2 ^ 384 = 2 ^ 143 * 2 ^ 241 from pow_add 2 143 241, Nat.cast_mul, ← div_div]
  push_cast
  gcongr <;> norm_num
end Seed.Witness.Session
