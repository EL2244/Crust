import Freshet.Dealing.Witness.Statement
/-! # The specification's order of the values of degree `f` gives each row point its places -/
namespace Freshet.Dealing.Witness

theorem layOf_rows (Λ ks V : ℕ) (v : Fin V) (k : Fin 4) (c : Fin 9) :
    ∃ a p, layOf Λ ks V a p = some (.inr (v, k), c.castLE (by norm_num)) := by
  have hv := v.isLt; have hk := k.isLt; have hc := c.isLt
  refine ⟨⟨(17 * Λ + 17 * ks + 17 + 36 * v.val + 9 * k.val + c.val) / 128, by unfold chunksOf; omega⟩,
    ⟨(17 * Λ + 17 * ks + 17 + 36 * v.val + 9 * k.val + c.val) % 128, by omega⟩, ?_⟩
  unfold layOf
  simp only [Nat.div_add_mod]
  have e : 17 * Λ + 17 * ks + 17 + 36 * v.val + 9 * k.val + c.val - (17 * Λ + 17 * ks + 17) =
      36 * v.val + 9 * k.val + c.val := by omega
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  simp only [e, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE]
  omega

end Freshet.Dealing.Witness
