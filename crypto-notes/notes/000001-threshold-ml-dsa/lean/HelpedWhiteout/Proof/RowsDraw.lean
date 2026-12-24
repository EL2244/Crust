import HelpedWhiteout.Statement.Rows
import Flurry.Model.Proof.Bridge.Laws
/-! # On uniform bytes a piece has the distribution of the sampler -/
noncomputable section
namespace HelpedWhiteout.Rows
open Common ShortLived Flurry.Model.Bridge

/-- Byte `b` of draw `t` of coefficient `i`, in either part. -/
abbrev Spots (u u' : ℕ) := (Fin (5 * 256) × Fin u × Fin 16) ⊕ (Fin (6 * 256) × Fin u' × Fin 16)
def spot {u u' : ℕ} : Spots u u' → Fin (4096 * (5 * u + 6 * u'))
  | .inl (i, t, b) => ⟨placeAt 0 u i t b, by have := (placeAt_lt (a := 0) (n := 5) i.2 t.2 b.2).2; omega⟩
  | .inr (i, t, b) => ⟨placeAt (4096 * (u * 5)) u' i t b, by
      have := (placeAt_lt (a := 4096 * (u * 5)) (n := 6) i.2 t.2 b.2).2; omega⟩
theorem spot_inj {u u' : ℕ} : Function.Injective (spot (u := u) (u' := u')) := by
  rintro (⟨i, t, b⟩ | ⟨i, t, b⟩) (⟨i', t', b'⟩ | ⟨i', t', b'⟩) h <;> simp only [spot, Fin.mk.injEq] at h
  · obtain ⟨e1, e2, e3⟩ := placeAt_inj t.2 t'.2 b.2 b'.2 h
    simp [Fin.ext e1, Fin.ext e2, Fin.ext e3]
  · have := (placeAt_lt (a := 0) (n := 5) i.2 t.2 b.2).2
    have := (placeAt_lt (a := 4096 * (u * 5)) (n := 6) i'.2 t'.2 b'.2).1; omega
  · have := (placeAt_lt (a := 0) (n := 5) i'.2 t'.2 b'.2).2
    have := (placeAt_lt (a := 4096 * (u * 5)) (n := 6) i.2 t.2 b.2).1; omega
  · obtain ⟨e1, e2, e3⟩ := placeAt_inj t.2 t'.2 b.2 b'.2 h
    simp [Fin.ext e1, Fin.ext e2, Fin.ext e3]
theorem baseAt_eq {c n : ℕ} (v : Fin c → Fin 256) (j : Fin 16 → Fin c) (h : ∀ b, (j b).val = 16 * n + b) :
    baseAt v n = Draw.signed (Draw.num fun b => v (j b)) := by
  unfold baseAt
  congr 2; funext b
  rw [dif_pos (h b ▸ (j b).2)]
  exact congrArg v (Fin.ext (h b).symm)
theorem draw_law (ws ws' : List ℕ) : (fun v : Fin (4096 * (5 * ws.length + 6 * ws'.length)) → Fin 256 =>
    ((polys v 0 ws 5, polys v (1280 * ws.length) ws' 6) : Pair)) <$> unif _ = Draw.pair ws ws' := by
  let B1 := Fin (5 * 256) × Fin ws.length × Fin 16
  let B2 := Fin (6 * 256) × Fin ws'.length × Fin 16
  let e := Equiv.sumArrowEquivProdArrow B1 B2 (Fin 256)
  let C1 := fun (z : B1 → Fin 256) (i : Fin (5 * 256)) => ∑ t : Fin ws.length, (ws[t] : ℤ) * Draw.signed (Draw.num fun b => z (i, t, b))
  let C2 := fun (z : B2 → Fin 256) (i : Fin (6 * 256)) => ∑ t : Fin ws'.length, (ws'[t] : ℤ) * Draw.signed (Draw.num fun b => z (i, t, b))
  have hf : (fun v : Fin (4096 * (5 * ws.length + 6 * ws'.length)) → Fin 256 =>
      ((polys v 0 ws 5, polys v (1280 * ws.length) ws' 6) : Pair)) = (Prod.map C1 C2 ∘ e) ∘ fun v j => v (spot j) := by
    funext v
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show polys v 0 ws 5 i = C1 (fun x => v (spot (.inl x))) i
      refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (baseAt_eq v (fun b => spot (.inl (i, t, b))) fun b => ?_)
      simp only [spot, placeAt, Fin.divNat, Fin.modNat]; ring
    · show polys v (1280 * ws.length) ws' 6 i = C2 (fun x => v (spot (.inr x))) i
      refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (baseAt_eq v (fun b => spot (.inr (i, t, b))) fun b => ?_)
      simp only [spot, placeAt, Fin.divNat, Fin.modNat]; ring
  have l1 : (unif (B1 → Fin 256)).map C1 = each (5 * 256) fun _ => Draw.value ws := blocks_law _ _
  have l2 : (unif (B2 → Fin 256)).map C2 = each (6 * 256) fun _ => Draw.value ws' := blocks_law _ _
  rw [pmfMap, hf, ← PMF.map_comp, unif_restrict _ spot_inj, ← PMF.map_comp, unif_map_equiv e, unif_prod]
  simp only [Draw.pair, pmfBind, pmfPure, ← l1, ← l2, Function.comp_def, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
    Prod.map]
theorem piece_eq (N T f m most C pick) : (setting N T f m most C pick).piece = Draw.pair (first m) (second m) :=
  draw_law (first m) (second m)
end HelpedWhiteout.Rows
