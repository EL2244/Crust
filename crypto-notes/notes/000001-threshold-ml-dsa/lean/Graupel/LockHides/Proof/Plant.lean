import Graupel.LockHides.Proof.Adds
import Common.OracleGames.Proof.ReprogramWhole
/-! # Planted matrices are uniform -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
open Common.Reprogram (unif_equiv unif_prod unif_update)
theorem spots_le (m : Fin 5) : plantCount m ≤ 768 := by unfold plantCount; split_ifs <;> decide
theorem unit_val {m : Fin 5} (e : Fin (plantCount m)) : (unit e).val = e + 1 :=
  ZMod.val_cast_of_lt (by have := e.2; have := spots_le m; show _ < 769; omega)
theorem unit_ne {m : Fin 5} (e : Fin (plantCount m)) : unit e ≠ 0 := fun z => by
  have := unit_val e; rw [z, ZMod.val_zero] at this; omega
theorem tag_below {m : Fin 5} (h : m ≠ 4) (l : ℕ) : ∃ k : Fin 4, k.castSucc = m ∧ lockTag m l = some (k, digitP (3 - m) l) :=
  have : m.val < 4 := by omega
  ⟨⟨m, this⟩, rfl, dif_pos this⟩
theorem spot_injective (m : Fin 5) (l : ℕ) : Injective (plantTag m l) := fun e e' h => by
  by_cases m4 : m = 4
  · subst m4; exact Subsingleton.elim (α := Fin 1) e e'
  obtain ⟨k, -, hk⟩ := tag_below m4 l
  have : unit e = unit e' := by simpa [plantTag, hk] using h
  have := congrArg ZMod.val this
  rw [unit_val, unit_val] at this
  exact Fin.ext (by omega)
theorem spot_range (m : Fin 5) (l : ℕ) (t : LockTag) : t ∈ Set.range (plantTag m l) ↔
    (m = 4 ∧ t = none) ∨ ∃ k x, t = some (k, x) ∧ k.castSucc = m ∧ x ≠ digitP (3 - m) l := by
  by_cases m4 : m = 4
  · subst m4
    refine ⟨fun ⟨_, h⟩ => .inl ⟨rfl, h.symm⟩, fun h => ?_⟩
    obtain ⟨-, rfl⟩ | ⟨k, -, -, h, -⟩ := h
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact absurd h (Fin.castSucc_ne_last k)
  obtain ⟨k, e, hk⟩ := tag_below m4 l
  refine ⟨fun ⟨i, h⟩ => .inr ⟨k, _, by rw [← h, plantTag, hk]; rfl, e, by simpa using unit_ne i⟩, fun h => ?_⟩
  obtain ⟨h, -⟩ | ⟨k', x, rfl, e', ne⟩ := h
  · exact absurd h m4
  obtain rfl : k = k' := Fin.castSucc_injective _ (e.trans e'.symm)
  obtain ⟨i, hi⟩ := unit_onto m4 (sub_ne_zero.2 ne.symm)
  exact ⟨i, by simp [plantTag, hk, hi]⟩
theorem plant_spot (m l F A e) : unit e.val • plant m l F A (plantTag m l e) = A e := by
  rw [plant, (spot_injective m l).extend_apply, smul_inv_smul₀ (unit_ne e)]
def exchange (m : Fin 5) (l : ℕ) : Equiv.Perm (Family × (Fin (plantCount m) → LockMatrix)) :=
  Involutive.toPerm (fun z => (plant m l z.1 z.2, fun e => unit e.val • z.1 (plantTag m l e))) fun z => by
    refine Prod.ext (funext fun t => ?_) (funext fun e => plant_spot ..)
    by_cases h : ∃ e, plantTag m l e = t
    · obtain ⟨e, rfl⟩ := h
      simp only [plant, (spot_injective m l).extend_apply, inv_smul_smul₀ (unit_ne e)]
    · simp only [plant, extend_apply' _ _ _ h]
theorem first_of_perm {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : Equiv.Perm (A × B)) (g : A → γ)
    (f : A → B → γ) (h : ∀ a b, f a b = g (e (a, b)).1) : ((unif A).bind fun a => (unif B).map (f a)) = (unif A).map g := by
  have a := unif_equiv e fun z => PMF.pure (g z.1)
  rw [unif_prod, unif_prod] at a
  simp only [PMF.bind_const, ← h] at a
  exact a
theorem plant_law (m : Fin 5) (l : ℕ) :
    ((unif Family).bind fun F => (unif (Fin (plantCount m) → LockMatrix)).map fun A => (plant m l F A, A)) =
      (unif Family).map fun F => (F, fun e => unit e.val • F (plantTag m l e)) :=
  first_of_perm (exchange m l) _ _ fun F A => Prod.ext rfl (funext fun e => (plant_spot m l F A e).symm)
theorem plants : Plants := fun m l => ⟨spot_injective m l, spot_range m l, fun e =>
  bijective_iff_has_inverse.2 ⟨(unit e.val • ·), smul_inv_smul₀ (unit_ne e), inv_smul_smul₀ (unit_ne e)⟩,
  plant_spot m l, plant_law m l⟩
end Graupel.Lock
