import Rime.BoundSessions.Proof.Agreement.KeyRoleOne
import Rime.BoundSessions.Proof.Agreement.KeyRoleTwo
import Rime.BoundSessions.Proof.KeyGeneration.RoleTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Tags ind_le val_const val_mono)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Host routes routes_few routes_weigh through)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
theorem roles (tl : Tools) : Roles := fun G T c C' ld w B v M fit hv hs => by
  obtain ⟨e⟩ : Nonempty (Tags G) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    exact fit.small.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have : ∀ x : Deal G, Countable x.Ans := fun x => by cases x <;> infer_instance
  have k := keyed_hop Deal.law tl fit c (lv := 2) (by omega) (routes e) (routes_weigh e) (routes_few e) B v M hv hs
  have top {S : Type} (lv) (h k : Host T S) (t) : worth₂ C' ld c lv h k t B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => (val_mono _ (fun a u => (val_mono h (fun b _ => ind_le b) _ _).trans (val_const ..).le) _ _).trans
      (val_const ..).le).trans (avg_const ..).le)
  have a := ENNReal.toReal_mono (top _ _ _ _) (One.worth_le' (C' := C') (ld := ld) e c B)
  have b := ENNReal.toReal_mono (top _ _ _ _) (Two.worth_le' (C' := C') (ld := ld) e c B)
  rw [← worth_eq, ← boxed_worth] at a b
  exact (Real.sqrt_le_sqrt a).trans (le_trans k (add_le_add (Real.sqrt_le_sqrt (add_le_add b le_rfl)) le_rfl))
end Rime.BoundSessions.Agreement.Keygen.Couple
theorem Rime.BoundSessions.Agreement.Keygen.roles (tl : Rime.Tools) : Keygen.Roles := Keygen.Couple.roles tl
