import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Spec.Uc.QOutside
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.Sylvanite
/-!
Widening the free hash inputs of an environment, and the fact that the password layer's hash inputs lie outside the
OPRF's.
-/
open ENNReal
namespace Sylvanite
open Final Final.Model Final.Uc Sylvanite.Comp

namespace Final.Uc
variable {Q Leak α : Type} {R : Q → Type} {M : Model Q R} {free free' : Q → Prop}
def widenStep (h : ∀ q, free q → free' q) : ∀ q : (M.E ⊕ Q) ⊕ Call free,
    Env M free' Leak (SumR (SumR M.RE R) (Call.Ans R Leak) q)
  | .inl q => alone (Comp.ask q)
  | .inr (.hash q a) => call (RG := Call.Ans R Leak) (.hash q (h q a))
  | .inr (.key s) => call (RG := Call.Ans R Leak) (.key s)
  | .inr (.corrupt i) => call (RG := Call.Ans R Leak) (.corrupt i)
  | .inr (.upkeep i) => call (RG := Call.Ans R Leak) (.upkeep i)
  | .inr (.eval i t r) => call (RG := Call.Ans R Leak) (.eval i t r)
  | .inr (.value i t x) => call (RG := Call.Ans R Leak) (.value i t x)
  | .inr (.check i t x y) => call (RG := Call.Ans R Leak) (.check i t x y)
  | .inr (.cli q) => call (RG := Call.Ans R Leak) (.cli q)

/-- The same environment. -/
def widen (h : ∀ q, free q → free' q) (Z : Env M free Leak α) : Env M free' Leak α := Z.subst (widenStep h)

end Final.Uc

namespace Pw
theorem not_derive (t u : Bytes) : domain ++ t ≠ str "Sylvanite-v1-DeriveKey" ++ u := fun e => by
  have a : 14 ≤ domain.length := by decide +kernel
  have b : 14 ≤ (str "Sylvanite-v1-DeriveKey").length := by decide +kernel
  have n : domain.take 14 ≠ (str "Sylvanite-v1-DeriveKey").take 14 := by decide +kernel
  exact n (by rw [← List.take_append_of_le_length a, e, List.take_append_of_le_length b])

theorem outside_of_free {P : Params} (C : Consts P) (hC : C.id < 256) (b : Bytes) (h : free b) : outside C b := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨?_, fun m l e => ?_⟩
  · have : Hash.wordAt (domain ++ t) 0 = 0x74696e61766c7953#64 := by
      have l : 8 ≤ domain.length := by decide +kernel
      rw [Hash.wordAt, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length l]; decide +kernel
    rw [Uc.free, this, show (0x74696e61766c7953#64).toNat / 2 ^ 40 = 0x74696e by decide +kernel]; omega
  · obtain ⟨u, d⟩ : ∃ u, deriveIn C m l = str "Sylvanite-v1-DeriveKey" ++ u := by
      unfold deriveIn str
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      exact ⟨_, rfl⟩
    exact not_derive t u (e.trans d)
end Pw
end Sylvanite
