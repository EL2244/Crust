import Model.SG.Same
import Model.SK.Top
/-! The end of a forgery that also tests Few. -/
namespace E2E.SG
open MM Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1} {s : RWorld K} {U : Setup} {g : Nat}

def Spent (U : Setup) (g : Nat) (s : RWorld K) (k : Key) (M : Bytes) : Prop := RSigned U s k M ∨ ¬ Few g s
theorem spent_pos (h : Few g s) {E o} : rforged (Spent U g) E o s = rforged (RSigned U) E o s := by
  simp only [rforged, Spent, h, not_true, or_false]
theorem spent_neg (h : ¬ Few g s) {E o} : rforged (Spent U g) E o s = .ret false := if_neg fun a => a.2 (.inr h)
/-- On the store S, this end at the cap g is the plain end at the cap g / m. -/
def Fewer (K : Kem1) (S : Codec → Nat → Nat → Sys (BQ K) (BA K)) : Prop :=
  ∀ cd U (cap cap' : Caps) np nk cm m named A, np ≤ 2 ^ 120 → 0 < m ∧ Stays U m → cap' = { cap with kg := cap.kg / m } →
    rplay U cap np named (Borne U) A (rforged (Spent U cap.kg)) (S cd nk cm) ≤ rplay U cap' np named (Borne U) A (rforged (RSigned U)) (S cd nk cm)
theorem supp_le {γ : Type} {d : Dist γ} {p : γ → Prop} (h : ∀ r, d.Supp r → p r) (f : γ → Rat) : d.E f ≤ d.E fun r => if p r then f r else 0 :=
  E_mono_supp fun r hr => by rw [if_pos (h r hr)]; exact Rat.le_refl
theorem ite_neg {p : Prop} {d : Decidable p} {u : Rat} (h : p → u ≤ 0) : @ite _ p d u 0 ≤ 0 := by
  split
  · exact h ‹_›
  · exact Rat.le_refl

end E2E.SG
