import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlgMore
/-!
Congruence lemmas for `Keys.join` and `Keys.over`. A matrix commuting with a query has entries unchanged under
`Query.onPart`, also when lifted by `anc`.
-/
open ENNReal Matrix
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) {M : Reg (Q S QR)} [DecidableEq QR]
  [∀ q, Nonempty (RR q)]
theorem join_congr {η} {H H' : ∀ q, R S RR q} {c} (h : H c = H' c) : K.join η H c = K.join η H' c := by
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> simp only [Keys.join, h]

theorem over_congr {z} {H H' : ∀ q, R S RR q} {c} (h : H c = H' c) : K.over z H c = K.over z H' c := by
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> simp only [Keys.over, h]

instance (q : PQ S u) : Nonempty (PR S u q) := by cases q <;> infer_instance

/-! ### Locality -/
section
variable {K₀ : Matrix M.W M.W ℂ} {q : Query (R S RR) M}

noncomputable abbrev anc (K₀ : Matrix M.W M.W ℂ) : Matrix (reg1 u M).W (reg1 u M).W ℂ :=
  onLeft (Equiv.refl (M.W × S.H.RT)) K₀

theorem anc_at (h : (Op.query q).Commutes K₀) {v w} (e : anc (u := u) K₀ v w ≠ 0) :
    q.at' v.1 = q.at' w.1 := h.2 _ _ fun e' => e (ite_eq_right_iff.2 fun _ => e')

theorem on_comm (h : (Op.query q).Commutes K₀) (p H v w) :
    K₀ (q.onPart p H v) (q.onPart p H w) = K₀ v w := by
  by_cases e : q.at' v = q.at' w
  · simp only [Query.onPart, Equiv.coe_fn_mk]
    by_cases hp : p (q.at' w)
    · rw [if_pos hp, if_pos (e ▸ hp)]; exact h.1 ..
    · rw [if_neg hp, if_neg (e ▸ hp)]
  · rw [not_not.1 (mt (h.2 v w) e), not_not.1 (mt (h.2 _ _) (by rwa [on_keeps, on_keeps]))]

theorem perA_comm (h : (Op.query q).Commutes K₀) (p : S.H.RT → _) (H : S.H.RT → _) (v w) :
    anc (u := u) K₀ (perA (fun a => q.onPart (p a) (H a)) v) (perA (fun a => q.onPart (p a) (H a)) w) =
      anc (u := u) K₀ v w := by
  show (if v.2 = w.2 then K₀ (q.onPart _ _ v.1) (q.onPart _ _ w.1) else 0) = if v.2 = w.2 then _ else 0
  split_ifs with e
  · rw [e]; exact on_comm h ..
  · rfl

end

end Sylvanite.Suite.QPrf
