import NilasRoot.Statement.Thresholds
import NilasRoot.Proof.Nilas
/-! # Approvers that hold lists of several thresholds -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
open Nilas (Params State)
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

theorem own_t (c : Vouched I) (t : ℕ) (e : t = P.T) : testVouches { P with T := t } I c = testVouches P I c := by subst e; rfl
theorem mixed_le (n B) : (mixedLeaf P I n).forge B ≤ (nilasLeaf P I n).forge B := by
  rw [Leaf.forge, Leaf.forge, Challenger.adv, Challenger.adv, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_
  refine win_bind_mono _ _ _ fun y _ => win_bind_mono _ _ _ fun r _ => ?_
  obtain ⟨⟨⟨c, s⟩, g⟩, T⟩ := r
  by_cases e : c.L.t = P.T
  · have : ({ P with T := c.L.t } : Params) = P := by rw [e]
    refine le_of_eq ?_
    show win _ ((testVouches { P with T := c.L.t } I c).via place >>= _) _ = win _ ((testVouches P I c).via place >>= _) _
    congr 2
    · exact congrArg (Prog.via place) (own_t P I c _ e)
    · funext o; cases o with
      | none => rfl
      | some f => simp [e]
  · refine (win_eq_zero _ (leaves_support (P := Not) (leaves_bind (leaves_true _) ?_) _ _)).trans_le zero_le
    rintro (_ | f) -
    · exact id
    · exact leaves_bind (leaves_true _) fun _ _ h => e h.2.1
theorem calls_mixed (n : ℕ) {qI : ℕ} (hI : Nilas.Bounded I qI) (c : Vouched I) :
    ((mixedLeaf P I n).check c).Calls (fun _ => true) (1 + 128 * qI) := by
  show ((testVouches { P with T := c.L.t } I c).via place).Calls _ _
  by_cases t : c.L.t ≤ 128
  · exact (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact Prog.Calls.call_one _)
      (calls_check { P with T := c.L.t } I hI c)).mono (by simp; exact Nat.mul_le_mul_right _ t)
  · rw [testVouches, dif_neg (fun h => t (h.1.1.2.1.trans h.1.1.2.2.1))]
    trivial
theorem mixedUnderRoot : MixedUnderRoot := fun P I n _ _ _ nd =>
  have ok := plainFormat _ _ _ _ (mixedLeaf P I n) _ _ _ bytes_injective fun c : Vouched I =>
    noDraw_check { P with T := c.L.t } I nd c
  ⟨ok, under_check P I _ _ (fun qI => 1 + 128 * qI) (fun _ hI => calls_mixed P I n hI)
    (fun B => (mixed_le P I n B).trans (forge_le P I B)) _ _ _ _ _ _ _ _ _ ok⟩
end NilasRoot
