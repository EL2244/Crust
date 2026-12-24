import Sylvanite.Spec.Lemmas.Math.Protocol.Correct
import Sylvanite.Proof.Math.Protocol.Honest
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Games
/-!
Lemmas for correctness under fixed hash functions: the evaluation of `forFin`, that the witness of key coins
encrypts their public key, and that Finalize on the reply to `μ k + γ` returns the hashes of `χ(k + x_i)`.
-/
namespace Sylvanite
open _root_.Sylvanite.Neg Params _root_.Sylvanite.Comp

namespace Suite
variable {S : Suite}

theorem eval_forFin {Q α : Type} {R : Q → Type} {H : ∀ q, R q} {n : ℕ} {c : Fin n → Comp Q R α}
    {v : Fin n → α} (h : ∀ i, (c i).eval H = PMF.pure (v i)) :
    (forFin c).eval H = PMF.pure v := by
  induction n with
  | zero => simp [forFin]; exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [forFin, eval_bind, h, PMF.pure_bind, ih fun i => h i.succ]
    simp [Fin.cons_self_tail (q := v), show (fun i : Fin n => v i.succ) = Fin.tail v from rfl]

variable (H : ∀ q, S.R q)

@[simp] theorem eval_liftPk {α} (c : Comp S.pk.Q S.pk.R α) :
    (liftPk c).eval H = c.eval fun q => H (.inr (.inr q)) := eval_subst_of _ _ _ (fun _ => rfl) c

variable {H}

theorem encrypts_pub (c : S.P.KeyCoins) (A : S.P.MatA) : c.wit.Encrypts ⟨c.pub A, A⟩ := ⟨rfl, rfl⟩

/-- Finalize on the reply to slot values `μ k + γ` returns the hashes of `χ(k + x_i)`. -/
theorem finalize_respond (H : ∀ q, S.R q) (kid tag inputs ct sel) {k : S.P.F}
    {x : Fin S.P.nMain → S.P.F} (hx : ∀ i, x i ≠ 0 ∧ k + x i ≠ 0) {γ : S.P.Slot → S.P.F}
    (hγ : ∀ j, γ j ≠ 0) :
    ∃ resp, (S.respond kid tag ct fun j => S.muOf (S.slotX x sel) γ j * k + γ j).eval H
        = PMF.pure resp ∧
      (S.finalize ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩ resp).eval H
        = PMF.pure (some fun i => H (.inl (.h2 kid tag (inputs i) (S.P.chi (k + x i))))) := by
  set st : S.ClientState := ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩
  set z := fun j => S.muOf (S.slotX x sel) γ j * k + γ j with hz
  have hm : ∀ i, z (S.P.main i) = γ (S.P.main i) / x i * (k + x i) := fun i => by
    have := (hx i).1
    simp only [hz, muOf, slotX, Fin.addCases_left]; field_simp
  have hu : S.unblind st (fun i => S.P.chi (z (S.P.main i))) = fun i => S.P.chi (k + x i) := by
    funext i
    have : S.P.chi (γ (S.P.main i) / x i) ≠ 0 := by simp [hγ, (hx i).1]
    simp only [unblind, st, hm, chi_mul, blindOf, slotX, Fin.addCases_left]
    field_simp
  have hl : ¬ ∃ i, S.P.chi (z (S.P.main i)) ^ S.P.l ≠ 1 := by
    simp only [not_exists, not_not]
    exact fun i => S.P.chi_pow_l (by simp [hm, hγ, (hx i).1, (hx i).2])
  have he : S.expected st (fun i => S.P.chi (z (S.P.main i)))
      = fun g => S.P.chi (S.P.fold (fun j => z (S.P.chk j)) g) := by
    funext g
    rw [chi_fold, expected, hu]
    congr 1; funext j
    simp only [st, hz, blindOf, muOf, slotX, Fin.addCases_right]
    cases hj : sel j with
    | none => simp
    | some i =>
      have := (hx i).1
      simp only [Option.map_some, Option.getD_some, ← chi_mul]
      congr 1; field_simp
  have hf : ∀ hc, (S.accept st ⟨fun i => S.P.chi (z (S.P.main i)), hc⟩).eval H = PMF.pure true →
      (S.finalize st ⟨fun i => S.P.chi (z (S.P.main i)), hc⟩).eval H = PMF.pure (some fun i =>
        H (.inl (.h2 kid tag (inputs i) (S.P.chi (k + x i))))) := fun hc ha => by
    rw [finalize, eval_bind, ha, PMF.pure_bind, if_pos rfl, eval_map, hu,
      eval_forFin (v := fun i => H (.inl (.h2 kid tag (inputs i) (S.P.chi (k + x i))))) fun i => rfl,
      PMF.pure_map]
  by_cases h0 : S.P.nChk = 0
  · exact ⟨_, by simp only [respond, if_pos h0]; rfl, hf none (by rw [accept, if_neg hl, if_pos h0]; simp)⟩
  · refine ⟨_, by simp only [respond, if_neg h0, eval_bind, eval_hash, PMF.pure_bind]; rfl, hf _ ?_⟩
    rw [accept, if_neg hl, if_neg h0, he]
    simp [st]

end Suite
end Sylvanite
