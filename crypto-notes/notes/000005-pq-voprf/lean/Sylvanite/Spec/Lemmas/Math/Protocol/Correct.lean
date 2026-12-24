import Sylvanite.Spec.Math.Protocol.Honest
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Games
/-!
Facts about evaluating `retry`, `hash` and `liftCl` under a fixed oracle `H`, and `KeyFacts`, what holds of every
server key KeyGen returns.
-/
namespace Sylvanite
open _root_.Sylvanite.Neg Params _root_.Sylvanite.Comp

namespace Suite
variable {S : Suite}

theorem mem_eval_retry {Q α : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R (Option α)} {n : ℕ} {a : α}
    (h : some a ∈ ((retry c n).eval H).support) : some a ∈ (c.eval H).support := by
  induction n with
  | zero => simp [retry] at h
  | succ n ih =>
    simp only [retry, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨_ | b, hb, h⟩ := h
    · exact ih h
    · simp at h; exact h ▸ hb

variable (H : ∀ q, S.R q)

@[simp] theorem eval_hash (q : S.HQ) :
    @Comp.eval _ _ (no_index (S.HR q)) H (hash q) = PMF.pure (H (.inl q) : S.HR q) := rfl
@[simp] theorem eval_liftCl {α} (c : Comp S.cl.Q S.cl.R α) :
    (liftCl c).eval H = c.eval fun q => H (.inr (.inl q)) := eval_subst_of _ _ _ (fun _ => rfl) c
/-- What is true of every key that KeyGen returns. -/
structure KeyFacts (sk : S.ServerKey) : Prop where
  hA : S.H.toA (H (.inl (.expA sk.pk.seed))) = some sk.A
  cert : S.cert sk.coins.wit
  K2 : sk.coins.K2
  mat : sk.pk.mat = sk.coins.pub sk.A
  proof : ∃ mask, some sk.π ∈ ((S.pk.prove sk.pk sk.A sk.coins.wit mask).eval
    fun q => H (.inr (.inr q))).support
  kid : sk.kid = H (.inl (.kid sk.pk sk.π))

end Suite
end Sylvanite
