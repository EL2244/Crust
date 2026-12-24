import Sylvanite.Spec.Math.Passwords.WebDefs
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! Facts that hold of all results. -/
namespace Sylvanite.Pw.Web
open Final Harden
open Sylvanite.Comp hiding pure

variable {K St SK τ α β γ δ : Type}

/-- Answers in which hashes, random bytes and Argon2id change nothing. -/
structure Still (h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)) : Prop where
  block : ∀ s, ∃ y, ∀ t, h (.block s) t = .pure (y, t)
  rand : ∀ n t, h (.rand n) t = (bytes n).map (·, t)
  hard : ∀ c s x, ∃ y, ∀ t, h (.hard c s x) t = .pure (y, t)

variable (h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)) (shape : Bytes → Option Shape) (b : Bool)

/-- Every result of `c` has `P`. -/
def Sure (c : Hon K St SK α) (P : α → Prop) : Prop := ∀ t, ∀ o ∈ (c.run h t).support, P o.1

variable {h shape b}

theorem Sure.pure {a} {P : α → Prop} (x : P a) : Sure h (pure a) P := fun t o ho => by
  cases (PMF.mem_support_pure_iff _ _).1 ho; exact x
theorem Sure.bind {c : Hon K St SK α} {f : α → Hon K St SK β} {P Q} (x : Sure h c P) (y : ∀ a, P a → Sure h (f a) Q) :
    Sure h (c >>= f) Q := fun t o ho => by
  rw [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, ha, ho⟩ := ho
  exact y _ (x t a ha) _ o ho
theorem Sure.mono {c : Hon K St SK α} {P Q : α → Prop} (x : Sure h c P) (y : ∀ a, P a → Q a) : Sure h c Q :=
  fun t o ho => y _ (x t o ho)
theorem Sure.map {c : Hon K St SK α} {f : α → β} {P : β → Prop} (x : Sure h c fun a => P (f a)) : Sure h (f <$> c) P :=
  x.bind fun _ => .pure
theorem Sure.triv (c : Hon K St SK α) : Sure h c fun _ => True := fun _ _ _ => trivial

namespace J
theorem as_cases {m} [Monad m] [LawfulMonad m] (p : ExceptT Why m α) (f : α → ExceptT Why m γ) :
    p >>= f = ExceptT.lift p.run >>= fun | .ok a => f a | .error e => MonadExcept.throw e := by
  apply ExceptT.ext; rw [ExceptT.run_bind_lift, ExceptT.run_bind]
  congr 1; funext r; cases r <;> rfl
end J

end Sylvanite.Pw.Web
