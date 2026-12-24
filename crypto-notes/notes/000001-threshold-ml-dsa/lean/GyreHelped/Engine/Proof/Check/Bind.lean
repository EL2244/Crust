import GyreHelped.Engine.Proof.Check.Rules
/-! # A plan followed by another

Before its pass, `c.bind k` runs as `c`; after the inputs that pass `c` with result `a`, it runs as `k a`. So the claims on a batch,
stated on the inputs from its first node, apply to the prefix of a bound plan up to the batch's pass. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function

namespace Plan
variable {κ : ℕ} {S α β : Type}

theorem bind_after (c : Plan κ S α) (hc : ∀ a, c ≠ .pass a) (k : α → Plan κ S β) (e : Input κ) :
    (c.bind k).after e = (c.after e).bind k := by
  cases c <;> cases e <;> first | rfl | exact absurd rfl (hc _) |
    (simp only [bind, after_show_shown, after_list_listed, after_sealed_sealed]; split_ifs <;> rfl)

/-- Before any pass of `c`, the bound plan runs as `c`. -/
theorem run_bind (k : α → Plan κ S β) : ∀ (c : Plan κ S α) (V : List (Input κ)),
    (∀ V₀ e a, V₀ ++ [e] <+: V → c.run V₀ ≠ .pass a) → (c.bind k).run V = (c.run V).bind k
  | c, [], _ => rfl
  | c, e :: V, h => by
    have hc : ∀ a, c ≠ .pass a := fun a => h [] e a (by simp)
    rw [run_cons, bind_after c hc, run_bind k (c.after e) V fun V₀ e' a hp => by
      simpa using h (e :: V₀) e' a (by simpa using hp), run_cons]

/-- After the inputs that pass `c` with result `a`, the bound plan runs as `k a`. -/
theorem run_bind_pass (k : α → Plan κ S β) (c : Plan κ S α) (V W : List (Input κ)) (a : α) (h : c.run V = .pass a) :
    (c.bind k).run (V ++ W) = (k a).run W := by
  have hno : ∀ V₀ e b, V₀ ++ [e] <+: V → c.run V₀ ≠ .pass b := by
    rintro V₀ e b ⟨t, rfl⟩ hp
    rw [run_append, run_append, hp, run_cons, after_pass, run_stop, run_stop] at h
    exact stop_ne_pass h
  rw [run_append, run_bind k c V hno, h]
  rfl
end Plan
end GyreHelped.Engine
