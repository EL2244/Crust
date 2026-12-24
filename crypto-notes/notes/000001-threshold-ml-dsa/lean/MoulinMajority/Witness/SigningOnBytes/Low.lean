import MoulinMajority.Witness.OnBytes.RunPlan
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.Run (Tri Sit kit)

def mark (ys : List Bytes) : Bytes := List.replicate 64 ((encode ys).getD 3 0)

def stepsOf (z : GameState Tri) : List Step := z.2.runs.map (·.log.head?.elim .other (·.1.step))
structure Low2 (σ : Type) (o : Oracles) (h : Bytes → Dig) extends Run.Low σ o h where
  (name : σ → ℕ → Bytes)
  run : ∀ k ys u s y s', act (.sec (.run k ys) u) s y s' → name s' y = mark ys
  keep : ∀ x s y s', act x s y s' → ∀ i, named s i → named s' i ∧ name s' i = name s i
  seen : ∀ s, act .look s (stepsOf (core s), pubs (core s)) s
  fn : ∀ x s, act (.sec (.ask (.hash x))) s (h x) s

variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (L : Low2 σ o h)
def Marked (s : σ) (l : Link Tri) : Prop :=
  ∀ i ∈ l.task.partners l.party, L.named s (l.runs i) ∧ L.name s (l.runs i) = mark (l.sid :: (l.ends i).map l.task.part)

theorem path_keep {Q : Type} {R : Q → Type} {β : Type} {act : (x : Q) → σ → R x → σ → Prop} {name : σ → ℕ → Bytes}
    {named : σ → ℕ → Prop} (keep : ∀ x s y s', act x s y s' → ∀ i, named s i → named s' i ∧ name s' i = name s i) :
    ∀ (p : Prog Q R β) s b s', Approvals.Path act p s b s' → ∀ i, named s i → named s' i ∧ name s' i = name s i
  | .ret _, _, _, _, ⟨_, e⟩, i, n => by subst e; exact ⟨n, rfl⟩
  | .draw _ f, s, b, s', ⟨a, p⟩, i, n => path_keep keep (f a) s b s' p i n
  | .ask x f, s, b, s', ⟨y, s₁, a, p⟩, i, n => by
    obtain ⟨n₁, e₁⟩ := keep x s y s₁ a i n
    obtain ⟨n₂, e₂⟩ := path_keep keep (f y) s₁ b s' p i n₁
    exact ⟨n₂, e₂.trans e₁⟩
end MoulinMajority.ByteMove.Run.Sign
