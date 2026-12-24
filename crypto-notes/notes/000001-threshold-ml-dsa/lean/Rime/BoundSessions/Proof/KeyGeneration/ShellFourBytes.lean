import Rime.BoundSessions.Proof.KeyGeneration.ShellEufPlan
import Rime.BoundSessions.Proof.KeyGeneration.ShellInvStep
import Rime.Proof.KeyGeneration.ShellFourBytes
open Common Common.Hop
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (bind_test)
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.Four
export Rime.Keygen.Shell.Four (mapM_at)
end Rime.BoundSessions.Keygen.Shell.Four
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
structure Loads (o : (z : Ora T) → z.Ans) (P : Public G) (i : Party G) (x : List Key) (h : Held G) : Prop where
  seat : h.i = i
  root : (h.rootKey, h.ks) = o (.h (.rootKey (x.getD 0 0)))
  pair : ∀ j, h.pairKeys j = if G.pairs ∧ j ≠ i then x.getD (1 + (others i).idxOf j) 0 else 0
  piece : ∀ C ∈ held i, ∃ r, Hop.eval o (piece (T := T) (x.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0) P.sid C).run = some (r, h.E C)
  off : ∀ C ∉ held i, h.E C = 0
  image : ∀ C ∈ held i, Common.image (o (.a P.rho)) (h.E C) = P.img C
  check : ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf h.E i S)
theorem loads {o : (z : Ora T) → z.Ans} {P i x h} (e : Hop.eval o (load (T := T) P i x).run = some h) : Loads o P i x h := by
  simp only [load, eval_optionBind, eval_H, eval_expand, Option.bind_some, eval_keyId, eval_test, bind_test, eval_ite, eval_optionPure,
    eval_optionMapM] at e
  have key {f : PieceSet G → Option (Fin 64 × Pair)} {c d : List (Fin 64 × Pair) → Prop} {_ : ∀ a, Decidable (c a)} {_ : ∀ a, Decidable (d a)}
      {k : List (Fin 64 × Pair) → Held G} (e : (((held i).mapM f).bind fun a => if c a then if d a then some (k a) else none else none) = some h) :
      ∃ a, (held i).mapM f = some a ∧ c a ∧ d a ∧ k a = h := by
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    split_ifs at e; exact ⟨a, e1, ‹_›, ‹_›, Option.some.inj e⟩
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨a, e1, c, d, rfl⟩ : ∃ a, (held i).mapM _ = some a ∧ _ ∧ _ ∧ _ = h := by
    by_cases k : G.pairs = true
    · rw [if_pos k] at e; obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact key e
    · rw [if_neg k] at e; exact key e
  refine ⟨rfl, rfl, fun _ => rfl, fun C hC => ?_, fun C hC => ?_, c, d⟩
  · obtain ⟨y, h1, h2⟩ := (mapM_at e1).2 C hC
    exact ⟨y.1, by rw [h1]; simp only [h2]; rfl⟩
  · simp only [List.idxOf_eq_length hC, ← (mapM_at e1).1, List.getElem?_length]; rfl
end Rime.BoundSessions.Keygen.Shell.Four
