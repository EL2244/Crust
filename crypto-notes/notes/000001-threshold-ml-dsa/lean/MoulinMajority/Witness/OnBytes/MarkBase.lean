import MoulinMajority.Witness.OnBytes.MarkSpec
import MoulinMajority.Witness.OnBytes.Sec
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup} (k : Kit G) (g : Tab k)

theorem safe_refused (s : Safe G) (n : ℕ) (x : StreamId ⊕ List Bytes × Bool) :
    s.answer k true (.refused n x) = pure ([], s) ∧ words k g s (n, x) = [] ∨ ∃ (f : Fun) (F : f.Ans → Bytes),
      s.answer k true (.refused n x) = (F ·, s) <$> (.ask (.inr f) .ret : Sf G f.Ans) ∧ words k g s (n, x) = F (g (funAt k f)) := by
  rcases x with x | ⟨y, h⟩ <;> rw [words, Safe.answer]
  · rcases x.input with _ | y
    · exact .inl ⟨rfl, rfl⟩
    · rw [Option.elim_some, Option.elim_some, Safe.gAt]
      exact .inr ⟨.g _ _, (Stream.refused · (modulus x.2.1)), rfl, rfl⟩
  · rw [Safe.prfAt]
    exact .inr ⟨.prf _ _ _, (Stream.refused · (modulus h)), rfl, rfl⟩
theorem sec_refused (n : ℕ) (x : StreamId ⊕ List Bytes × Bool) (u) (m : (Mid G).σ) (lo : (Lows k).σ) :
    fixed g (Hop.raise (handler k (.sec (.refused n x) u) (m, lo))) = PMF.pure (words k g lo.1 (n, x), (m, lo)) := by
  rw [sec_handler, sec_lows]
  obtain ⟨e, e'⟩ | ⟨f, F, e, e'⟩ := safe_refused k g lo.1 n x <;> rw [e, e'] <;> rfl
end MoulinMajority.ByteMove.Wit
