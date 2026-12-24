import Common.Hops.Proof.LawVia
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Proof.Game.Sessions.CapsBase
import Rime.BoundSessions.Statement.Loose
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.End
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Caps
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Z α β : Type} {V : Z → Type}

theorem avg_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by
  rw [fixed_bind]; exact avg_bind ..
theorem avg_map' (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by
  rw [fixed_map, avg_map]; rfl
theorem avg_pure' (g : (z : Z) → V z) (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : Prog Z V α)) F = F a := avg_pure a F
theorem avg_mono {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' := avg_le_avg fun a _ => h a
theorem ind_le {P P' : Prop} {d : Decidable P} {d' : Decidable P'} (h : P → P') : indB (@decide P d) ≤ indB (@decide P' d') := by
  by_cases e : P
  · simp [indB, e, h e]
  · simp [indB, e]
def Covers (l l' : Notes (setting ρ W)) : Prop := ∀ gid j,
  (∀ S c msg, (gid, j, Note.bind S c msg) ∈ l' → (gid, j, Note.bind S c msg) ∈ l) ∧
  ∀ c pts, (gid, j, Note.answer c pts) ∈ l' → (gid, j, Note.answer c pts) ∈ l
theorem released {l l' : Notes (setting ρ W)} (h : Covers l l') {gid : Dig} {msg y : Bytes}
    (e : Masked.Released (under l' gid) msg y) : Released (under l gid) y := by
  obtain ⟨S, c, k, ⟨j, hj⟩, e⟩ := e
  refine ⟨S, c, k, ⟨j, msg, mem_under.2 ((h gid j).1 _ _ _ (mem_under.1 hj))⟩, fun i hi ho => ?_⟩
  obtain ⟨pts, a, b⟩ := e i hi ho
  exact ⟨pts, mem_under.2 ((h gid i).2 _ _ (mem_under.1 a)), b⟩
end Rime.BoundSessions.Model.End
