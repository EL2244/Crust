import Gyre.Async.Proof.Runs.RunOutGive

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {s : Sid ℕ A}

def lives4 (L : ℕ) : List (Option ℕ) := [some L, some (L + 1), some (L + 2), some (L + 3)]

theorem four_of_lives {L : ℕ} (hr : s.committee = r4) (hl : s.hd.lives = lives4 L)
    (hform : (s.hd.kind = .keygen ↔ s.src = []) ∧ (s.hd.kind = .sign → s.hd.target = .empty)) :
    Four s ∧ Ctx.openOk Faults.none s = true ∧ ∀ k < 4, s.life (k + 1) = some (L + k) := by
  have hn : s.n = 4 := by simp [Sid.n, hr, r4, Committee.n]
  have hm : s.members = [1, 2, 3, 4] := by
    simp [Sid.members, Sid.positions, hn, Sid.life, hl, lives4, List.range']
  refine ⟨⟨hn, by simp [Sid.f, hr, r4], hm⟩, ?_, fun k hk => ?_⟩
  · simp [Ctx.openOk, Faults.none, hform.1, hl, lives4, hn, Sid.m, hm, Sid.t, Sid.a, hr, r4, Committee.a, Committee.n]
    exact or_iff_not_imp_left.2 fun h => hform.2 (not_not.1 h)
  · interval_cases k <;> simp [Sid.life, hl, lives4]

end JoinRun
end Gyre.Async
