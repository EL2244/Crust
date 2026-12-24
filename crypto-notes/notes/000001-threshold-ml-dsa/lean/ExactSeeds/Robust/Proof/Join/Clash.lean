import ExactSeeds.Robust.Proof.Join.ClashLow
/-! # New names, digests and salts seldom meet old values -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open SlotBatch.Joined.Proof.Clash (spent_three mean_budget)
namespace Clash
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {N : ℕ}

theorem value_mono (σ : J.Desk h × Flags J) (m m' : ℕ) (l : m' ≤ m) : value N σ m' ≤ value N σ m :=
  value_quiet (by omega) (by omega) id
theorem top_clash (φ : Flags J) (c : J.extra.Call) (w w' : J.Inner' h) :
    (φ.top c w w').clash = φ.clash ∧ (φ.top c w w').salts = φ.salts := by
  unfold Flags.top
  repeat' first | exact ⟨rfl, rfl⟩ | split | dsimp only
end Clash
open Clash

theorem clashRare : ClashRare := fun Γ G J h α E n hn => by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n.batch.starts + n.batch.salts + (n.batch.hashes + n.batch.replies) := ⟨_, rfl⟩
  obtain ⟨h₁, -, -, -, h₂, h₃, -, -, h₄, -⟩ := hn
  have spent : E.Spent topCost N := spent_three (h₃.of_le fun c => by rcases c with _ | c; exacts [id, by cases c <;> exact id])
    (h₂.of_le fun c => by rcases c with _ | c; exacts [id, by cases c <;> exact id])
    ((h₁.or h₄).of_le fun c => by rcases c with (_ | _) | c; exacts [id, id, by cases c <;> exact id]) hN.ge
  have run := mean_budget (h := (watched J h).answer) (V := fun σ m => value N (σ.1.desk, σ.2) m)
    (fun σ => value_mono _) (fun c (σ : J.Inner' h × Flags J) m l => by
      show mean (LowerBounds.Exact.law (watch c σ)) _ ≤ _
      unfold watch
      rw [LowerBounds.Exact.law_map, law_serve]
      refine (mean_map _ _ _).le.trans ?_
      refine le_trans (mean_mono _ fun r _ => ?_)
        (mean_budget value_mono (low_step (N := N) _) (layers_spent c σ.1) l (σ.1.desk, σ.2))
      simp only [value, Clash.weight, (top_clash ..).1, (top_clash ..).2]
      exact le_rfl) spent le_rfl (first J h)
  refine le_trans (mean_mono _ fun r _ => ?_) (run.trans ?_)
  · unfold value
    split
    exacts [le_self_add, le_top]
  · have z : Clash.weight (first J h).1.desk (first J h).2 = 0 ∧ pend (first J h).1.desk.state = 0 := by
      have u : used (first J h).1.desk = ∅ := by
        ext g; rw [mem_used]; simp [Used, first, Inner'.start]
      have p : pend (first J h).1.desk.state = 0 := by simp [pend, first, Inner'.start]
      exact ⟨by rw [Clash.weight, u, p]; rfl, p⟩
    obtain ⟨K, hK⟩ : ∃ K, K = J.offers n + (n.batch.engine J.E).steps + (n.batch.engine J.E).salts := ⟨_, rfl⟩
    have q : N ≤ K := by
      rw [hN, hK]; simp only [offers, RobustTools.Extra.Counts.engine]; omega
    rw [← hK, value, if_pos (by rw [z.1]; omega), z.2, ind_neg (by exact id), zero_add, zero_add, chance, ← mul_div_assoc,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
    gcongr
    rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    exact_mod_cast (by nlinarith : N * (2 * N) ≤ 3 * K ^ 2)
end ExactSeeds.Robust.Join.Proof
