import Block.Proof.Core.Local
/-! # The call `coin` -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ}

/-- The state after the coin `k` is drawn. -/
def Joint.tossed (J : Joint) (sid : ℕ) (k : kit.Pub) : Joint :=
  ⟨J.p.toss sid k, J.n, J.s, { J.box with drawn := J.box.drawn ++ [(sid, k)] }⟩
theorem real_coin {p : Public} (h : p.Tosses Q sid) (u : Secrets) :
    real O Q (.coin sid) (p, u) = (unif kit.Pub).map fun k => (some k, p.toss sid k, u) := by
  simp only [real, answer, if_pos h, fix_map, fix_sample]
theorem real_coin_no {p : Public} (h : ¬ p.Tosses Q sid) (u : Secrets) : real O Q (.coin sid) (p, u) = PMF.pure (none, p, u) := by
  simp only [real, answer, if_neg h]; rfl
theorem both_coin_no (h : ¬ J.p.Tosses Q sid) : both O Q (.coin sid) J = PMF.pure (none, J) := by
  simp only [both_eq, simulate, if_neg h]; exact PMF.pure_map ..
theorem both_coin (F : J.Facts O Q) (h : J.p.Tosses Q sid) :
    both O Q (.coin sid) J = (unif kit.Pub).map fun k => (some k, J.tossed sid k) := by
  have d : J.box.Draws Q.signer sid := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.1
    exact ⟨by rw [F.key k hk]; rfl, by rw [F.coins]; exact h.2.1, by rw [F.coins]; exact h.2.2⟩
  have e : srv O Q J.s (call (MoulinTracked.Signer.Call.draw sid)) J.box =
      (unif kit.Pub).map fun k => (some k, { J.box with drawn := J.box.drawn ++ [(sid, k)] }) := by
    rw [srv_call]
    simp only [MoulinTracked.Signer.answer, if_pos d, fix_bind, fix_sample]; rfl
  rw [both_eq]
  simp only [simulate, if_pos h]
  rw [srv_bind, e, PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun k => PMF.pure_map ..)
theorem Joint.Facts.tossed (F : J.Facts O Q) (k : kit.Pub) : (J.tossed sid k).Facts O Q :=
  { F with coins := congrArg (· ++ [(sid, k)]) F.coins }

theorem step_coin : Step (.coin sid) := fun O Q => by
  refine ⟨fun J F ν G fair => ?_, fun J F r m => ?_, fun p u u' a G fair => ?_⟩
  · by_cases h : J.p.Tosses Q sid
    · rw [both_coin F h, mean_map]
      simp only [real_coin h, mean_map]
      rw [mean_comm]
      exact le_trans (mean_mono _ fun k _ => le_after O fair ν sid (some k, J.tossed sid k)) le_self_add
    · exact couples_of_refused O Q J ν fair none (real_coin_no h) (both_coin_no h)
  · rw [show cost Q J.p (.coin sid) = 0 from rfl, add_zero]
    by_cases h : J.p.Tosses Q sid
    · rw [both_coin F h] at m
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      exact ⟨F.tossed k, le_rfl⟩
    · rw [both_coin_no h] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨F, le_rfl⟩
  · by_cases h : p.Tosses Q sid
    · rw [real_coin h, real_coin h, mean_map, mean_map]
      exact congrArg _ (funext fun k => fair.agree _ _ _ _ ⟨a.s, a.keying, a.batch, a.wide⟩)
    · rw [real_coin_no h, real_coin_no h, mean_pure, mean_pure]; exact fair.agree _ _ _ _ a
end Block.Core
