import ExactSeeds.SlotBatch.Witness.PlayedKeySignsAfter
/-! # The chance of a signature, against the chance of a key that is not odd -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Setup (Session)
open SeedEngine.Setting (real)
open Keygen (Gave fails)
open scoped ENNReal

namespace Signing
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H)
theorem chance_eq {α : Type} (B : S.Caller α) (φ : S.Test α) : keysChance H C B φ =
    (mean ((real S.X).law (B.serve (host call C (apart H C)) (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none))) fun r =>
      ind (φ r.1 r.2.1 fun kid => (r.2.2 kid).elim (.start _) (·.1.1))).toReal := by
  rw [keysChance, Env.Pr, ← mean_ind_true, Env.mean_law, Env.mean_law]
  exact congrArg _ (congrArg _ (funext fun e => (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => mean_pure ..))))
/-- If one test holds at a share `c` of another after each good first phase, it does so in the whole run but for the chance of a bad one. -/
theorem share_ge {α : Type} (B : S.Caller (S.Kid × (G.H → G.Wires))) (K : _ → S.Caller α) (φ ψ : S.Test α) {ε c : ℝ} (hε : 0 ≤ ε)
    (hc : 0 ≤ c ∧ c ≤ 1) (first : fails H C B ≤ .ofReal ε) (next : ∀ a m w e, Gave C a m w →
      let L := lawWith (Keygen.parties H C) (K a) ((m, w), e)
      .ofReal c * (mean L fun r => ind (ψ r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1))) ≤
        mean L fun r => ind (φ r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1))) :
    c * keysChance H C (B >>= K) ψ - ε ≤ keysChance H C (B >>= K) φ := by
  rw [chance_eq, chance_eq, sub_le_iff_le_add, ← ENNReal.toReal_ofReal hc.1, ← ENNReal.toReal_mul]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) hε (le_trans ?_ (add_le_add le_rfl first))
  rw [fails, mean_law, mean_law, mean_law, ← mean_add, ← mean_mul]
  refine mean_mono _ fun e _ => ?_
  refine (congrArg _ (mean_lawWith_seq ..)).trans_le (le_trans ?_ (congrArg (· + _) (mean_lawWith_seq ..)).ge)
  rw [← mean_add, ← mean_mul]
  refine mean_mono _ fun r _ => ?_
  by_cases g : Gave C r.1 r.2.1.1 r.2.1.2
  · exact (next _ _ _ _ g).trans le_self_add
  · exact (mul_le_one' (ENNReal.ofReal_le_one.2 hc.2) (mean_ind_le_one _ _)).trans (le_add_left (ind_pos g).ge)
variable {H C} {x : (A : Mat) → (S.J A).Session} {lead : G.H} {F : (A : Mat) → Follow (S.J A) C} {κ k}
theorem issues_after (out : lead ∉ C) {B} (first : fails H C B ≤ 1 / 2 ^ 68) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) {msg : Bytes} (tells : ∀ A, (x A).msg = msg)
    (same : ∀ j ∈ C, ∀ kid, κ kid = ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams))
    (rate : ∀ rid rho (s : Pair) t u y, size s.1 ≤ 4 → size s.2 ≤ 4 →
      ¬ Odd (S := S) H (rid, rho, image (S.K.expandA rho) s) msg → c ≤ gets H C x lead F rho s t u y) :
    c * keysChance H C (B >>= second C x lead F κ k) (fun a _ _ => ¬ Odd H a.1 msg) - 1 / 2 ^ 60 ≤
      keysChance H C (B >>= second C x lead F κ k) fun a m st => a.2.1 = msg ∧ Issued H C a m st := by
  have first' := first.trans_eq small_eq
  refine le_trans (sub_le_sub_left (by norm_num) _) (share_ge H C B _ _ _ (by positivity) hc first' fun a m w e g => ?_)
  have bad := issued_often (k := k) g ⟨lead, out⟩ tells same rate e
  intro L
  by_cases odd : Odd H a.1 msg
  · refine le_of_eq_of_le ?_ zero_le
    rw [show (mean L fun r => ind ¬ Odd H r.1.1 msg) = 0 from (mean_lawWith_map ..).trans (by simp [ind, odd]), mul_zero]
  have same : (mean L fun r => ind (Answered H C msg r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1))) =
      mean L fun r => ind (r.1.2.1 = msg ∧ Issued H C r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)) :=
    (mean_lawWith_map ..).trans ((congrArg _ (funext fun r => by simp only [Suite.Answered, odd, and_false, or_false])).trans (mean_lawWith_map ..).symm)
  have sum := mean_ind_add_not L fun r => Answered H C msg r.1 r.2.1.1 fun kid => (r.2.1.2 kid).elim (.start _) (·.1.1)
  refine (mul_le_of_le_one_right' (mean_ind_le_one _ _)).trans (same ▸ ?_)
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (le_trans ?_ (sum.ge.trans (add_le_add le_rfl bad)))
  rw [← ENNReal.ofReal_add hc.1 (sub_nonneg.2 hc.2)]
  norm_num
end Signing
end ExactSeeds.SlotBatch.Joined.Witness
