import ExactSeeds.SlotBatch.Witness.JoinSession
import ExactSeeds.SlotBatch.Witness.JoinSignsCounts
import ExactSeeds.SlotBatch.Proof.Joined.SignsRate
import ExactSeeds.SlotBatch.Proof.Joined.Size
/-! # A signature comes out among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined Setup
open SlotRuns (Engine Wire)
open Prep.Design (program)
open ExactSeeds.Proof (digest_fixedHash)
open Further (Regular)
open scoped BigOperators ENNReal

variable (κ : Eight) (lever brief : Bool) (A : Mat) (msg : Bytes)
theorem levels_le (one : Bool) : (engine κ lever brief).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]
theorem calls_le : calls (session κ lever brief A msg) 4 ≤ 2 ^ 64 := by
  have := Full.last_eq κ A lever false 0 0
  change ((program (Full.order κ A lever false 0 0)).last + 16 + 36 * (4 + 7)) * (25 + 1) ≤ _
  omega
theorem runs_node : (engine κ lever brief).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((engine κ lever brief).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (engine_sized κ lever brief).short, show (engine κ lever brief).deep = 4 from rfl]
  norm_num
/-- At counts up to `2⁶⁴`, the loss of the session is under `2⁻⁸⁵` with short verdicts, and under `2⁻¹¹⁹` with whole ones. -/
theorem loss_lt {m : ℕ} (hm : m ≤ 2 ^ 64) : (session κ lever brief A msg).loss (flat m) 36 (Engine.least brief) < 2 * machinery brief := by
  have cap : (flat m).Capped (setup κ lever brief A) brief := by
    refine ⟨(Full.bound_small κ A lever _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
      simp only [flat, Counts.runs, Engine.Counts.calls] <;> omega
  have h₁ := Joined.Proof.size _ _ _ 256 _ brief (Full.setting_paired κ A) (Full.rings κ A lever) Subset.rfl (engine_sized ..) cap
  have h₂ : 0 ≤ (engine κ lever brief).bound (flat m).runs (Engine.least brief) := by
    unfold Engine.bound Engine.perCall
    positivity
  have h₃ : (program (Full.order κ A lever false 0 0)).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Full.node_le κ A lever false 0)).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node κ lever brief) (Nat.cast_nonneg (α := ℝ) 36)
  have h₅ : machinery brief + 1 / 2 ^ 240 + (36 : ℕ) * (1 / 2 ^ 240) < 2 * machinery brief := by cases brief <;> norm_num [machinery]
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅
/-- No holder is corrupt. -/
def nobody : Eight := ⟨∅, ⟨Iio 8, by decide⟩, empty_subset _⟩
/-- **The premises of the claims on honest runs can be met,** among 25 honest holders on nine slots, with and without lever (b), with whole and
with short verdicts, for each hash, matrix, key and message. The loss is then under twice the figure for the machinery, and all 36
attempts give output but for a chance of `90 · 2⁻⁷⁰`. -/
theorem signs_met (H : Bytes → Out) (pk : Online.Key) : ∃ (G : Engine (profile lever)) (J : Setup (profile lever) G) (x : J.Session)
    (n : Counts), RunsMet G ∅ lever brief ∧ J.Met pk.1.2 ∅ lever brief ∧ x.Fits ∅ 36 ∧ x.msg = msg ∧ Keeps (x.sign H pk) n ∧
      x.loss n 36 (Engine.least brief) < 2 * machinery brief ∧ short x.y 36 ≤ 90 / 2 ^ 70 :=
  ⟨_, _, session nobody lever brief pk.1.2 msg, _, runs_met .., setup_met .., session_fits .., rfl,
    sign_keeps H pk _ (levels_le _ _ _), loss_lt _ _ _ _ _ (calls_le ..), short_le ..⟩

/-- Some matrix meets the premise on its terms. -/
theorem exists_regular : ∃ A, Regular ((8 + 1) * 1023) A := by
  by_contra n
  have := usual 8 (by norm_num)
  rw [expect_congr rfl fun A _ => if_neg fun k => n ⟨A, k⟩, expect_const univ_nonempty] at this
  norm_num at this
/-- At such a matrix and a key with `s₁ = 0`, the chance of a stock pass less all terms is at least 0.176. -/
theorem rate_ge {A : Mat} (r : Regular ((8 + 1) * 1023) A) (H : Bytes → Out) (mu : Bytes) {s₂ : Vec 6 ℤ} (k : size s₂ ≤ 4)
    {x y : ℝ} (hx : x ≤ 1 / 2 ^ 30) (hy : y ≤ 1 / 2 ^ 30) :
    0.176 ≤ Further.chance H A (0, s₂) mu - (0.195356 * design.delta + ExactSeeds.wide ((8 + 1) * 1023 : ℕ) A) - x - y := by
  have p := (often H A (0, s₂) mu (by simp [size]) k).2
  rw [ExactSeeds.Witness.calm_no_first H A _ k] at p
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.176 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 1 / 2 ^ 30 + 1 / 2 ^ 30) : ℝ) ≤ 0.177 := by norm_num
  rw [Regular] at r
  linarith
theorem canSign : CanSign := fun lever brief => by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨profile lever, engine nobody lever brief, A, setup nobody lever brief A, wide lever, runs_met .., setup_met .., fun msg =>
    ⟨session nobody lever brief A msg, rfl, session_fits .., ?_⟩⟩
  rintro H rho ⟨_, s₂⟩ rfl k
  have rate := Joined.Proof.releases H _ _ _ ∅ (rho, A) (0, s₂) (session nobody lever brief A msg) 36 _ _ _ (setup_fits ..)
    (engine_fits ..) (session_fits ..) (by simp [size]) k (sign_keeps H _ _ (levels_le _ _ _)) (digest_fixedHash ..)
  exact (rate_ge r H _ k ((short_le ..).trans (by norm_num))
    ((loss_lt _ _ _ _ _ (calls_le ..)).le.trans (by cases brief <;> norm_num [machinery]))).trans rate
/-- **Limit: a session among all holders has no corrupt one.** -/
theorem session_empty {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (all : Γ.M = Γ.N) (x : J.Session) (C : Finset G.H) (k : ℕ)
    (h : x.Fits C k) : C = ∅ := by
  have a : J.preparers x.y = univ := eq_univ_of_card _ (by rw [h.sets.1, Fintype.card_fin, all])
  exact eq_empty_of_forall_notMem fun j hj => disjoint_left.1 (a ▸ h.honest) (mem_univ j) hj
end ExactSeeds.SlotBatch.Witness.Join
