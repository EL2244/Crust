import ExactSeeds.Joined.Witness.SetupSigns
import ExactSeeds.Joined.Statement.Turns
import ExactSeeds.Proof.GatedTurns
/-! # The rate of signatures in runs on a part of the batch -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Completes (gated onePass GatedRate fails rate)
open ExactSeeds.Proof.Gated (mean_firstSome mem_firstSome)
open ExactSeeds.Proof (muOf pass_accepted)
open ExactSeeds.Proof.Loop (expected_eq law_sample_seq law_pure law_bind pass_pure)
open LowerBounds.Exact (law fixedHash)
open Further (Regular)

/-- A signature of the loop is that of a stock pass. -/
theorem gated_stock {H : Bytes → Out} {σ : Slots} {A : Mat} {s : Pair} {mu : Bytes} {z : Sig} :
    ∀ m g, some z ∈ (law (gated (fixedHash H) σ A s mu m g)).support → ∃ y, pass (fixedHash H) A s mu y = pure (some z)
  | 0, _, h | _ + 1, 0, h => by
    rw [gated, law_pure] at h
    · cases (PMF.mem_support_pure_iff _ _).1 h
    · simp
  | m + 1, g + 1, h => by
    rw [gated, law_sample_seq, PMF.mem_support_bind_iff] at h
    obtain ⟨y, -, h⟩ := h
    simp only [ExactSeeds.Proof.challengeOf_fixed, pure_bind] at h
    split_ifs at h
    · obtain ⟨o, e⟩ := pass_pure H A s mu y
      rw [e, pure_bind] at h
      cases o with
      | none => exact gated_stock m g h
      | some w =>
        rw [Option.elim_some, law_pure] at h
        exact ⟨y, e.trans (congrArg _ ((PMF.mem_support_pure_iff _ _).1 h).symm)⟩
    · exact gated_stock m (g + 1) h

variable {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {σ : Slots} {msg : Bytes}
  {m g t : ℕ} {p b ε : ℝ} {o : PMF Completes.Outcome}
/-- Each signature of the loops is delivered. -/
theorem loops_le (h2 : size s.2 ≤ 4) : mean (law (firstSome (gated (fixedHash H) σ a.2 s (muOf H (.of a (image a.2 s)) msg) m g) t))
      (fun w => ind (w ≠ none)) ≤
    mean (Completes.expected H a s msg fun mu => firstSome (gated (fixedHash H) σ a.2 s mu m g) t) fun w => ind (Delivered H a s msg w) := by
  rw [expected_eq, mean_map]
  refine mean_mono _ fun w hw => ind_mono fun some' => ?_
  obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 some'
  obtain ⟨y, e⟩ := gated_stock m g (mem_firstSome t hw)
  exact ⟨z, rfl, ⟨z, rfl, rfl⟩, rfl, pass_accepted H a h2 _ e⟩
theorem firstSome_one {α : Type} (P : ExactSeeds.Proof.Loop.Closed (Option α)) : law (firstSome P 1) = law P := ext_mean fun φ => by
  rw [mean_firstSome]
  exact congrArg _ (funext fun w => by cases w; exacts [by rw [firstSome_zero, law_pure, Option.elim_none, mean_pure], rfl])
/-- An outcome near that of the loops holds the message as signed. -/
theorem turns_signed {P : Bytes → ExactSeeds.Proof.Loop.Closed (Option Sig)} (near : statDist o (Completes.expected H a s msg P) ≤ ε) :
    1 - ε ≤ (o.toOuterMeasure {w | msg ∈ w.2.2}).toReal := by
  rw [statDist_comm] at near
  refine sub_le_iff_le_add.2 (le_trans (le_of_eq ?_) ((event_le_add_statDist _ _ {w | msg ∈ w.2.2}).trans (add_le_add le_rfl near)))
  rw [← mean_ind, expected_eq, mean_map]
  simp [ind, mean_const]
variable (gr : GatedRate) (B : ℕ) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (p0 : 0 ≤ p)
  (hp : p ≤ onePass H σ B a.2 s (muOf H (.of a (image a.2 s)) msg)) (hb : 0.195356 + wide B a.2 ≤ b) (b1 : b ≤ 1)
include gr h1 h2 p0 hp hb b1
/-- An outcome near that of the loops delivers at their rate, less the distance. -/
theorem turns_rate (near : statDist o (Completes.expected H a s msg fun mu => firstSome (gated (fixedHash H) σ a.2 s mu m g) t) ≤ ε) :
    1 - fails p b m g ^ t - ε ≤ (o.toOuterMeasure {w | Delivered H a s msg w}).toReal := by
  rw [statDist_comm] at near
  refine sub_le_iff_le_add.2 ((gr H σ B a.2 s _ m g t p b h1 h2 p0 hp hb b1).trans (le_trans ?_
    ((event_le_add_statDist _ _ {w | Delivered H a s msg w}).trans (add_le_add le_rfl near))))
  rw [← mean_ind, ← mean_ind]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (loops_le h2)
/-- The same for one run, whose attempts may give no output. -/
theorem part_rate (x : J.Session) (e : σ = Γ.σ ∧ msg = x.msg) (near : statDist o (x.looped H m g a s) ≤ ε) :
    1 - fails p b m g - short x.y m - ε ≤ (o.toOuterMeasure {w | Delivered H a s x.msg w}).toReal := by
  obtain ⟨rfl, rfl⟩ := e
  rw [statDist_comm] at near
  have gap := (event_le_add_statDist _ _ {w | Delivered H a s x.msg w}).trans (add_le_add le_rfl near)
  have one := gr H Γ.σ B a.2 s _ m g 1 p b h1 h2 p0 hp hb b1
  rw [pow_one] at one
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 (one.trans ?_)) gap)
  rw [short, ← ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) ?_
  rw [← mean_ind, ← mean_ind, ← mean_ind, Session.looped, show ∀ (p : PMF Batch.Opened) (f : Batch.Opened → PMF Completes.Outcome),
    p >>= f = p.bind f from fun _ _ => rfl, mean_bind, ← mean_add, ← mean_const (Batch.openings J.D.batch x.y.r) (mean (law _) _)]
  refine mean_mono _ fun w _ => ?_
  by_cases all : ∀ i < m, w.Gives J.D.batch 0 x.y.r .low i
  · refine le_trans ?_ le_self_add
    rw [if_pos all]
    refine (loops_le h2).trans_eq ?_
    rw [expected_eq, expected_eq, firstSome_one]
  · exact (mean_ind_le_one _ _).trans (le_add_left (ind_pos all).ge)
omit gr h1 h2 p0 hp hb b1

/-! ## Numbers -/

theorem fails_nonneg (h : p ≤ b ∧ b ≤ 1) : ∀ m g, 0 ≤ fails p b m g
  | 0, _ | _ + 1, 0 => by rw [fails]; exacts [zero_le_one, by simp]
  | m + 1, g + 1 => add_nonneg (mul_nonneg (sub_nonneg.2 h.1) (fails_nonneg h m g))
      (mul_nonneg (sub_nonneg.2 h.2) (fails_nonneg h m (g + 1)))
/-- At a matrix that meets the premise, one attempt signs with chance near 0.177 times the share of calm challenges. -/
theorem onePass_ge {A : Mat} (r : Regular ((4 + 1) * 1023) A) (H : Bytes → Out) (mu : Bytes) {s : Pair} (h₁ : size s.1 ≤ 4)
    (h₂ : size s.2 ≤ 4) : 0.177 * Further.calm H (image A s) mu - 1 / 2 ^ 60 ≤ onePass H design ((4 + 1) * 1023) A s mu := by
  have p := (often H A s mu h₁ h₂).2
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 : ℝ) ≤ 1 / 2 ^ 60 := by norm_num
  rw [Regular] at r
  unfold onePass
  linarith
variable {A : Mat} (r : Regular ((4 + 1) * 1023) A) (H : Bytes → Out) (mu : Bytes)
include r
theorem gate_le : 0.195356 + wide ((4 + 1) * 1023) A ≤ 0.196 := by
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.195356 + 1 / 2 ^ 80 : ℝ) ≤ 0.196 := by norm_num
  rw [Regular] at r
  linarith
theorem pass_zero {s₂ : Vec 6 ℤ} (k : size s₂ ≤ 4) : 0.176 ≤ onePass H design ((4 + 1) * 1023) A (0, s₂) mu := by
  have p := onePass_ge r H mu (s := (0, s₂)) (by simp [size]) k
  rw [ExactSeeds.Witness.calm_no_first H A _ k] at p
  exact le_trans (by norm_num) p
theorem pass_calm {s : Pair} (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (c : 3 / 4 ≤ Further.calm H (image A s) mu) :
    0.132 ≤ onePass H design ((4 + 1) * 1023) A s mu := by
  have p := onePass_ge r H mu h₁ h₂
  have e : (0.132 : ℝ) ≤ 0.177 * (3 / 4) - 1 / 2 ^ 60 := by norm_num
  linarith
end ExactSeeds.Joined.Witness
