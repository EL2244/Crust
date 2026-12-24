import MoulinUnaided.Statement.ReleasedWire
import MoulinUnaided.Statement.ReleasedJoined
/-! # What the note of release and the goal read, and where the bounds for late approval end -/
noncomputable section
namespace MoulinUnaided.Witness.Late
open Common Common.Threshold Moulin Classical
set_option exponentiation.threshold 1024

/-- **The note reads no reply.** It is the same for each reply `σ` to round 3, and for all replies `v` and `W` that the run holds. So
round 4 counts also after false replies, and also if the hidden test rejects. -/
def Unread : Prop := ∀ n sid a msg p (m : Machine) σ σ' v v' W W',
  Released.releases n (.inr (.sum σ)) (m.set n (Run.online sid a msg (some p) [.v v, .W W])) =
    Released.releases n (.inr (.sum σ')) (m.set n (Run.online sid a msg (some p) [.v v', .W W']))
/-- **The cap on steps.** An attempt and a batch each cost an honest signer four steps, and an honest coordinator takes two for an attempt.
So `2^60` attempts and `2^61` batches of 128 signers fit in `2^72` steps. With `2^55` batches they fit in `2^70`. Control: at four honest signers
they do not fit in `2^64`. -/
def StepsFit : Prop := (4 * 128 + 2) * 2 ^ 60 + 4 * 128 * 2 ^ 61 ≤ 2 ^ 72 ∧ (4 * 128 + 2) * 2 ^ 60 + 4 * 128 * 2 ^ 55 ≤ 2 ^ 70 ∧
  2 ^ 64 < 4 * 4 * 2 ^ 60 + 4 * 4 * 2 ^ 55
/-- **The premises admit sizes at which the bounds say nothing.** On real messages the added terms pass 1 at `2^242` moves, and on the
engine the soundness error passes 1 at `2^131` runs. -/
def Passes : Prop := (2790 * 2 ^ 242 ≤ 2 ^ 256 ∧ ∀ Q : Caps, 1 ≤ Q.extra 0 (5 * 2 ^ 242)) ∧ 1 ≤ Engine.soundnessError (2 ^ 131)
/-- **The log names all that decides the goal.** A key is protected if the holdings that commands in the log name are fit where the key
reaches them. Under a protected key, a request and a commitment hash that excuse a message stand in the log. -/
def InLog : Prop := ∀ (S : Scheme τ IdealSigner.Oracle IdealSigner.Oracle.Answer) Q (w : Log S) h₀, let M := capped S Q
  let Named (h : Holding τ) := h = h₀ ∨ ∃ i n old aux, w.Started i n (.reshare old h.com aux) ∧ old.key = h.key
  (M.Protects w true h₀ ↔ w.Born h₀ ∧ ∀ h, Named h → M.Reach w true h₀ h → M.Fit w h) ∧
  (M.Protects w true h₀ → ∀ h y r, M.Line w true h₀ h → M.Enough w h (w.Released y · r) →
    Named h ∧ ∃ i n, w.Started i n (.sign r) ∧ w.Noted i n (.release y))

theorem inLog : InLog := fun S Q w h₀ => by
  intro M Named
  have one {h P} (f : M.Fit w h) (e : M.Enough w h P) : ∃ c, P c := by
    by_contra no
    refine absurd (e.trans (Finset.card_le_card fun c hc => ?_)) (not_le.2 f.1)
    exact Finset.mem_filter.2 ((Finset.mem_filter.1 hc).imp_right (·.resolve_left fun p => no ⟨c, p⟩))
  have named {h new} (f : M.Fit w h) (a : M.Agreed w true h new) : Named ⟨h.key, new⟩ :=
    let ⟨aux, e⟩ := a; let ⟨_, i, _, n, s⟩ := one f e; .inr ⟨i, n, h, aux, s, rfl⟩
  have reach {h} (l : M.Line w true h₀ h) : M.Reach w true h₀ h := by
    induction l with
    | first => exact .first
    | next _ a _ _ ih => exact .next ih a
  refine ⟨⟨fun p => ⟨p.1, fun h _ => p.2 h⟩, fun p => ⟨p.1, fun h r => ?_⟩⟩, fun p h y r l e => ⟨?_, ?_⟩⟩
  · induction r with
    | first => exact p.2 _ (.inl rfl) .first
    | next r a ih => exact p.2 _ (named ih a) (.next r a)
  · cases l with
    | first => exact .inl rfl
    | next l a _ _ => exact named (p.2 _ (reach l)) a
  · obtain ⟨_, i, _, n, s⟩ := one (p.2 h (reach l)) e; exact ⟨i, n, s⟩
theorem unread : Unread := fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Released.releases, Machine.set]
theorem stepsFit : StepsFit := by unfold StepsFit; norm_num
theorem passes : Passes := by
  refine ⟨⟨by norm_num, fun Q => le_add_of_le_of_nonneg ?_ (by unfold Caps.checks; positivity)⟩, ?_⟩
  · unfold hashed; norm_num
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have : (2 : ℝ) ^ (-131 : ℝ) ≤ 2 ^ (-130.7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
    rw [show (-131 : ℝ) = (-131 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
end MoulinUnaided.Witness.Late
