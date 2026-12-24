import LateApproval.Proof.Hide.Tidy
import LateApproval.Proof.Figures

/-! # The hidden bits, given the record -/
noncomputable section
namespace LateApproval.Hide
open Common Common.KeyOnly Finset Function Classical MoulinTables MoulinTables.Chain
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal

theorem mean_coin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (φ : Bool → ℝ≥0∞) :
    mean (biased (.ofReal x)) φ = .ofReal x * φ true + .ofReal (1 - x) * φ false := by
  rw [mean_biased, min_eq_left (ENNReal.ofReal_le_one.2 h1), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
theorem coin_false {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : biased (.ofReal x) false = .ofReal (1 - x) := by
  rw [← mean_ind_eq, mean_coin h0 h1]; simp
/-- A coin with the chance `min rate M` is a bit with the chance `M` and then a coin with the chance `rate / M`. After a refusal the bit is 0 with a chance of
`1 - M` or more. -/
theorem split_coin {M : ℝ} (h0 : 0 < M) (h1 : M < 1) (rate : ℝ) : ∃ β : PMF Bool, .ofReal (1 - M) ≤ β false ∧ ∀ A T : Bool → ℝ≥0∞,
    mean (biased (.ofReal (min rate M))) (fun b => if b then A true else mean β T) =
      mean (biased (.ofReal M)) fun b => mean (biased (.ofReal (if b then rate / M else 0))) fun b' => if b' then A b else T b := by
  obtain ⟨ρ, r0, r1, e₁, e₂⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ENNReal.ofReal (min rate M) = .ofReal (M * ρ) ∧
      ∀ φ, mean (biased (.ofReal (rate / M))) φ = mean (biased (.ofReal ρ)) φ := by
    rcases le_total rate 0 with a | a
    · exact ⟨0, le_rfl, zero_le_one, by simp [a], fun φ => by rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg a h0.le), ENNReal.ofReal_zero]⟩
    rcases le_total rate M with b | b
    · exact ⟨rate / M, by positivity, (div_le_one h0).2 b, by rw [min_eq_left b, mul_div_cancel₀ _ h0.ne'], fun _ => rfl⟩
    · exact ⟨1, zero_le_one, le_rfl, by rw [min_eq_right b, mul_one], fun φ => by
        rw [mean_biased, mean_biased, min_eq_right (ENNReal.one_le_ofReal.2 ((one_le_div h0).2 b)), ENNReal.ofReal_one, min_self]⟩
  have m : M * ρ ≤ M := mul_le_of_le_one_right h0.le r1
  have d : 0 < 1 - M * ρ := by linarith
  have q0 : 0 ≤ M * (1 - ρ) / (1 - M * ρ) := div_nonneg (mul_nonneg h0.le (by linarith)) d.le
  have q1 : M * (1 - ρ) / (1 - M * ρ) ≤ M := by rw [div_le_iff₀ d]; exact mul_le_mul_of_nonneg_left (by nlinarith) h0.le
  refine ⟨biased (.ofReal (M * (1 - ρ) / (1 - M * ρ))), ?_, fun A T => ?_⟩
  · rw [coin_false q0 (by linarith)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [e₁, mean_coin (by positivity) (by linarith), mean_coin h0.le h1.le, mean_coin q0 (by linarith)]
    have z (φ) : mean (biased (.ofReal 0)) φ = φ false := by simp [mean_biased]
    simp only [if_true, Bool.false_eq_true, if_false, e₂, mean_coin r0 r1, z, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul d.le, ← ENNReal.ofReal_mul h0.le,
      add_assoc]
    have a : (1 - M * ρ) * (M * (1 - ρ) / (1 - M * ρ)) = M * (1 - ρ) := by field_simp
    have b : (1 - M * ρ) * (1 - M * (1 - ρ) / (1 - M * ρ)) = 1 - M := by rw [mul_sub, a]; ring
    rw [a, b]

variable {F : Form} {p : Profile} {s s' : Seen F p} {L : Log} {ν : PMF (Name → Bool)}
/-- The record with the bits `fl` in the covers. -/
def lift (s : Seen F p) (fl : Name → Bool) : Seen (flagged F) p where
  keyed := s.keyed
  covers a := (s.covers a).map (·, fl a)
  faces := s.faces
  coins := s.coins
  commits := s.commits
  tries := s.tries
  calls := s.calls
  lists := s.lists
  home := s.home
  masks := s.masks
  shifts := s.shifts
/-- The record and the log with the bits `fl`. -/
def both (u : Seen F p × Log) (fl : Name → Bool) : Seen (flagged F) p × Log :=
  (lift u.1 fl, { u.2 with may := fun a => (u.1.covers a).isSome && fl a })
theorem allows_lift {N : Counts} {x : Use F p} (h : s.Allows N x) (fl) : (lift s fl).Allows N (up x) := by
  refine ⟨?_, h.2⟩
  have h := h.1
  cases x with
  | nonce a v => exact Option.map_eq_none_iff.2 h
  | commit a v => exact ⟨fun z => h.1 (Option.map_eq_none_iff.1 z), h.2⟩
  | _ => exact h
theorem cover_lift {a} (h : s.covers a ≠ none) (fl) : (lift s fl).cover a = (s.cover a, fl a) := by
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Seen.cover, lift, e, Option.map_some, Option.getD_some]
theorem both_nonce {a} (h : s.covers a = none) (v) (r : F.Cover) (b fl) :
    ((lift s fl).note (.nonce a v) (r, b), (both (s, L) fl).2.note (F := flagged F) (p := p) Prod.snd (.nonce a v) ((r, b), [])) =
      both (s.note (.nonce a v) r, L.note (F := F) (p := p) (fun _ => false) (.nonce a v) (r, [])) (update fl a b) := by
  simp only [both, lift, Seen.note, Seen.after, Log.note, h, Prod.mk.injEq, Seen.mk.injEq, Log.mk.injEq, true_and, and_true]
  constructor <;> funext a' <;> by_cases z : a' = a <;> simp [z]

/-- The bit of an attempt with no verdict is fresh, and that of an attempt with no pass is 0 with a chance of `1 - p̄₀` or more. -/
structure Laws (s : Seen F p) (ν : PMF (Name → Bool)) : Prop where
  fresh : ∀ a, s.covers a ≠ none → ¬ Tested s a → redraw a (biased (.ofReal (most F.row))) ν = ν
  low : ∀ a, s.covers a ≠ none → ¬ Won s a → ∃ β : PMF Bool, .ofReal (1 - most F.row) ≤ β false ∧ redraw a β ν = ν
theorem Laws.same (h : Laws s ν) (g : Grows s s') (e : s'.covers = s.covers) : Laws s' ν :=
  ⟨fun a c t => h.fresh a (e ▸ c) fun y => t (g.tested y), fun a c t => h.low a (e ▸ c) fun y => t (g.won y)⟩
theorem Laws.next (h : Laws s ν) (g : Grows s s') (a : Name) (β : PMF Bool) (e : ∀ b, b ≠ a → s'.covers b = s.covers b)
    (fresh : ¬ Tested s' a → β = biased (.ofReal (most F.row))) (low : ¬ Won s' a → .ofReal (1 - most F.row) ≤ β false) : Laws s' (redraw a β ν) := by
  refine ⟨fun b c t => ?_, fun b c t => ?_⟩ <;> by_cases z : b = a
  · subst z; rw [redraw_redraw, fresh t]
  · rw [redraw_comm z, h.fresh b (e b z ▸ c) fun y => t (g.tested y)]
  · subst z; exact ⟨β, low t, redraw_redraw ..⟩
  · obtain ⟨β', l, r⟩ := h.low b (e b z ▸ c) fun y => t (g.won y)
    exact ⟨β', l, by rw [redraw_comm z, r]⟩
/-- A state of the game with no bits stands for the states with the bits `fl ∼ ν`. -/
def Fits (u : Seen F p × Log) (μ : PMF (Seen (flagged F) p × Log)) : Prop := Tidy u.1 u.2 ∧ ∃ ν, μ = ν.map (both u) ∧ Laws u.1 ν
theorem mean_redrawn (a : Name) (β : PMF Bool) (u : Seen F p × Log) (G : Seen (flagged F) p × Log → ℝ≥0∞) :
    mean ((redraw a β ν).map (both u)) G = mean ν fun fl => mean β fun b => G (both u (update fl a b)) := by
  simp only [MoulinCores.redraw, Common.mean_map, mean_bind]
  congr!

end LateApproval.Hide
