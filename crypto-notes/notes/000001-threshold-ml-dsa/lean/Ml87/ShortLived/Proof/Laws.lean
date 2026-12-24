import Ml87.ShortLived.Proof.Plan
import Ml87.ShortLived.Proof.Defer
-- A copy of `ShortLived.Proof.Laws` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Exact Gaussians in place of the sampler's distributions

The game draws one share and at most one nonce for each slot, so the factor `1 + eS` is paid at most `cap + 1` times. -/
noncomputable section
namespace ShortLived.Plan
open Common Classical Finset Function Steps
open scoped ENNReal
variable {S : Signer} {W : Widths}

/-- The signer with other distributions of its share and its nonces. -/
abbrev resampled (S : Signer) (share nonce : PMF Pair) : Signer := ⟨share, nonce, S.B, S.cap, S.X, S.Off, S.form, S.point⟩
variable {share nonce : PMF Pair}
/-- The same state, read as a state of that signer. -/
abbrev restate (share nonce : PMF Pair) (g : Setting S) : Setting (resampled S share nonce) :=
  ⟨⟨g.st.s, g.st.t, g.st.r, g.st.sessions⟩, g.table⟩
/-- The slots that are still free. -/
def freeSlots (g : Setting S) : ℕ := #{k ∈ range S.cap | g.st.sessions k = none}
theorem freeSlots_fill {k : ℕ} {g g' : Setting S} (hk : k < S.cap) (h : g.st.sessions k = none) {e : Session}
    (h' : g'.st.sessions = update g.st.sessions k (some e)) : freeSlots g = 1 + freeSlots g' := by
  have : ({i ∈ range S.cap | g'.st.sessions i = none} : Finset ℕ) = ({i ∈ range S.cap | g.st.sessions i = none} : Finset ℕ).erase k := by
    ext i; by_cases c : i = k
    · subst c; simp [h']
    · simp [h', c]
  unfold freeSlots
  rw [this, add_comm, card_erase_add_one (by simp [hk, h])]

theorem below_step {κ : ℝ≥0∞} (hn : RatioLe κ S.nonce nonce) (a : Rho × Mat) (x : Move S.X S.Off)
    (g : Setting S) (F : x.Reply × Setting S → Prg Prop) (F' : x.Reply × Setting (resampled S share nonce) → Prg Prop)
    (c : ∀ r g', Below (κ ^ freeSlots g') (F (r, g')) (F' (r, restate share nonce g'))) :
    Below (κ ^ freeSlots g) (setStep S a x g >>= F) (setStep (resampled S share nonce) a x (restate share nonce g) >>= F') := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  cases x with
  | hash x =>
    simp only [setStep, bind_map_left]
    exact Below.right _ fun o => c o _
  | key r' o => cases t <;> exact c _ _
  | answer k =>
    rcases h : ss k with _ | e
    · simp only [setStep, step, h]; exact c _ _
    · simp only [setStep, step, h]
      by_cases l : ∀ j, load ss k j ≤ S.B * 2 ^ 32
      · rw [if_pos l, if_pos l]; exact c _ _
      · rw [if_neg l, if_neg l]; exact c _ _
  | «open» k msg rg o =>
    rcases t with _ | t
    · exact c _ _
    rcases h : ss k with _ | e
    swap
    · simp only [setStep, restate, h]; exact c _ _
    simp only [setStep, restate, h]
    by_cases l : k < S.cap
    swap
    · rw [if_neg l, if_neg l]; exact c _ _
    rw [if_pos l, if_pos l]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [freeSlots_fill (g' := ⟨⟨s, some t, r, update ss k (some ⟨[], 0, 0, 0⟩)⟩, tb⟩) l h rfl, pow_add, pow_one]
    refine Below.sample hn fun y => ?_
    refine Below.right _ fun mu => ?_
    refine Below.right _ fun out => ?_
    refine Below.right _ fun z => ?_
    refine (congrArg (fun m => Below (κ ^ m) _ _) ?_).mp (c _ _)
    exact Nat.add_left_cancel ((freeSlots_fill (g := ⟨⟨s, some t, r, ss⟩, tb⟩) l h rfl).symm.trans
      (freeSlots_fill (g := ⟨⟨s, some t, r, ss⟩, tb⟩) l h rfl))

theorem laws_step : Laws := fun S W eS μ fit 𝒜 => by
  have h0 : 0 ≤ 1 + eS := by linarith [fit.widths.1]
  refine pr_of_below (pow_nonneg h0 _) ?_
  rw [ENNReal.ofReal_pow h0, pow_succ']
  refine Below.right _ fun a => Below.sample fit.share fun s => ?_
  have := below_serve (κ := .ofReal (1 + eS)) (restate (gauss₂ W.s1 W.s2) (gauss₂ W.y1 W.y2)) freeSlots (below_step fit.nonce a)
    (fin := fun r => winsWith S (look r.2.table) a r.1 r.2.st.t r.2.st.sessions)
    (fin' := fun r => winsWith (exact S W) (look r.2.table) a r.1 r.2.st.t r.2.st.sessions)
    (fun _ _ => Below.of_eq rfl (one_le_pow₀ fit.share.one_le)) (𝒜 a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  simp only [freeSlots, filter_true, card_range] at this
  exact this
end ShortLived.Plan
