import Freshet.Proof.Late.Plan
import ShortLived.Proof.Laws
/-! # Exact Gaussians in place of the sampler's distributions

The game draws one share and at most one nonce for each slot, so the factor `1 + eS` is paid at most `cap + 1` times. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function
open ShortLived.Plan (resampled)
open scoped ENNReal
variable {S : Signer} {share nonce : PMF Pair}

/-- The same state, read as a state of the signer with other distributions. -/
abbrev restate (share nonce : PMF Pair) (g : Setting S) : Setting (resampled S share nonce) :=
  ⟨⟨g.st.s, g.st.t, g.st.r, g.st.slots⟩, g.table⟩
/-- The number of slots below `n` that are not shown. -/
def unshown (n : ℕ) (slots : ℕ → Option Slot) : ℕ := #{k ∈ range n | slots k = none}
theorem unshown_fill {n k : ℕ} {ss : ℕ → Option Slot} (hk : k < n) (h : ss k = none) (e : Slot) :
    unshown n ss = 1 + unshown n (update ss k (some e)) := by
  have : ({i ∈ range n | update ss k (some e) i = none} : Finset ℕ) = ({i ∈ range n | ss i = none} : Finset ℕ).erase k := by
    ext i; by_cases c : i = k
    · subst c; simp
    · simp [c]
  unfold unshown
  rw [this, add_comm, card_erase_add_one (by simp [hk, h])]
theorem unshown_keep {n k : ℕ} {ss : ℕ → Option Slot} {e₀ : Slot} (h : ss k = some e₀) (e : Slot) :
    unshown n (update ss k (some e)) = unshown n ss := by
  unfold unshown
  refine congrArg card (filter_congr fun i _ => ?_)
  by_cases c : i = k
  · subst c; simp [h]
  · rw [update_of_ne c]

theorem below_setWith {κ : ℝ≥0∞} (hn : RatioLe κ S.nonce nonce) (a : Rho × Mat) (pick) (x : Move S.X S.Off)
    (g : Setting S) (F : x.Reply × Setting S → Prg Prop) (F' : x.Reply × Setting (resampled S share nonce) → Prg Prop)
    (c : ∀ r g', Below (κ ^ unshown S.cap g'.st.slots) (F (r, g')) (F' (r, restate share nonce g'))) :
    Below (κ ^ unshown S.cap g.st.slots) (setWith S a pick x g >>= F)
      (setWith (resampled S share nonce) a pick x (restate share nonce g) >>= F') := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  cases x with
  | hash x =>
    simp only [setWith, bind_map_left]
    exact Below.right _ fun o => c o _
  | key r' o => cases t <;> exact c _ _
  | answer k =>
    rcases h : ss k with _ | ⟨y, rg, _ | bd, b⟩
    · simp only [setWith, step, h]; exact c _ _
    · simp only [setWith, step, h]; exact c _ _
    · simp only [setWith, step, h]
      by_cases l : State.shownTo (S := S) ⟨s, t, r, ss⟩ k
      · have l' : State.shownTo (S := resampled S share nonce) ⟨s, t, r, ss⟩ k := l
        rw [if_pos l, if_pos l', ← unshown_keep h ⟨y, rg, some bd, true⟩]
        exact c _ ⟨⟨s, t, r, update ss k (some ⟨y, rg, some bd, true⟩)⟩, tb⟩
      · have l' : ¬ State.shownTo (S := resampled S share nonce) ⟨s, t, r, ss⟩ k := l
        rw [if_neg l, if_neg l']; exact c _ _
  | bind k msg w1 =>
    rcases t with _ | t
    · exact c _ _
    rcases h : ss k with _ | ⟨y, rg, _ | bd, b⟩
    · simp only [setWith, restate, h]; exact c _ _
    · simp only [setWith, restate, h, LawfulMonad.bind_assoc, pure_bind]
      refine Below.right _ fun salt => Below.right _ fun mu => Below.right _ fun v => ?_
      rw [← unshown_keep h ⟨y, rg, some ⟨msg, w1, salt, mu, v.2⟩, b⟩]
      exact c _ ⟨⟨s, some t, r, update ss k (some ⟨y, rg, some ⟨msg, w1, salt, mu, v.2⟩, b⟩)⟩, _⟩
    · simp only [setWith, restate, h]; exact c _ _
  | «show» k rg =>
    rcases t with _ | t
    · exact c _ _
    rcases h : ss k with _ | e
    swap
    · simp only [setWith, step, restate, h]; exact c _ _
    simp only [setWith, step, restate, h]
    by_cases l : k < S.cap
    swap
    · rw [if_neg l, if_neg l]; exact c _ _
    rw [if_pos l, if_pos l]
    simp only [bind_map_left, LawfulMonad.bind_assoc, pure_bind]
    rw [unshown_fill l h ⟨0, rg, none, false⟩, pow_add, pow_one]
    refine Below.sample hn fun y => ?_
    rw [← unshown_keep (update_self k _ ss) ⟨y, rg, none, false⟩, update_idem]
    exact c _ ⟨⟨s, some t, r, update ss k (some ⟨y, rg, none, false⟩)⟩, tb⟩

theorem laws : Laws := fun S W eS μ fit 𝒜 => by
  have h0 : 0 ≤ 1 + eS := by linarith [fit.widths.1]
  refine pr_of_below (pow_nonneg h0 _) ?_
  rw [ENNReal.ofReal_pow h0, pow_succ']
  refine Below.right _ fun a => Below.sample fit.share fun s => Below.right (ahead S) fun x => ?_
  have := below_serve (κ := .ofReal (1 + eS)) (restate (gauss₂ W.s1 W.s2) (gauss₂ W.y1 W.y2))
    (fun g => unshown S.cap g.st.slots) (below_setWith fit.nonce a fun k => pure (x.1 k, x.2 k))
    (fin := fun r => testR (look r.2.table) a (True → Fits S.B (List.ofFn fun k : Fin S.cap => x.2 k)) r.1 r.2.st)
    (fin' := fun r => testR (look r.2.table) a (True → Fits S.B (List.ofFn fun k : Fin S.cap => x.2 k)) r.1 r.2.st)
    (fun _ ⟨⟨_, t, _, _⟩, _⟩ => Below.of_eq (by cases t <;> rfl) (one_le_pow₀ fit.share.one_le)) (𝒜 a)
    ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  simp only [unshown, filter_true, card_range] at this
  exact this
end Freshet.Core.Late
