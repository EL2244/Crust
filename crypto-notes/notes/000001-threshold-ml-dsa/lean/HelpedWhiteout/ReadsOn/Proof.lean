import HelpedWhiteout.ReadsOn.Statement
import HelpedWhiteout.Proof.Clash
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace HelpedWhiteout.ReadsOn
open Common Common.Hop _root_.ReadsOn Plan.Clash

/-- Fewer marks need no more calls of a layer's own. -/
theorem own_less {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o} {c c' : Q' ⊕ L.Z → Bool}
    (e : ∀ z, c z → c' z) {A n} (h : L.Own o c' A n) : L.Own o c A n := by
  have less {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} {P P' : β → ℕ → Prop} (i : ∀ a m m', m ≤ m' → P' a m → P a m') {n n'} (l : n ≤ n')
      (h : Law.Spends c' p n P') : Law.Spends c p n' P := by
    induction p generalizing n n' with
    | ret a => exact i a _ _ l h
    | draw p k ih => exact fun b hb => ih b l (h b hb)
    | ask x k ih =>
      have t : (c x).toNat ≤ (c' x).toNat := by have := e x; revert this; cases c x <;> cases c' x <;> simp
      exact ⟨t.trans (h.1.trans l), fun r => ih r (by omega) (h.2 r)⟩
  have mine (p : Prog Q R α) (s m m') (l : m ≤ m') (h : L.Mine o c' p s m) : L.Mine o c p s m' := by
    induction p generalizing s m m' with
    | ret a => exact Law.calls_mono (calls_less e h) l
    | draw p k ih => exact fun b hb => ih b s m m' l (h b hb)
    | ask x k ih =>
      unfold Layer.Mine at h ⊢
      split_ifs at h ⊢
      exacts [fun r => ih r s m m' l (h r), less (fun a _ _ l h => ih a.1 a.2 _ _ l h) l h]
  exact fun i => less (fun a _ _ l h => mine (A a.1) a.2 _ _ l h) le_rfl (h i)
theorem step : Step := fun G w qS 𝒜 v hS hv => by
  have e : game.chance 𝒜 = odds 𝒜 Wins := (odds_flat 𝒜 Wins).symm
  refine ⟨e, within_gains (Γ := flat Wins) hash (profile Wins) hv (own_less (fun z => ?_) (own_flat hS Wins fun f s => calls_lower
    (Law.calls_map.2 (Law.calls_mono (calls_verified (fun _ => calls_one _) ..) (by omega))))) e.le⟩
  rcases z with z | (_ | _ | _ | _) <;> first | exact id | exact nofun
theorem lead_of (h : Unforgeable) : Lead := fun G eS η a1 a2 m w q qS 𝒜 hS hq =>
  (step G w qS 𝒜 _ hS ((meets _ _ _ _ Move.isAsk).1 𝒜 q hq)).2.mono (add_le_add (h G eS η a1 a2 m w q qS 𝒜 hS hq) (counted_one _ _).le)
theorem quantum_of (u : UnforgeableQuantum) : Quantum := fun G eS η a1 a2 m w q d h qS 𝒜 hq hS =>
  (step G w qS _ _ hS ((meets _ _ _ _ Move.isAsk).2 𝒜 q d h hq)).2.mono
    (add_le_add (u G eS η a1 a2 m w q d h qS 𝒜 hq hS) (max_eq_right (sq_nonneg _)).le)
end HelpedWhiteout.ReadsOn
