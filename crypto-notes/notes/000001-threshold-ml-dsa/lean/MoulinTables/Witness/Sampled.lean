import MoulinTables.Proof.Sampled.Games
import MoulinTables.Proof.Sampled.Chains
import MoulinTables.Witness.Rows
import MoulinTables.Witness.Play

/-! # Witnesses for the joined bounds: chains serve both rows, and the game can be won under each sampler -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical Sampled Sampled.InThree

theorem wide_enough {V W : ℝ} {n h : ℕ} (h1 : 1 ≤ h) (hV : 0 ≤ V) (e : 2 ^ n * √(V / h) ≤ W) : 0 ≤ W / 2 ^ n ∧ V ≤ h * (W / 2 ^ n) ^ 2 := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  have b : √(V / h) ≤ W / 2 ^ n := by rw [le_div_iff₀ (by positivity), mul_comm]; exact e
  refine ⟨(Real.sqrt_nonneg _).trans b, ?_⟩
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ h0] at this
  linarith
/-- **Each profile in bounds stays in bounds at the widths of chains that fit,** in both forms. The rows of proofs/frazil.md are cases. -/
theorem chains_serve : (∀ p : Profile, p.Ok → ∃ d : Chains, ChainsFit d ∧ Profile.Ok { p with dev := devs 17 d }) ∧
    ∀ p : Two.Profile, p.Ok → ∃ d : Chains, ChainsFit d ∧ Two.Profile.Ok { p with dev := devs p.row.n d } := by
  refine ⟨fun p ok => ?_, fun p ok => ?_⟩
  · have a := ok.sizes
    obtain ⟨d, fit, x, y⟩ := chainsExist .three (p.T₁ - p.f) (p.T₂ - p.f) (by omega) (panel_le ((ok.panels 0).1 0) a.1) (by omega)
      (panel_le ((ok.panels 0).2 0) a.1)
    have s := smooth_pos .three
    have u := wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
    have v := wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
    exact ⟨d, fit, { ok with widths := ⟨u.1, v.1, u.2, v.2⟩ }⟩
  · have a := ok.sizes
    obtain ⟨d, fit, x, y⟩ := chainsExist p.row (p.T₁ - p.f) (p.T₂ - p.f) (by omega) (panel_le ((ok.panels 0).1 0) a.1) (by omega)
      (panel_le ((ok.panels 0).2 0) a.1)
    have s := smooth_pos p.row
    have u := wide_enough (by omega) (by linarith [s.1]) x.2.2.1
    have v := wide_enough (by omega) (by linarith [s.2]) y.2.2.1
    exact ⟨d, fit, { ok with widths := ⟨u.1, v.1, u.2, v.2⟩ }⟩
/-- **Both rows in three rounds are in bounds at the widths of chains that fit.** -/
theorem chains_met : ∀ p ∈ [large, small], ∃ d : Chains, ChainsFit d ∧ Profile.Ok { p with dev := devs 17 d } := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨chains_serve.1 _ rows_ok.1, chains_serve.1 _ rows_ok.2.1⟩

variable {p : Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary makes no commit. -/
def Uncommitted : Adversary p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Uncommitted (k b)
  | .ask x k => (∀ a s, x ≠ .inr (.commit a s)) ∧ ∀ r, Uncommitted (k r)
theorem Uncommitted.serve {A : Adversary p α} (h : Uncommitted A) (ν key s) :
    A.serve (InThree.whole C C' Q (Vault.sampled ν key)) s = A.serve (InThree.whole C C' Q (Vault.answer key)) s := by
  induction A generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have e : InThree.whole C C' Q (Vault.sampled ν key) x s = InThree.whole C C' Q (Vault.answer key) x s := by
      rcases x with x | x
      · rfl
      · simp only [InThree.whole, ((quiet_step (C := C) (C' := C') (Q := Q) (fun a t e => h.1 a t (congrArg _ e)) s.1).serve key ν s.2).1]
    show InThree.whole C C' Q _ x s >>= _ = InThree.whole C C' Q _ x s >>= _
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
/-- **The joined game can be won.** Under each profile, pair of sets, cap and sampler, the forger with no bound on its work wins with chance at least 0.66. -/
theorem shown_winnable (ν : Shares → PMF Pair) : 0.66 ≤ Pr (gameShown ν C C' Q fun _ => thief (pure () : Adversary p Unit)) := by
  have u : Uncommitted (thief (pure () : Adversary p Unit)) := by
    refine ⟨fun _ _ e => (nomatch e), fun k => ?_⟩
    cases k with
    | none => trivial
    | some k => exact ⟨fun _ _ e => (nomatch e), fun _ => ⟨fun _ _ e => (nomatch e), fun _ => ⟨fun _ _ e => (nomatch e), fun _ =>
        ⟨fun _ _ e => (nomatch e), fun _ => trivial⟩⟩⟩⟩
  refine (winnable C C' Q (pure ()) trivial).2.trans_eq (MoulinCores.Hash.pr_same ?_)
  rw [shown_eq, game_eq]
  exact Prog.Same.right _ fun key => .trans (.of_eq (by rw [u.serve])) (Prog.Same.sample_const _ _).symm

end MoulinTables.Witness
