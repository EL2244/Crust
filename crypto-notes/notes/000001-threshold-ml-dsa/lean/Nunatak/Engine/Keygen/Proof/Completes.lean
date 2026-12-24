import Nunatak.Engine.Keygen.Proof.Completes.Start
/-! # Three honest parties agree on a key

If decapsulation gives the encapsulated secret on each of the three links, then on all answers of the oracles each step of
each party succeeds, and the parties agree on a key of ML-DSA-65. The coins of each link are a uniform pair, so each link
fails with the chance `Kem.fails`, and a union bound over the three links gives the claim. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

namespace Honest
variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-! ## The run on fixed answers -/

/-- The states of the three parties and the messages that they sent last. -/
abbrev Stand (G : FieldQ) (κ : Kem) := (Party → PState G κ) × (Party → Party → Option (Msg G κ))

namespace Setup
variable (w : Setup G κ Yb)

theorem fixed_answer (i : Party) (x : PCall G κ) : fixed w.g (honestAnswer w.F w.coins i x) = .pure (w.ans i x) := by
  cases x <;> rfl

theorem fixed_round (s s' : Stand G κ)
    (h : ∀ i, ev (w.ans i) ((s.1 i).step (fun _ => none) w.expandA fun j => s.2 j i) = some (s'.2 i, s'.1 i)) :
    fixed w.g (honestRound w.F w.expandA w.coins s.1 s.2) = .pure s' := by
  have e (i : Party) : fixed w.g (((s.1 i).step (fun _ => none) w.expandA fun j => s.2 j i).run.via
      (honestAnswer w.F w.coins i)) = .pure (some (s'.2 i, s'.1 i)) := by
    rw [fixed_via _ _ _ (w.fixed_answer i), fixed_of_ev _ (h i)]
  have p {α : Type} (a : α) : fixed w.g (pure a) = .pure a := rfl
  simp only [honestRound, fixed_seq, e, p, PMF.pure_bind]
  refine congrArg PMF.pure (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl

/-- Each party has answered round `r` and holds the bodies of the rounds before, and the messages of round `r` are on their
way. -/
def Phase (r : ℕ) (s : Stand G κ) : Prop :=
  (∀ i, Knows w (s.1 i) (w.roles.symm i) r [] ∧ (s.1 i).stage = r + 1) ∧ s.2 = fun i => w.out r (w.roles.symm i)

theorem phase_of (r : ℕ) (s : Stand G κ)
    (h : ∀ i, Answers w i ((s.1 i).step (fun _ => none) w.expandA fun j => s.2 j i) (w.roles.symm i) r) :
    ∃ s', fixed w.g (honestRound w.F w.expandA w.coins s.1 s.2) = .pure s' ∧ w.Phase r s' := by
  choose st e k using h
  exact ⟨(st, fun i => w.out r (w.roles.symm i)), w.fixed_round _ _ e, k, rfl⟩

theorem advance (r : ℕ) (h : ∀ i b st, Knows w st b r [] → st.stage = r + 1 →
      Answers w i (st.step (fun _ => none) w.expandA (w.inbox r b)) b (r + 1)) (s : Stand G κ) (hs : w.Phase r s) :
    ∃ s', fixed w.g (honestRound w.F w.expandA w.coins s.1 s.2) = .pure s' ∧ w.Phase (r + 1) s' :=
  w.phase_of _ s fun i => by rw [hs.2]; exact h i _ _ (hs.1 i).1 (hs.1 i).2

/-- If decapsulation gives the encapsulated secret on each link, the ten steps end in states that agree on a key. -/
theorem exec (hg : w.Good) : ∃ s : Stand G κ,
    fixed w.g ((List.range 10).foldlM (fun (s : Stand G κ) _ => honestRound w.F w.expandA w.coins s.1 s.2)
      (fun i => .init i w.roles (w.fresh i), fun _ _ => none)) = .pure s ∧ Agree w.expandA s.1 := by
  choose st₀ e₀ me₀ roles₀ stage₀ heard₀ using w.round₀
  have f₀ := w.fixed_round (fun i => .init i w.roles (w.fresh i), fun _ _ => none) (st₀, w.first) e₀
  choose st₁ e₁ me₁ roles₁ stage₁ heard₁ heard₁' using fun i => w.round₁ (me₀ i) (roles₀ i) (heard₀ i)
  have f₁ := w.fixed_round (st₀, w.first) (st₁, w.second) fun i => by rw [PState.step, stage₀]; exact e₁ i
  obtain ⟨s₂, f₂, p₂⟩ := w.phase_of 2 (st₁, w.second) fun i => by
    obtain ⟨b, rfl⟩ := w.roles.surjective i
    rw [PState.step, stage₁, Equiv.symm_apply_apply]
    exact w.round₂ hg (me₁ _) (roles₁ _) (heard₁ _) (heard₁' _)
  obtain ⟨s₃, f₃, p₃⟩ := w.advance 2 (fun i b st k e => by rw [PState.step, e]; exact k.round₃) _ p₂
  obtain ⟨s₄, f₄, p₄⟩ := w.advance 3 (fun i b st k e => by rw [PState.step, e]; exact k.round₄) _ p₃
  obtain ⟨s₅, f₅, p₅⟩ := w.advance 4 (fun i b st k e => by rw [PState.step, e]; exact k.round₅) _ p₄
  obtain ⟨s₆, f₆, p₆⟩ := w.advance 5 (fun i b st k e => by rw [PState.step, e]; exact k.round₆) _ p₅
  obtain ⟨s₇, f₇, p₇⟩ := w.advance 6 (fun i b st k e => by rw [PState.step, e]; exact k.round₇) _ p₆
  obtain ⟨s₈, f₈, p₈⟩ := w.advance 7 (fun i b st k e => by rw [PState.step, e]; exact k.round₈) _ p₇
  choose out st₉ e₉ kept using fun i => (p₈.1 i).1.last (i := i)
  have f₉ := w.fixed_round s₈ (st₉, out) fun i => by rw [PState.step, (p₈.1 i).2, p₈.2]; exact e₉ i
  refine ⟨(st₉, out), ?_, agree fun i => by simpa using kept i⟩
  simp only [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl, List.foldlM_cons, List.foldlM_nil, fixed_seq,
    f₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, PMF.pure_bind]
  rfl

end Setup

/-! ## The chance that a link fails -/

theorem mean_split {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] (i : I) (f : (I → C) → ℝ≥0∞) :
    mean (unif (I → C)) f =
      mean (unif C) fun a => mean (unif ({j // j ≠ i} → C)) fun r => f ((Equiv.funSplitAt i C).symm (a, r)) := by
  rw [← mean_unif_congr (Equiv.funSplitAt i C).symm, mean_unif_prod]

theorem mean_entry {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] (i : I) (f : C → ℝ≥0∞) :
    mean (unif (I → C)) (fun c => f (c i)) = mean (unif C) f := by
  rw [mean_split i]; simp

/-- The coins of the two parties of a link are a uniform pair. -/
theorem mean_link {C : Type} [Fintype C] [Nonempty C] {i j : Party} (h : j ≠ i) (f : C × C → ℝ≥0∞) :
    mean (unif (Party → Party → C)) (fun c => f (c i j, c j i)) = mean (unif (C × C)) f := by
  rw [mean_split i, mean_unif_prod, ← mean_entry j fun x => mean (unif C) fun y => f (x, y)]
  refine congrArg _ (funext fun a => ?_)
  rw [← mean_entry i fun y => f (a j, y), ← mean_entry (⟨j, h⟩ : {j // j ≠ i}) fun b : Party → C => f (a j, b i)]
  simp [h]

/-- Decapsulation gives another key than encapsulation on the coins `c`. -/
def Fails (κ : Kem) (c : κ.Coins × κ.Coins) : Prop :=
  κ.decaps (κ.keygen c.1).2 (κ.encaps (κ.keygen c.1).1 c.2).1 ≠ (κ.encaps (κ.keygen c.1).1 c.2).2

theorem mean_bad (κ : Kem) :
    mean (unif (Party → Party → κ.Coins)) (fun c => ind (∃ i j, i < j ∧ Fails κ (c i j, c j i))) ≤
      3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
  have l {i j : Party} (h : j ≠ i) := mean_link h fun c => ind (Fails κ c)
  calc _ ≤ mean (unif (Party → Party → κ.Coins)) fun c =>
        ind (Fails κ (c 0 1, c 1 0)) + ind (Fails κ (c 0 2, c 2 0)) + ind (Fails κ (c 1 2, c 2 1)) := by
        refine mean_mono _ fun c _ => le_trans (ind_mono ?_) ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _))
        rintro ⟨i, j, hij, e⟩
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | tauto
    _ = _ := by rw [mean_add, mean_add, l (by decide), l (by decide), l (by decide)]; ring

end Honest
open Honest

/-- **Completion**: three parties that follow the protocol agree on a key, but for the failures of ML-KEM. -/
theorem completes : Completes := by
  intro G κ Yb _ _ F expandA roles
  have bad : (Env.random Call.law).law (Not <$> Agree expandA <$> honestExec (κ := κ) F expandA roles) True ≤
      3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    rw [← mean_ind_true, Env.law_map, Env.law_map, mean_map, mean_map, honestExec, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fresh _ => le_trans ?_ (mean_bad κ)
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun coins _ => mean_le _ fun sts hs => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hs
    obtain ⟨g, -, hs⟩ := lazy_support _ _ _ hs
    obtain ⟨s, e, ha⟩ := Setup.exec ⟨F, expandA, g, coins, fresh, roles⟩ fun i j hij =>
      not_not.1 fun hne => hg ⟨i, j, hij, hne⟩
    rw [fixed_seq, e, PMF.pure_bind] at hs
    exact hn (((PMF.mem_support_pure_iff _ _).1 hs).symm ▸ ha)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have h' := (Env.random Call.law).pr_not (Agree expandA <$> honestExec (κ := κ) F expandA roles)
  have : (Env.random Call.law).Pr (Not <$> Agree expandA <$> honestExec (κ := κ) F expandA roles) ≤ 3 * κ.fails := h
  linarith

end Nunatak.Engine.Keygen
