import LowerBounds.Trapdoor.Inside.Witness.Toys
/-! # The claim on hidden points: many signers, and the cap

`Listed` also meets the premises of the claim on hidden points, for any number of signers, and its transcripts are the
same under all extractors. In `Stopped` the outer prover always asks a hidden point. At a cap of zero the attacker stops,
so extraction asks nothing, and the bound fails without the chance `ε_o` of passing the cap. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside.Witness
open Classical Function Common Asking LowerBounds.Trapdoor.Witness
open scoped ENNReal
variable {u : ℕ}

namespace Listed
theorem ex_tail (x : (S u).games.View × Record Unit Bool) {σ} (hσ : σ ∈ (each u ((S u).games.signs x.1) : PMF _).support)
    (F : Seen → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ P : Prop, P → F ⟨P, 0, 0⟩ = c) :
    (ex (lawWith (H Unit Bool) ((S u).tail (S u).hidden x.1.2 (pub x.1.1) σ) x.2) fun r => F r.1) = c := by
  obtain ⟨a, e⟩ := all_signed hσ
  rw [tail, e]
  refine ((S u).ex_rest _ _ _ _ _ F).trans ((ex_ask _ _ _ _).trans ((congrArg (ex _) (funext fun r => ?_)).trans (ex_const _ c)))
  exact (ex_ret _ _ _).trans ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans (h _ ⟨_, rfl, fun _ => by simp⟩)))
theorem honest_const (event : Seen → Prop) (c : ℝ≥0∞) (h : ∀ P : Prop, P → ind (event ⟨P, 0, 0⟩) = c) :
    (S u).honest (S u).hidden event = c.toReal := by
  rw [honest_eq, honestE]
  exact congrArg _ ((congrArg (ex _) (funext fun x => (ex_congr_on _ fun σ hσ =>
    ex_tail x hσ (fun r => ind (event r)) c h).trans (ex_const _ c))).trans (ex_const _ c))
theorem meets_hidden : Meets (S u).hidden ((S u).shielding 0) E 0 0 0 0 where
  lists := meets.lists
  complete := by rw [honest_const (fun r => r.accepted) 1 fun _ h => ind_pos h]; simp
  looks := by rw [honest_const (fun r => 0 < r.byVerifier) 0 fun _ _ => ind_neg (lt_irrefl 0)]; simp
  extracts j := by
    rw [Merge.accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _)) (((S u).games.acceptE_le_one _).trans ?_)
    rw [extractE_attacker ((S u).shielding 0) fun _ _ => rfl]
    refine one_le_ex _ fun k _ => ?_
    rw [first_eq, ex_pure]
    refine one_le_ex _ fun g _ => one_le_ex _ fun σ hσ => ?_
    obtain ⟨a, e⟩ := all_signed hσ
    simp only [Merge.step, e, ex_map]
    refine Eq.ge ((ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ (some (a j)) [])).trans ((ex_pure _ _).trans ?_)))
    simp [Extractor.winE, Pass.valid_eq]
  strong j := forger_zero _ fun k r _ l σ h => by
    unfold Merge.step
    rcases e : allSome σ with _ | s
    · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ none l)).trans ((ex_pure _ _).trans ?_))
      simp [winF, Pass.valid_eq]
    · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ (s j) l)).trans ((ex_pure _ _).trans ?_)))
      exact if_neg (not_not.2 (h s e).1)
/-- **Witness.** All premises of the claim on hidden points hold with no error, for any number of signers. -/
theorem witness_hidden : Meets (S u).hidden ((S u).shielding 0) E 0 0 0 0 ∧
    (∀ pp pks y, ((S u).outer pp pks y).Calls (fun _ => true) 0) ∧ (S u).honest (S u).hidden (fun r => 0 < r.byOuter) ≤ 0 ∧
    (∀ j j', statDist (transcript (E j) (attacker ((S u).shielding 0))) (transcript (E j') (attacker ((S u).shielding 0))) ≤ 0) ∧
    KeysSpread (S u).games 10 0 := by
  refine ⟨meets_hidden, fun _ _ _ => trivial, ?_, fun j j' => ?_, Pass.spread (list u)⟩
  · rw [honest_const (fun r => 0 < r.byOuter) 0 fun _ _ => ind_neg (lt_irrefl 0)]; simp
  · have : transcript (E j) (attacker ((S u).shielding 0)) = transcript (E j') (attacker ((S u).shielding 0)) := by
      ext z; rw [apply_eq_ind, apply_eq_ind, ex_transcript, ex_transcript]; rfl
    rw [this, statDist_self]
end Listed

namespace Stopped
/-- Both provers ask one point. The verifier refuses only the string that the attacker sends when it stops. -/
abbrev S : Asking toy 1 Unit Unit :=
  ⟨fun _ => [], Unit, fun _ => .ret (), fun _ _ => none, Unit, fun _ _ _ => .ask () .ret, Bool,
    fun _ _ _ => .ask () fun _ => .ret true, fun _ _ o => .ret (o = some true), false⟩
abbrev E (j : Fin 1) : Extractor S.games j :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun _ _ => .ret ((), ()), fun _ _ => .ret none⟩
theorem give_eq (pks g s) (y) (hy : y ∈ ((S.shielding 0).inner ((), g) pks s).support) :
    (S.shielding 0).fold.give ((), g) pks (some (s, y)) = .ret (some false) := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  change some <$> capped _ g false (.ask () fun _ => .ret true) 0 = _
  rw [capped, if_pos ⟨by simp, rfl⟩]; rfl
theorem honest_const (event : Seen → Prop) (c : ℝ≥0∞) (h : ∀ n, ind (event ⟨some true = some true, n, 0⟩) = c) :
    S.honest S.hidden event = c.toReal := by
  rw [honest_eq, honestE]
  refine congrArg _ ((congrArg (ex _) (funext fun x => (ex_congr_on _ fun σ hσ => ?_).trans (ex_const _ c))).trans (ex_const _ c))
  obtain ⟨a, e⟩ := all_signed hσ
  rw [tail, e]
  refine (S.ex_rest _ _ _ _ _ fun r => ind (event r)).trans ((congrArg (ex _) (funext fun a => ?_)).trans (ex_const _ c))
  refine (ex_cnt_ask _ _ _ _ _ _).trans ((congrArg (ex _) (funext fun b => ?_)).trans (ex_const _ c))
  exact (ex_ret _ _ _).trans ((ex_ret _ _ _).trans (h _))
theorem meets : Meets S.hidden (S.shielding 0) E 0 0 0 0 where
  lists _ r hr := by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
  complete := by rw [honest_const (fun r => r.accepted) 1 fun _ => ind_pos rfl]; simp
  looks := by rw [honest_const (fun r => 0 < r.byVerifier) 0 fun _ => ind_neg (lt_irrefl 0)]; simp
  extracts j := by
    have : S.games.acceptE (attacker (S.shielding 0)) = 0 := by
      rw [acceptE_attacker (S.shielding 0) fun _ _ => rfl]
      refine ex_zero _ fun x _ => ex_zero _ fun σ _ => ex_zero _ fun g _ => ?_
      unfold Merge.step
      rcases allSome σ with _ | s
      · exact (ex_pure _ _).trans ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans (ind_neg (by simp))))
      · refine (ex_map _ _ _).trans (ex_zero _ fun y hy => ?_)
        refine (congrArg (S.accE _ _ · _) (give_eq _ g s y hy)).trans ?_
        exact (ex_ret _ _ _).trans ((ex_ret _ _ _).trans (ind_neg (by simp)))
    rw [Merge.accept_eq, this, Extractor.extract_eq]; simp
  strong j := forger_zero _ fun k r _ l σ _ => ex_zero _ fun t _ => by
    refine (congrArg (ex · _) (runs_bind _ _ _ l)).trans ((ex_bind _ _ _).trans (ex_zero _ fun a _ => ?_))
    refine (congrArg (ex · _) (runs_ret _ none a.2)).trans ((ex_pure _ _).trans ?_)
    simp [winF, Pass.valid_eq]
/-- **Control.** All errors but `ε_o` are zero, and the bound at 1/4 fails. -/
theorem cap_needed : Meets S.hidden (S.shielding 0) E 0 0 0 0 ∧ (∀ pp pks y, (S.outer pp pks y).Calls (fun _ => true) 1) ∧
    (∀ j j', statDist (transcript (E j) (attacker (S.shielding 0))) (transcript (E j') (attacker (S.shielding 0))) ≤ 0) ∧
    KeysSpread S.games 10 0 ∧ ¬ (1 : ℕ) * minBits 10 0 (1 / 4) ≤
      Real.logb 2 (Fintype.card S.Y) + ((0 : ℕ) + 1) * Real.logb 2 ((1 : ℕ) + 1) := by
  refine ⟨meets, fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun j j' => ?_, Pass.spread (list 1), ?_⟩
  · rw [Subsingleton.elim j j', statDist_self]
  · have t := entropy_term (min (1 / 4) (1 / 2))
    rw [minBits]; norm_num at t ⊢; linarith
end Stopped

end LowerBounds.Trapdoor.Inside.Witness
