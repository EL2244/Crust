import LowerBounds.Trapdoor.Inside.Main
import LowerBounds.Trapdoor.Witness.Toy
/-! # The premises can be met, and two terms are needed

`Listed` sends the signatures whole, and its inner prover asks one tagged point that nobody else reads. It meets the
premises of the claim with a tag with no error, at `log₂ 1025` bits a signer for an entropy of 10. `Checked` has an inner
proof of four bits, which is an answer of the oracle that the verifier asks again. All errors but the verifier's look are
small and the bound fails without it. `Places` has an empty inner proof. Its inner prover asks the point that its
signature names, and the extractor reads the signature off the call that the attacker keeps back. All errors are zero,
so the term for the places cannot be dropped. The signers are toys. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside.Witness
open Classical Function Common Asking LowerBounds.Trapdoor.Witness
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ} {j : Fin u}

/-- A forger that returns, after each honest start, only what its oracle gave or nothing valid has no success. -/
theorem forger_zero {S : Merge Γ u} (E : Extractor S j) (h : ∀ k, ∀ r ∈ (E.first k).support, ∀ l σ,
    (∀ s, allSome σ = some s → (S.msg j, some (s j)) ∈ l ∧ some (s j) ∈ (distr (Γ.sign (k j).2 (S.msg j))).support) →
    ex (S.step r.1.1 (pub k) σ) (E.after k r.1.1 r.1.2 l) = 0) :
    Γ.suf Env.closed E.forger ≤ 0 := by
  rw [suf_eq]
  refine (congrArg ENNReal.toReal (le_antisymm ((ex_mono _ fun c => ?_).trans (ex_const _ 0).le) zero_le)).le
  rw [Extractor.runs_forger, ex_bind]
  refine (ex_mono _ fun k₀ => ?_).trans (ex_const _ 0).le
  rw [ex_bind, ← Extractor.first_update, ← Extractor.pub_update]
  have hc : c = update k₀ j c j := by simp
  generalize update k₀ j c = k at hc ⊢
  subst hc
  refine (ex_on _ fun r hr => ?_).trans (ex_const _ 0).le
  rw [ex_bind]
  refine (ex_mono _ fun σ₀ => ?_).trans (ex_const _ 0).le
  split_ifs with ok
  · rw [ex_bind]
    refine (ex_on _ fun s hs => ?_).trans (ex_const _ 0).le
    rw [Extractor.ex_tail]
    refine (h k r hr _ _ fun a e => ?_).le
    obtain rfl : s = some (a j) := by simpa using Merge.allSome_get e j
    exact ⟨by simp, hs⟩
  · rw [Extractor.ex_tail]
    refine (h k r hr _ _ fun a e => absurd (fun i _ => ?_) ok).le
    rw [Merge.allSome_get e i]; rfl

theorem extractE_attacker {X B : Type} [Fintype B] [Nonempty B] {S : Asking Γ u X B} (F : Phase S.games) {μ : PMF F.T} (h : ∀ pp pks, F.run pp pks = sample μ)
    (E : Extractor S.games j) : E.extractE (attacker F) = ex (keys Γ u) fun k => ex (E.first k) fun r => ex μ fun g =>
      ex (each u (S.games.signs (k, r.1.1))) fun σ => ex (F.fold.step (r.1.1, g) (pub k) σ) fun t =>
        ex (runs (k j).2 (E.rest (F.fold.give (r.1.1, g) (pub k) t) r.1.2) r.2) (Extractor.winE (S := S.games) (j := j) k) := by
  refine congrArg (ex _) (funext fun k => congrArg (ex _) (funext fun r => ?_))
  rw [attacker_eq F h]
  refine (congrArg (ex · _) (runs_draw _ μ (fun g => E.rest (.draw (F.fold.trial (k, r.1.1, g))
    (F.fold.give (r.1.1, g) (pub k))) r.1.2) r.2)).trans ((ex_bind _ _ _).trans (congrArg (ex μ) (funext fun g => ?_)))
  exact (congrArg (ex · _) (runs_draw _ (F.fold.trial (k, r.1.1, g)) (fun t => E.rest (F.fold.give (r.1.1, g) (pub k) t) r.1.2)
    r.2)).trans ((ex_bind _ _ _).trans (F.fold.ex_trial (k, r.1.1, g) _))
theorem mem_each {β : Type} {f : Fin u → PMF β} {σ : Fin u → β} (h : σ ∈ (each u f : PMF _).support) (i : Fin u) :
    σ i ∈ (f i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
theorem all_signed {A : Type} [Fintype A] [Nonempty A] {σ : Fin u → Option (Option A)}
    (h : σ ∈ (each u (fun _ => distr (.draw (unif A) fun a => .ret (some (some a)))) : PMF _).support) :
    ∃ a : Fin u → A, allSome σ = some fun i => some (a i) := by
  have : ∀ i, ∃ a, σ i = some (some a) := fun i => by
    have := mem_each h i
    rw [distr_draw, PMF.mem_support_bind_iff] at this
    obtain ⟨a, -, e⟩ := this
    rw [distr_ret, PMF.mem_support_pure_iff] at e
    exact ⟨a, e⟩
  choose a ha using this
  obtain rfl : σ = fun i => some (some (a i)) := funext ha
  exact ⟨a, by simp [allSome]⟩
theorem le_toReal_one {a : ℝ≥0∞} (h : 1 ≤ a) (h' : a ≤ 1) : 1 - 0 ≤ a.toReal := by simp [le_antisymm h' h]
theorem one_le_ex {α : Type} (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a ∈ p.support, 1 ≤ F a) : 1 ≤ ex p F :=
  (ex_const p 1).ge.trans (ex_on p h)
theorem ex_zero {α : Type} (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = 0) : ex p F = 0 :=
  (ex_congr_on p h).trans (ex_const p 0)

namespace Listed
/-- The signatures are sent whole. The inner prover asks one point, which nobody else reads. -/
abbrev S (u : ℕ) : Asking toy u Unit Bool :=
  ⟨fun _ => [], Unit, fun _ => .ret (), fun _ _ => none, Fin u → Sg, fun _ _ s => .ask () fun _ => .ret s, Fin u → Sg,
    fun _ _ y => .ret y, fun _ _ o => .ret (∃ y, o = some y ∧ ∀ i, y i ≠ none), fun _ => none⟩
abbrev E (j : Fin u) : Extractor (S u).games j :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun _ _ => .ret (false, ()), fun _ o => .ret (o.elim none (· j))⟩
theorem first_eq (j : Fin u) (k) : (E j).first k = PMF.pure (((), ()), []) := runs_ret ..
theorem meets : Meets ((S u).tagged fun _ => True) ((S u).tagging fun _ => True) E 0 0 0 0 where
  lists _ r hr := by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
  complete := by
    rw [honest_eq]
    refine le_toReal_one (one_le_ex _ fun x _ => one_le_ex _ fun σ hσ => ?_) (honestE_le_one _ _ _)
    obtain ⟨a, e⟩ := all_signed hσ
    rw [tail, e]
    refine le_of_le_of_eq (le_of_le_of_eq (one_le_ex _ fun r _ => ?_) (ex_ask _ _ _ _).symm)
      ((S u).ex_rest _ _ _ _ _ fun r => ind r.accepted).symm
    exact ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans (ind_pos ⟨_, rfl, fun _ => by simp⟩)))).ge
  looks := by
    rw [honest_eq]
    refine (congrArg ENNReal.toReal (ex_zero _ fun x _ => ex_zero _ fun σ hσ => ?_)).le
    obtain ⟨a, e⟩ := all_signed hσ
    rw [tail, e]
    refine ((S u).ex_rest _ _ _ _ _ fun r => ind (0 < r.byVerifier)).trans ((ex_ask _ _ _ _).trans (ex_zero _ fun r _ => ?_))
    exact (ex_ret _ _ _).trans ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans (ind_neg (lt_irrefl 0))))
  extracts j := by
    rw [Merge.accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _)) (((S u).games.acceptE_le_one _).trans ?_)
    rw [extractE_attacker ((S u).tagging fun _ => True) fun _ _ => rfl]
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
/-- **Witness.** All premises of the claim with a tag hold with no error. -/
theorem witness : Meets ((S u).tagged fun _ => True) ((S u).tagging fun _ => True) E 0 0 0 0 ∧
    (∀ pp pks s, ((S u).inner pp pks s).Calls (fun _ => decide (¬ True)) 0) ∧ Hides (E (u := u)) 0 ∧
    KeysSpread (S u).games 10 0 ∧ Fintype.card (S u).Y = 1025 ^ u := by
  refine ⟨meets, fun _ _ _ => ⟨by simp, fun _ => trivial⟩, fun j j' => ?_, Pass.spread (list u), by simp⟩
  have : (E j).view = (E j').view := by
    ext w; rw [apply_eq_ex, apply_eq_ex, Extractor.ex_view, Extractor.ex_view]; simp only [first_eq]
  rw [this, statDist_self]
end Listed

namespace Checked
/-- The inner proof is the oracle's answer at one point, and the verifier asks that point again. -/
abbrev S : Asking toy 1 Unit (Fin 16) :=
  ⟨fun _ => [], Unit, fun _ => .ret (), fun _ _ => none, Fin 16, fun _ _ _ => .ask () .ret, Fin 16,
    fun _ _ y => .ret y, fun _ _ o => .ask () fun b => .ret (o = some b), 0⟩
abbrev E (j : Fin 1) : Extractor S.games j :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun _ _ => .ret (0, ()), fun _ _ => .ret none⟩
theorem acc_le (pks) (o : Option (Fin 16)) : S.accE () pks (.ret o) (fun _ => none) ≤ 16⁻¹ := by
  refine (ex_ret _ _ _).trans_le ((ex_ask _ _ _ _).trans_le ((ex_H_none rfl _).trans_le ?_))
  simp only [ex_ret]
  rcases o with _ | b
  · simp [ex_const]
  · refine le_of_eq ((congrArg (ex _) (funext fun v => congrArg ind (by simp [eq_comm]))).trans
      ((apply_eq_ind (unif (Fin 16)) b).symm.trans (by simp)))
theorem meets : Meets (S.tagged fun _ => True) (S.tagging fun _ => True) E 0 1 (1 / 16) 0 where
  lists _ r hr := by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
  complete := by
    rw [honest_eq]
    refine le_toReal_one (one_le_ex _ fun x _ => one_le_ex _ fun σ hσ => ?_) (honestE_le_one _ _ _)
    obtain ⟨a, e⟩ := all_signed hσ
    rw [tail, e]
    refine le_of_le_of_eq (le_of_le_of_eq (one_le_ex _ fun r hr => ?_) (ex_ask _ _ _ _).symm)
      (S.ex_rest _ _ _ _ _ fun r => ind r.accepted).symm
    have t : r.2 () = some r.1 := by rw [(mem_ro (fun _ : Unit => unif (Fin 16)) hr).1]; simp
    exact ((ex_ret _ _ _).trans ((ex_ret _ _ _).trans ((ex_cnt_ask _ _ _ _ _ _).trans ((ex_H_some t _).trans
      ((ex_ret _ _ _).trans (ind_pos rfl)))))).ge
  looks := by rw [honest_eq]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (S.honestE_le_one _ _)
  extracts j := by
    have : S.games.acceptE (attacker (S.tagging fun _ => True)) ≤ 16⁻¹ := by
      rw [acceptE_attacker (S.tagging fun _ => True) fun _ _ => rfl, ex_begun]
      refine (ex_mono _ fun k => (ex_ret _ _ _).trans_le ((ex_mono _ fun σ => (ex_mono _ fun g => (ex_mono _ fun t => ?_).trans
        (ex_const _ _).le).trans (ex_const _ _).le).trans (ex_const _ _).le)).trans (ex_const _ _).le
      rcases t with _ | ⟨s, y⟩
      exacts [acc_le _ none, acc_le _ (some y)]
    have a := ENNReal.toReal_mono (by simp) this
    have b : 0 ≤ (E j).extract (attacker (S.tagging fun _ => True)) := by rw [Extractor.extract_eq]; exact ENNReal.toReal_nonneg
    rw [Merge.accept_eq]; simp at a ⊢; linarith
  strong j := forger_zero _ fun k r _ l σ _ => ex_zero _ fun t _ => by
    rcases t with _ | ⟨s, y⟩ <;>
    · refine (congrArg (ex · _) (runs_ret _ none l)).trans ((ex_pure _ _).trans ?_)
      simp [winF, Pass.valid_eq]
/-- **Control.** The errors other than the verifier's look sum to 1/16, and the bound at 1/16 fails. -/
theorem look_needed : Meets (S.tagged fun _ => True) (S.tagging fun _ => True) E 0 1 (1 / 16) 0 ∧
    (∀ pp pks s, (S.inner pp pks s).Calls (fun _ => decide (¬ True)) 0) ∧ Hides E 0 ∧ KeysSpread S.games 10 0 ∧
    ¬ (1 : ℕ) * minBits 10 0 (1 / 16) ≤ Real.logb 2 (Fintype.card S.Y) := by
  refine ⟨meets, fun _ _ _ => ⟨by simp, fun _ => trivial⟩, fun j j' => ?_, Pass.spread (list 1), ?_⟩
  · rw [Subsingleton.elim j j', statDist_self]
  · have t := entropy_term (min (1 / 16) (1 / 2))
    have : Real.logb 2 (Fintype.card S.Y) = 4 := by
      rw [show ((Fintype.card S.Y : ℕ) : ℝ) = 2 ^ 4 by simp; norm_num, Real.logb_pow]; simp
    rw [this, minBits]; push_cast; linarith
end Checked

namespace Places
/-- A signer that returns a random bit. -/
abbrev coin : Scheme :=
  ⟨Unit, Unit, Option Bool, .ret ((), ()), fun _ _ => .draw (unif Bool) fun a => .ret (some (some a)), fun _ _ s => .ret (s ≠ none)⟩
theorem valid_eq (pk : coin.PK) (m : Bytes) (s : Option Bool) : valid (Γ := coin) pk m s = if s ≠ none then 1 else 0 := by
  rw [valid, show coin.verify pk m s = .ret (s ≠ none) from rfl, distr_ret, PMF.pure_apply]
  by_cases h : s = none <;> simp [h]
/-- The inner prover asks the point that its signature names and sends nothing. The outer prover asks the point `false`. -/
abbrev S : Asking coin 1 Bool Unit :=
  ⟨fun _ => [], Unit, fun _ => .ret (), fun _ _ => none, Unit, fun _ _ s => .ask ((s 0).getD false) .ret, Unit,
    fun _ _ _ => .ask false .ret, fun _ _ _ => .ret True, ()⟩
/-- The extractor notes whether a call came. -/
abbrev E (j : Fin 1) : Extractor S.games j :=
  ⟨Option Bool, fun _ _ => .ret ((), some false), fun _ _ => .ret ((), some true), fun st o => .ret (o.bind fun _ => st)⟩
theorem run_eq (j : Fin 1) (k g) (s : Fin 1 → Option Bool) (l : Log coin) (F) :
    (ex (((S.shielding 1).inner ((), g) (pub k) s).map fun y => some (s, y)) fun t => ex (runs (Γ := coin) ()
      ((E j).rest ((S.shielding 1).fold.give ((), g) (pub k) t) (some false)) l) F) = F (some ((s 0).getD false), l) := by
  refine (ex_map _ _ _).trans ((ex_pure _ _).trans ?_)
  change ex (runs (Γ := coin) () ((E j).rest (some <$> capped _ g () (.ask false .ret) 1) (some false)) l) F = _
  rw [capped]
  rcases (s 0).getD false with _ | _
  · rw [if_pos ⟨by simp, rfl⟩]; exact (congrArg (ex · F) (runs_ret _ (some false) l)).trans (ex_pure _ _)
  · rw [if_neg fun c => by simpa using c.1]; exact (congrArg (ex · F) (runs_ret _ (some true) l)).trans (ex_pure _ _)
theorem ex_tail (pks σ T) (F : Seen → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ n ≤ 1, F ⟨True, n, 0⟩ = c) :
    (ex (lawWith (H Bool Unit) (S.tail S.hidden () pks σ) T) fun r => F r.1) = c := by
  unfold tail
  rcases allSome σ with _ | s
  · exact (ex_ret _ _ _).trans (h 0 zero_le_one)
  · refine (S.ex_rest _ _ _ _ _ F).trans ((congrArg (ex _) (funext fun a => ?_)).trans (ex_const _ c))
    refine (ex_cnt_ask _ _ _ _ _ _).trans ((congrArg (ex _) (funext fun b => ?_)).trans (ex_const _ c))
    exact (ex_ret _ _ _).trans ((ex_ret _ _ _).trans (h _ (by dsimp only; split_ifs <;> omega)))
theorem honest_const (event : Seen → Prop) (c : ℝ≥0∞) (h : ∀ n ≤ 1, ind (event ⟨True, n, 0⟩) = c) :
    S.honest S.hidden event = c.toReal := by
  rw [honest_eq, honestE]
  exact congrArg _ ((congrArg (ex _) (funext fun x => (congrArg (ex _) (funext fun σ =>
    ex_tail _ σ _ (fun r => ind (event r)) c h)).trans (ex_const _ c))).trans (ex_const _ c))
theorem meets : Meets S.hidden (S.shielding 1) E 0 0 0 0 where
  lists _ r hr := by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
  complete := by rw [honest_const _ 1 fun _ _ => ind_pos trivial]; simp
  looks := by rw [honest_const _ 0 fun _ _ => ind_neg (lt_irrefl 0)]; simp
  extracts j := by
    rw [Merge.accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _)) ((S.games.acceptE_le_one _).trans ?_)
    rw [extractE_attacker (S.shielding 1) fun _ _ => rfl]
    refine one_le_ex _ fun k _ => le_of_le_of_eq ?_ ((congrArg (ex · _) (runs_ret _ ((), some false) [])).trans (ex_pure _ _)).symm
    refine one_le_ex _ fun g _ => one_le_ex _ fun σ hσ => ?_
    obtain ⟨a, e⟩ := all_signed hσ
    simp only [Merge.step, e]
    refine le_of_le_of_eq ?_ (run_eq j k g _ [] _).symm
    simp [Extractor.winE, valid_eq]
  strong j := forger_zero _ fun k r hr l σ h => by
    have e : r.1.2 = some false := by
      obtain ⟨g, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((congrArg (r ∈ PMF.support ·)
        (runs_draw (Γ := coin) () _ (fun g => .ret (((), g), some false)) [])).mp hr)
      exact congrArg (·.1.2) ((PMF.mem_support_pure_iff _ _).1 ((congrArg (r ∈ PMF.support ·) (runs_ret _ _ _)).mp hr))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    unfold Merge.step Extractor.after
    rw [e]
    rcases c : allSome σ with _ | s
    · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ none l)).trans ((ex_pure _ _).trans ?_))
      simp [winF, valid_eq]
    · refine (run_eq 0 k r.1.1.2 s l fun r => winF (Γ := coin) () (([], r.1), r.2)).trans (if_neg (not_not.2 ?_))
      obtain ⟨h1, h2⟩ := h s c
      rw [distr_draw, PMF.mem_support_bind_iff] at h2
      obtain ⟨a, -, h2⟩ := h2
      rw [distr_ret, PMF.mem_support_pure_iff] at h2
      rw [Option.some.inj h2] at h1 ⊢
      exact h1
theorem spread : KeysSpread S.games 1 0 := fun i => by
  have : {k : coin.PK × coin.SK | ¬ Spread coin 1 k.2 (S.games.msg i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk => hk fun s => by
      change distr (.draw (unif Bool) fun a => .ret (some (some a))) (some s) ≤ _
      rw [distr_draw, bind_apply_ex, ex_bool, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos two_pos]
      rcases s with _ | _ | _ <;> simp [distr_ret, PMF.pure_apply]
  rw [this]; simp
/-- **Witness and control.** All premises of the claim on hidden points hold with no error, at one call and one hidden
point. The inner proof is empty, so the bound fails without the term for the places. -/
theorem places_needed : Meets S.hidden (S.shielding 1) E 0 0 0 0 ∧ (∀ pp pks y, (S.outer pp pks y).Calls (fun _ => true) 1) ∧
    S.honest S.hidden (fun r => 1 < r.byOuter) ≤ 0 ∧
    (∀ j j', statDist (transcript (E j) (attacker (S.shielding 1))) (transcript (E j') (attacker (S.shielding 1))) ≤ 0) ∧
    KeysSpread S.games 1 0 ∧ ¬ (1 : ℕ) * minBits 1 0 (1 / 16) ≤ Real.logb 2 (Fintype.card S.Y) := by
  refine ⟨meets, fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, ?_, fun j j' => ?_, spread, ?_⟩
  · rw [honest_const (fun r => 1 < r.byOuter) 0 fun _ h => ind_neg (not_lt.2 h)]; simp
  · rw [Subsingleton.elim j j', statDist_self]
  · have l2 := Real.log_two_gt_d9
    have a : Real.log ((1 : ℝ) / 16)⁻¹ = 4 * Real.log 2 := by
      rw [show ((1 : ℝ) / 16)⁻¹ = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have b : Real.log (1 - (1 : ℝ) / 16)⁻¹ ≤ (1 - (1 : ℝ) / 16)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have c : Real.binEntropy (1 / 16) / Real.log 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith), Real.binEntropy, a]
      norm_num at b ⊢; linarith
    rw [minBits, min_eq_left (by norm_num)]; simp at c ⊢; linarith
end Places

end LowerBounds.Trapdoor.Inside.Witness
