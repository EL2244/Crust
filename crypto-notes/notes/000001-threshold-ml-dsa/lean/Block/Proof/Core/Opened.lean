import Block.Proof.Core.Seed
import Block.Proof.Core.AlgebraSlots
/-! # The call `opened` -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps} {sid : ℕ} {X : Fin 21 → Fp} {b : F} {t : Vec 6 Fp} {τ : Finset F} {gen : Bool} {sd : LateSeed}

theorem real_opened {p : Public} (h : p.keying sid = some (gen, .seeded sd)) (u : Secrets) :
    real O Q (.opened sid X b t τ) (p, u) =
      let δ := ((u.keying sid).total u.s).openedCheck gen (O (.weights (label sid) sd)) (O (.expandA sd.rho)) X b t
      PMF.pure (some δ, p.finish sid gen (Cancels Q τ δ) sd b t, u) := by
  simp only [real, answer, h]; rfl
theorem real_opened_no {p : Public} (h : ∀ g y, p.keying sid ≠ some (g, .seeded y)) (u : Secrets) :
    real O Q (.opened sid X b t τ) (p, u) = PMF.pure (none, p, u) := by
  simp only [real, answer]; rfl
theorem both_opened_no {J : Joint} (h : ∀ g y, J.p.keying sid ≠ some (g, .seeded y)) :
    both O Q (.opened sid X b t τ) J = PMF.pure (none, J) := by
  simp only [both_eq, simulate]; exact PMF.pure_map ..
/-- The returned values are true. -/
def Joint.True (J : Joint) (O : Table) (sid : ℕ) (gen : Bool) (sd : LateSeed) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : Prop :=
  X = (J.n.keying sid).X (O (.weights (label sid) sd)) ∧ (gen → b = bitsOf (J.n.keying sid).b ∧ t = (J.n.keying sid).t)
theorem finish_false (p : Public) {ok : Prop} (h : ¬ ok) : p.finish sid gen ok sd b t = p.stage sid gen .ended :=
  if_neg fun c => h c.1
theorem both_opened_ok {J : Joint} (h : J.p.keying sid = some (gen, .seeded sd)) (ok : J.True O sid gen sd X b t) :
    both O Q (.opened sid X b t τ) J = PMF.pure (some 0, ⟨J.p.finish sid gen (Cancels Q τ 0) sd b t, J.n, J.s, J.box⟩) := by
  unfold Joint.True at ok
  simp only [both_eq, simulate, h, srv_bind]
  rw [srv_via, PMF.pure_bind]
  simp only [srv_checkValue, if_pos ok, PMF.pure_map, PMF.pure_bind, and_iff_right ok, srv_pure]
theorem both_opened_bad {J : Joint} (h : J.p.keying sid = some (gen, .seeded sd)) (ok : ¬ J.True O sid gen sd X b t) :
    both O Q (.opened sid X b t τ) J = (unif F).map fun δ => (some δ, ⟨J.p.stage sid gen .ended, J.n, J.s, J.box⟩) := by
  unfold Joint.True at ok
  simp only [both_eq, simulate, h, srv_bind]
  rw [srv_via, PMF.pure_bind]
  simp only [srv_checkValue, if_neg ok, PMF.bind_map, PMF.map_bind, finish_false _ fun c : _ ∧ Cancels Q τ 0 => ok c.1]
  exact congrArg (PMF.bind _) (funext fun δ => PMF.pure_map ..)
/-- Before a key is kept there is no batch. -/
theorem Joint.Facts.no_batch {J : Joint} (F : J.Facts O Q) (h : J.p.key = none) (j : ℕ) : J.p.batch j = none := by
  rcases hb : J.p.batch j with _ | ⟨old, k, pub, s⟩
  · rfl
  · obtain ⟨g', ho⟩ := (F.batch j old k pub s hb).1
    have := F.kept old g' _ ho (.inr rfl)
    rw [h] at this; cases this
theorem Joint.plus_keying (J : Joint) (p χ ν i) : (J.plus O χ ν).keying i = (Joint.plus O ⟨p, J.n, J.s, J.box⟩ χ ν).keying i :=
  .trans (b := J.keying O χ i (ν i).1) rfl rfl
theorem Joint.Facts.agree_finish {J : Joint} (F : J.Facts O Q) (h : J.p.keying sid = some (gen, .seeded sd)) (ok : Prop) (χ ν) :
    Agree (J.p.finish sid gen ok sd b t) (J.plus O χ ν) (Joint.plus O ⟨J.p.finish sid gen ok sd b t, J.n, J.s, J.box⟩ χ ν) := by
  unfold Public.finish
  split_ifs with c g
  · have nob (j) := F.no_batch ((F.gen sid _ (g ▸ h)).2.2.2.2 (by simp)) j
    exact ⟨.trans (b := J.s) rfl rfl, fun _ g _ => (J.plus_keying ..).subst (motive := Keying.Same g _) (.rfl' ..),
      fun j _ m => (nomatch (nob j).symm.trans m), fun _ _ _ => congrArg (·.wide) (J.plus_keying ..)⟩
  all_goals exact .rfl' ..

theorem couples_opened : Couples O Q (.opened sid X b t τ) := fun J F ν G fair => by
  by_cases act : ∃ g y, J.p.keying sid = some (g, .seeded y)
  swap
  · push Not at act
    exact couples_of_refused O Q J ν fair none (real_opened_no act) (both_opened_no act)
  obtain ⟨gen, sd, h⟩ := act
  obtain rfl := F.seeded sid gen sd h
  let x := J.n.keying sid; let g := O (.weights (label sid) x.sd)
  have form (χ a ρ) : (((J.plus O χ (update ν sid (a, ρ))).keying sid).total (J.plus O χ (update ν sid (a, ρ))).s).openedCheck gen g
      (O (.expandA x.sd.rho)) X b t = ∑ ι, a.2.1 ι * (group (x.X g) ι - group X ι) +
        if gen then a.2.2.2.1 * (bitsOf x.b - b) + ∑ j, a.2.2.2.2 j * (slotsAt x.t j - slotsAt t j) else 0 := by
    simp only [Keying.openedCheck_total, Joint.plus, update_self, x, g, Joint.keying_X]
    cases gen
    · simp only [Bool.false_eq_true, if_false, Joint.keying]
    · simp only [F.masked h, (F.gen sid _ h).2.1]; simp only [Joint.keying]
  simp only [Call.sid]
  by_cases ok : J.True O sid gen x.sd X b t
  · rw [both_opened_ok h ok, mean_pure]
    refine le_trans (le_of_eq ?_) ((le_after O fair ν sid _).trans le_self_add)
    refine congrArg _ (funext fun e => ?_)
    have zero : (((J.plus O e.1 (update ν sid e.2)).keying sid).total (J.plus O e.1 (update ν sid e.2)).s).openedCheck gen g
        (O (.expandA x.sd.rho)) X b t = 0 := by
      rw [form e.1 e.2.1 e.2.2, ok.1]
      cases gen
      · simp [x, g]
      · simp [x, g, (ok.2 rfl).1, (ok.2 rfl).2]
    rw [real_opened h, mean_pure, zero]
    exact fair.agree _ _ _ _ (F.agree_finish h _ _ _)
  · rw [both_opened_bad h ok, mean_map]
    refine le_trans ?_ (add_le_add (mean_mono _ fun δ _ => le_after O fair ν sid _) le_rfl)
    have main := false_check (Q := Q) (K := KeyingKeys) (R := (Fin 982 → Moulin.F) × (Slot → Keys AttemptRow)) τ
      (fun _ a => ∑ ι, a.2.1 ι * (group (x.X g) ι - group X ι) +
        if gen then a.2.2.2.1 * (bitsOf x.b - b) + ∑ j, a.2.2.2.2 j * (slotsAt x.t j - slotsAt t j) else 0)
      (fun χ a b => by split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib] <;> ring)
      (fun χ c a => by
        split_ifs <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc, mul_zero])
      (fun _ => False) (fun χ _ => ?_)
      (fun e => mean (real O Q (.opened sid X b t τ) (J.p, J.plus O e.1 (update ν sid e.2))) G) (fun _ => mean_le_one _ fair.le)
      (fun δ χ ρ => G (some δ, J.p.stage sid gen .ended, J.plus O χ (update ν sid (0, ρ)))) (fun _ _ _ => fair.le _)
      (fun χ a ρ n => ?_) no_key
    · have same (δ) (e : Moulin.F × Noise) : G (some δ, J.p.stage sid gen .ended, J.plus O e.1 (update ν sid (0, e.2.2))) =
          G (some δ, J.p.stage sid gen .ended, J.plus O e.1 (update ν sid e.2)) :=
        fair.agree _ _ _ _ (agree_done J _ _ ν (update_self ..) (.inr rfl) _ _ _)
      simp only [same] at main
      exact main.trans (by simp only [cost, h, add_zero]; rfl)
    · by_cases e : X = x.X g
      · obtain ⟨rfl, n⟩ := Classical.not_imp.1 fun c => ok ⟨e, c⟩
        by_cases eb : b = bitsOf x.b
        · obtain ⟨j, hj⟩ := not_forall.1 fun c => n ⟨eb, (slotsAt_eq_iff.1 c).symm⟩
          exact ⟨(0, 0, 0, 0, Pi.single j 1), by simpa [Pi.single_apply] using hj⟩
        · exact ⟨(0, 0, 0, 1, 0), by simpa [sub_eq_zero] using Ne.symm eb⟩
      · obtain ⟨ι, hι⟩ := not_forall.1 fun c => e ((group_eq_iff (n := 7) (by norm_num)).1 c).symm
        exact ⟨(0, Pi.single ι 1, 0), by simpa [Pi.single_apply] using hι⟩
    · simp only [real_opened h, mean_pure]
      rw [form, finish_false _ n]
      exact fair.agree _ _ _ _ (agree_done J _ χ ν (update_self ..) (.inr rfl) _ _ _)

theorem keeps_opened : Keeps O Q (.opened sid X b t τ) := fun J F r m => by
  by_cases act : ∃ g y, J.p.keying sid = some (g, .seeded y)
  swap
  · push Not at act
    rw [both_opened_no act] at m; cases (PMF.mem_support_pure_iff _ _).1 m
    exact ⟨F, le_of_eq (by simp only [cost]; exact add_zero _)⟩
  obtain ⟨gen, sd, h⟩ := act
  have pay (st k) (hst : st = .kept ∨ st = .ended) :
      budget Q { J.p.stage sid gen st with key := k } + cost Q J.p (.opened sid X b t τ) ≤ budget Q J.p :=
    budget_stage J.p gen _ k (by rcases hst with rfl | rfl <;> cases gen <;> simp only [cost, h, keyingCredit, zero_add, le_refl])
  have bad : Joint.Facts O Q ⟨J.p.stage sid gen .ended, J.n, J.s, J.box⟩ :=
    F.stage h (by simp) J.p.key J.n.guesses (by simp) (.inl ⟨rfl, by simp⟩)
  by_cases ok : J.True O sid gen sd X b t
  · rw [both_opened_ok h ok] at m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    simp only [Public.finish]
    split_ifs with c g
    · subst g
      refine ⟨F.stage h (by simp) _ J.n.guesses (by simp) (.inr ⟨rfl, rfl, _, rfl, ?_⟩), pay _ _ (.inl rfl)⟩
      obtain rfl := F.seeded sid _ sd h
      obtain ⟨-, -, ⟨κ, e⟩, k, -⟩ := F.gen sid _ h
      obtain ⟨rfl, rfl⟩ := ok.2 rfl
      have kept := (accepted_iff _ _).1 (c.2 rfl)
      rw [k, if_pos kept, ← reduceQ_maskedImage F.short (κ := κ) (e ▸ kept.2)]
      simp only [keyOf, e, PK.of]
    · exact ⟨F.stage h (by simp) J.p.key J.n.guesses (by simp) (.inl ⟨rfl, fun e => absurd e g⟩), pay _ _ (.inl rfl)⟩
    · exact ⟨bad, pay _ _ (.inr rfl)⟩
  · rw [both_opened_bad h ok] at m
    obtain ⟨δ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exact ⟨bad, pay _ _ (.inr rfl)⟩

theorem steady_opened : Steady O Q (.opened sid X b t τ) := fun p u u' a G fair => by
  by_cases act : ∃ g y, p.keying sid = some (g, .seeded y)
  swap
  · push Not at act
    rw [real_opened_no act, real_opened_no act, mean_pure, mean_pure]; exact fair.agree _ _ _ _ a
  obtain ⟨gen, sd, h⟩ := act
  obtain ⟨e₁, e₂, -, -, e₅, e₆, e₇⟩ := a.keying sid _ h
  have Y (g) : (u.keying sid).X g = (u'.keying sid).X g := funext fun l => by simp only [Keying.X, e₁, e₂]
  have δ (g A) : ((u.keying sid).total u.s).openedCheck gen g A X b t = ((u'.keying sid).total u'.s).openedCheck gen g A X b t := by
    simp only [Keying.openedCheck_total, a.s, e₆, e₇, Y]
    cases gen
    · simp only [Bool.false_eq_true, if_false]
    · rw [e₅ rfl]
  simp only [real_opened h, mean_pure, δ, Public.finish]
  split_ifs
  exacts [fair.agree _ _ _ _ (a.stage h (.inr (.inl rfl)) _), fair.agree _ _ _ _ (a.stage h (.inr (.inl rfl)) _),
    fair.agree _ _ _ _ (a.stage h (.inr (.inr rfl)) p.key)]
theorem step_opened : Step (.opened sid X b t τ) := fun _ _ => ⟨couples_opened, keeps_opened, steady_opened⟩
end Block.Core
