import PackedResponses.Main
/-! # Controls and histories

Each control drops one condition of a claim, and the claim then fails. Two histories of lists meet the premises of Marks. -/
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Witness
open Classical Finset Function Polynomial Real Common ListKey
open scoped ENNReal

theorem real_eq {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} {G : Setting L} {K : Secrets L} {A : Adversary L α}
    {p} (h : ∃ ω, Proof.OnClass G K ω) (e : ∀ ω, Proof.OnClass G K ω → G.play (G.code K ω) A = p) : G.real K A = p :=
  ext_mean fun φ => (mean_bind ..).trans ((mean_congr _ fun ω hω =>
    congrArg (mean · φ) (e ω (given_passes (Proof.event_ne_zero h) hω))).trans (mean_const _ _))
theorem point_one {P : Type} [Fintype P] {ρ : Row P} (a : ρ.Sets → ρ.Low) {l : P} {U₀ : ρ.Sets} (h₀ : l ∉ U₀.1)
    (h : ∀ U : ρ.Sets, l ∉ U.1 → U = U₀) (t) : ρ.point a l t =
      ∑ s, (ρ.ell s).eval (ρ.num l) * ((ρ.phi s U₀).eval (ρ.num l) * entry (a U₀) (t * ρ.k + s)) := sum_congr rfl fun s _ => by
  rw [sum_eq_single_of_mem U₀ (mem_filter.2 ⟨mem_univ _, h₀⟩) fun U hU ne => absurd (h U (mem_filter.1 hU).2) ne]
theorem ell_one {P : Type} {ρ : Row P} (s : Fin ρ.k) (h : ∀ s', s' = s) : ρ.ell s = 1 := by
  rw [Row.ell, show (univ : Finset (Fin ρ.k)) = {s} from eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => h x⟩,
    Lagrange.basis_singleton]
theorem pure_inj {β : Type} {a b : β} (e : (pure a : PMF β) = pure b) : a = b :=
  (PMF.mem_support_pure_iff b a).1 (by rw [← Proof.pure_eq, ← e]; exact (PMF.mem_support_pure_iff a a).2 rfl)

/-! ## A universe of f + 1 members shows a nonce -/
abbrev row2 : Row (Fin 2) := ⟨1, 1, 33091, 35, 1, by norm_num, by norm_num, fun i => (i.val + 1 : ℕ), fun _ => 0⟩
abbrev lab2 : Labels row2 :=
  { Cls := Unit, Lab := Unit, Mask := Unit, workers := fun W => W = univ, W := fun _ => univ, O := fun _ => univ,
    cls := fun _ _ => (), c := fun _ => 0, mask := fun _ => (), many := by rintro _ rfl; simp }
abbrev set2 : Setting lab2 := ⟨∅, ⟨{0}, rfl⟩, empty_subset _, 0, univ, by simp, 0⟩
def key2 (a : ℤ) : Secrets lab2 := ⟨0, 0, fun t _ => if t.1 = 0 then a else -a⟩
/-- Both workers respond, and the adversary takes the cover off the point of worker 0. -/
def unlock : Adversary lab2 (ZMod 33091) := do
  let a ← call (.respond () 0); let b ← call (.respond () 1)
  pure (match a, b with | some a, some b => (a.2.2 - b.2.1 0) ⟨0, by decide⟩ | _, _ => 0)
theorem only (i : Fin 2) (U : row2.Sets) (h : i ∉ U.1) : U = ⟨{i + 1}, rfl⟩ := by revert i U; decide
theorem unlock_real (a : ℤ) : set2.real (key2 a) unlock =
    pure ((row2.phi 0 ⟨{1}, rfl⟩).eval (row2.num 0) * a, [((), 1), ((), 0)]) := by
  have p : set2.Passes [] (.respond () 0) ∧ set2.Passes [((), 0)] (.respond () 1) := by simp [Setting.Passes, Labels.Ok]
  have cl ω i : (set2.mix ω).classOf i () = ω.piece i () ⟨{i + 1}, rfl⟩ := by
    rw [Streams.classOf, sum_eq_single_of_mem ⟨{i + 1}, rfl⟩ (mem_filter.2 ⟨mem_univ _, by revert i; decide⟩)
      fun U hU ne => absurd (only i U (mem_filter.1 hU).2) ne, Proof.piece_mix, if_pos (empty_subset _)]
  refine real_eq ⟨(fun i _ _ => res _ ((key2 a).y (i, ())), 0), fun t _ => by rw [cl]⟩ fun ω hω => ?_
  have h := hω (0, ()) (mem_univ _)
  simp only [Proof.play_eq, unlock, lawWith_seq, lawWith_call, lawWith_pure, Proof.host, Proof.pure_eq, PMF.pure_bind, Proof.nx,
    Proof.wrap, Setting.next, if_pos p.1, if_pos p.2, Setting.code, Streams.response, Streams.locked]
  congr 2
  rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton, if_pos (by decide), add_sub_cancel_right,
    point_one _ (by decide) (only 0), Fin.sum_univ_one, ell_one _ fun _ => Subsingleton.elim _ _, eval_one,
    one_mul, Proof.sums_hidden _ _ _ (empty_subset _), zero_scale, sub_zero,
    show (univ : Finset (Fin 2)) \ {0 + 1} = {0} by decide, sum_singleton, ← cl, ← h]
  rfl
/-- **Control: Simulated needs f + 2 members.** A row with f + 1 members meets all other conditions, and its real game differs from
its ideal game. -/
theorem smallUniverse : (row2.p₁.Coprime row2.p₂ ∧ 2 * (524288 - 196) - 1 ≤ row2.p₁ * row2.p₂ ∧ row2.D.Coprime (row2.p₁ * row2.p₂) ∧
    Injective (Sum.elim row2.num row2.lane) ∧ 0 < row2.k ∧ row2.f + 1 = Fintype.card (Fin 2)) ∧
    ∃ K, set2.Shares K ∧ set2.real K unlock ≠ set2.ideal K unlock := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by
    show Injective (Sum.elim (fun i : Fin 2 => ((i.val + 1 : ℕ) : ZMod 33091)) fun _ : Fin 1 => (0 : ZMod 33091))
    decide +kernel, by norm_num, rfl⟩, by_contra fun c => ?_⟩
  have same a : set2.real (key2 a) unlock = set2.ideal (key2 a) unlock :=
    by_contra fun n => c ⟨_, fun _ _ => by simp [key2], n⟩
  have : set2.shown (key2 1) = set2.shown (key2 0) := funext fun _ => congrArg (fun v => res _ (v + _)) (funext fun _ => by
    simp [key2, Finset.sum_apply])
  have e : set2.ideal (key2 1) unlock = set2.ideal (key2 0) unlock := by simp only [Setting.ideal, this]
  rw [← same, ← same, unlock_real, unlock_real] at e
  have := congrArg Prod.fst (pure_inj e)
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Row.phi, prod_singleton, Lagrange.basisDivisor, eval_mul, eval_C,
    eval_sub, eval_X, mul_eq_zero, inv_eq_zero] at this
  revert this
  decide +kernel

/-- **Control: Lemma 1 needs the width of the first part.** At the width 1,183 in both parts and p = 33,091 the class 0 has at
least twice its share. -/
theorem narrow : (diag 1183 1183 - (1183 ^ 2 : ℝ) • 1).PosSemidef ∧ 2 ≤ classMass 33091 (diag 1183 1183) 0 0 := by
  refine ⟨(Proof.wide_diag (p := 0) le_rfl le_rfl (by norm_num)).1, ?_⟩
  have t0 := Gauss.theta_pos (s := 1183) (by norm_num) 0
  have t1 : Gauss.theta 1183 0 ≤ 7098 := by
    have a := (Gauss.theta_mem (a := 1183) (by norm_num) le_rfl 0).2
    have b := Gauss.delta_lt_one (a := 1183) (by norm_num)
    have c : √(2 * π) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    nlinarith [sqrt_nonneg (2 * π), Gauss.delta_nonneg 1183]
  have m : (∏ _i : Fin (5 * 256), ENNReal.ofReal (1 / Gauss.theta 1183 0)) ≤
      (plain (diag 1183 1183) 0).toOuterMeasure {y | res 33091 y.1 = 0} := by
    rw [Proof.plain_diag (by norm_num) (by norm_num), ← mean_ind]
    refine le_trans (le_of_eq ?_) (mean_ind_mono _ (E := fun y => y.1 = 0) fun y _ h => by rw [h]; funext; simp [res])
    refine Eq.trans ?_ (Gauss.mean_indep₂ (fun _ => gauss 1183) (fun _ => gauss 1183) _).symm
    simp only [mean_const, mean_ind_eq, each_apply, Pi.zero_apply, Gauss.gauss_apply (show (1183 : ℝ) ≠ 0 by norm_num), Gauss.rho]
    simp
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (one_div_pos.2 t0).le, ENNReal.ofReal_le_iff_le_toReal (event_ne_top _ _),
    prod_const, card_univ, Fintype.card_fin] at m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (pow_nonneg (Nat.cast_nonneg _) _))
  rw [show 5 * 256 = 1280 from rfl, ← mul_pow]
  refine le_trans ?_ (le_self_pow₀ (a := (33091 : ℕ) * (1 / Gauss.theta 1183 0)) ?_ (by norm_num)) <;>
    rw [mul_one_div, le_div_iff₀ t0] <;> push_cast <;> linarith

/-- **Control: the index needs the cap.** At J = 2 and p^h = 3/4 a list gets the chance 1/2 alone. -/
theorem overCap : index 2 (3 / 4) 1 = 1 / 2 := by
  have : (1 : ℝ≥0∞) ≤ (2 : ℕ) * (3 / 4) := by
    rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num
  simp only [← mean_ind_eq, index, mean_bind, mean_biased, min_eq_right this]
  simp [mean_unif, ind]
/-- **The share beyond the cap is met with equality,** at J = 3 and r = 1/2: it is 1/4, under J r - 1 = 1/2. -/
theorem shareMet : let E : Fin 3 → Set (Fin 4) := fun ℓ => {0, ℓ.succ}
    (∀ ℓ, ((unif (Fin 4)).toOuterMeasure (E ℓ)).toReal = 1 / 2) ∧
    ((unif (Fin 4)).toOuterMeasure {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'}).toReal = 1 / 4 := by
  intro E
  constructor
  · intro ℓ
    rw [← mean_ind_set, mean_unif, Fin.sum_univ_four]
    fin_cases ℓ <;> simp [E, ind] <;> norm_num
  · rw [show {ω | ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ ω ∈ E ℓ ∧ ω ∈ E ℓ'} = {0} from Set.ext fun ω => by
      simp only [E, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; revert ω; decide,
      PMF.toOuterMeasure_apply_singleton, unif_apply]
    simp

/-! ## Histories of lists -/
/-- Three signers with f = 1: worker 0 is honest, worker 1 is corrupt, and 2 is idle. All lists name one attempt, and J = 2. -/
abbrev key3 : ListKey (Fin 3) ℚ := ⟨Unit, ℕ, 1, 3, 2, 2, {1}, fun i => i.val + 1, fun _ => (univ, {0, 1}), fun _ => univ,
  fun _ => {0, 1}, fun _ => {1, 2}, fun _ => [()], fun _ => 0, fun _ d => d ≠ 9, fun i _ => i ∈ ({0, 1} : Finset (Fin 3))⟩
theorem key3_fits : key3.Fits := ⟨by simp, by simp, by simp, fun a b h => Fin.ext (by simpa using h), by simp,
  fun i x h => ⟨h, by simp [ListKey.Sets]⟩⟩
abbrev lb (d : ℕ) : key3.Label := ⟨d, 0, {0}⟩
/-- **A history that meets the premises of Marks.** Two lists on one attempt open, which is the cap, and the second is released with
no stop. -/
theorem played : key3.Fits ∧ ∃ h m, Run (Λ := key3) h m ∧ Opened h 0 ∧ Opened h 1 ∧ Released h (lb 1) 0 ∧ Unstopped h := by
  have r0 := Run.start (Λ := key3)
  have r1 := Run.step (Λ := key3) (.list 0 0) r0 (by simp [Event.party]) (by simp [Tests])
  have r2 := Run.step (Λ := key3) (.list 2 0) r1 (by simp [Event.party]) (by simp [Tests, ListKey.Sets])
  have r3 := Run.step (Λ := key3) (.close 0 0) r2 (by simp [Event.party]) (by simp [Tests, Event.party, after])
  have r4 := Run.step (Λ := key3) (.list 0 1) r3 (by simp [Event.party]) (by simp [Tests, Event.party, after])
  have r5 := Run.step (Λ := key3) (.list 2 1) r4 (by simp [Event.party]) (by simp [Tests, ListKey.Sets])
  have r6 := Run.step (Λ := key3) (.stage 0 (lb 1)) r5 (by simp [Event.party]) (by simp [Tests, Event.party, after, Meets])
  have r7 := Run.step (Λ := key3) (.tag 2 1 0) r6 (by simp [Event.party]) (by simp [Tests, Meets, ListKey.Sets])
  have r8 := Run.step (Λ := key3) (.respond 0 (lb 1) 0) r7 (by simp [Event.party])
    ⟨by simp [Event.party, after], fun _ l hl => by fin_cases l <;> first | (simp; done) | simp at hl⟩
  refine ⟨key3_fits, _, _, r8, ⟨⟨0, by simp⟩, fun l hl => ?_⟩, ⟨⟨0, by simp⟩, fun l hl => ?_⟩, ⟨⟨0, by simp⟩, fun l hl => ?_⟩,
    fun i lb' h' hs _ => ?_⟩
  iterate 3 fin_cases l <;> first | (simp; done) | simp at hl
  simp only [List.suffix_cons_iff, List.cons.injEq, reduceCtorEq, false_and, false_or, List.suffix_nil, or_false,
    Event.stage.injEq] at hs
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hs
  exact ⟨⟨0, by simp⟩, fun l hl => by fin_cases l <;> first | (simp; done) | simp at hl⟩
/-- **Control: Marks needs the stop.** If a Stage holds the true coin early, a list that no honest approver approved is released. -/
theorem earlyCoin : ∃ h m, Run (Λ := key3) h m ∧ Released h (lb 9) 0 ∧ ∀ v, ¬ key3.approves v 9 := by
  have r0 := Run.start (Λ := key3)
  have r1 := Run.step (Λ := key3) (.list 0 9) r0 (by simp [Event.party]) (by simp [Tests])
  have r2 := Run.step (Λ := key3) (.stage 0 (lb 9)) r1 (by simp [Event.party]) (by simp [Tests, Event.party, after, Meets])
  have r3 := Run.step (Λ := key3) (.tag 2 9 0) r2 (by simp [Event.party]) (by simp [Tests, Meets, ListKey.Sets])
  have r4 := Run.step (Λ := key3) (.respond 0 (lb 9) 0) r3 (by simp [Event.party])
    ⟨by simp [Event.party, after], fun _ l hl => by fin_cases l <;> first | (simp; done) | simp at hl⟩
  exact ⟨_, _, r4, ⟨⟨0, by simp⟩, fun l hl => by fin_cases l <;> first | (simp; done) | simp at hl⟩, by simp⟩
/-- Two signers with f = 1, so with no honest majority. -/
abbrev key2' : ListKey (Fin 2) ℚ := ⟨Unit, Unit, 1, 2, 2, 1, {1}, fun i => i.val + 1, fun _ => (univ, univ), fun _ => univ,
  fun _ => univ, fun _ => univ, fun _ => [()], fun _ => 0, fun _ _ => True, fun _ _ => True⟩
/-- **Control: Marks needs T ≥ 2 f + 1.** Two signers with f = 1 meet all other conditions, and a release lies on a false coin. -/
theorem falseCoin : (#key2'.C ≤ key2'.f ∧ key2'.f < key2'.T₀ ∧ Injective key2'.num ∧ (∀ d, (key2'.coin d).degree ≤ key2'.f) ∧
    ∀ i x, key2'.holds i x → i ∈ (key2'.home x).2 ∧ key2'.Sets (key2'.home x).1 (key2'.home x).2) ∧
    ∃ h m lb, Run (Λ := key2') h m ∧ Released h lb 0 ∧ lb.κ ≠ key2'.coin lb.d := by
  refine ⟨⟨by simp, by simp, fun a b h => Fin.ext (by simpa using h), by simp, fun i x _ => ⟨by simp, by simp [ListKey.Sets]⟩⟩, ?_⟩
  have r0 := Run.start (Λ := key2')
  have r1 := Run.step (Λ := key2') (.list 0 ()) r0 (by simp [Event.party]) (by simp [Tests])
  have r2 := Run.step (Λ := key2') (.stage 0 ⟨(), X - Polynomial.C 1, {0}⟩) r1 (by simp [Event.party])
    ⟨.inl ⟨by simp [Event.party, after], (degree_X_sub_C 1).le, by simp⟩, by simp [Event.party, after]⟩
  have r3 := Run.step (Λ := key2') (.respond 0 ⟨(), X - Polynomial.C 1, {0}⟩ 0) r2 (by simp [Event.party]) ⟨by simp [Event.party, after], by simp⟩
  exact ⟨_, _, ⟨(), X - Polynomial.C 1, {0}⟩, r3, ⟨⟨0, by simp⟩, fun l hl => by fin_cases l <;> first | (simp; done) | simp at hl⟩, X_sub_C_ne_zero (1 : ℚ)⟩
end PackedResponses.Witness
