import LowerBounds.Trapdoor.Mldsa.Witness.List
/-! # A short inner proof at ML-DSA-65

The selector sends one signature of `u`, at a position that the set-up names. For every hash function and ExpandA it meets
the premises of `LowerBounds.Trapdoor.Statement` in a class of programs whose outcome does not depend on that position. The
class is made for the purpose: it leaves out the attacker that always sends one signer's signature and the decoder that
copies the inner proof, and its only forgers are the two written ones. The proof has 26,472 bits in all, so at two
signers and under the zero matrix the premises of `Mldsa65TrapdoorClaim` hold together with `ρ = 1/2`, and
`Mldsa65Claim` is false without its premise on hiding. -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa.Witness.Selector
open Classical Function Common
open scoped ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) {u : ℕ} (msg : Fin u → Bytes) (p₀ : Fin u)

/-- The string spells a valid signature of the signer at the position `p`. -/
def fits (pks : Fin u → (mldsa H expandA full L).PK) (p : Fin u) (o : Option (Str 3309)) : Prop :=
  ∃ y, o = some y ∧ valid (Γ := mldsa H expandA full L) (pks p) (msg p) (spelled y) = 1
/-- The set-up names a position, `p₀` in the real game, and the inner proof is the signature at that position. -/
abbrev merge : Merge (mldsa H expandA full L) u where
  msg := msg
  X := Empty
  A _ := Unit
  oracle := Env.closed
  PP := Fin u
  setup _ := .ret p₀
  Y := Str 3309
  inner p _ σ := PMF.pure (bytes (σ p))
  Out := Str 3309
  outer _ _ y := .ret y
  verify p pks o := .ret (fits H expandA full L msg pks p o)
/-- The extractor plants its target and copies the signature. -/
abbrev plant (j : Fin u) : Extractor (merge H expandA full L msg p₀) j :=
  ⟨Unit, fun _ _ => .ret (j, ()), fun x => x.elim, fun _ o => .ret (o.elim blank spelled)⟩
/-- The chance that a program's output is accepted at the position `p`. -/
def ok (k : Fin u → (mldsa H expandA full L).PK × (mldsa H expandA full L).SK) (p : Fin u)
    (a : Prog Empty (fun _ => Unit) (Option (Str 3309))) : ℝ≥0∞ :=
  ex (distr a) fun o => ind (fits H expandA full L msg (pub k) p o)
/-- The programs whose outcome does not depend on the position. -/
def blind : Efficient (merge H expandA full L msg p₀) where
  test χ := ∀ k p p', χ (k, p) = χ (k, p')
  attacker B := ∀ k ∈ (keys _ u).support, ∀ p p', ok H expandA full L msg k p (B (k, p)) = ok H expandA full L msg k p' (B (k, p'))
  extractor {j} E := E = plant H expandA full L msg p₀ j
  forger B := ∃ j, B = (plant H expandA full L msg p₀ j).quiet ∨ B = (plant H expandA full L msg p₀ j).forger
  decoder j d := ∀ k p p', (merge H expandA full L msg p₀).missTest j d (k, p) =
    (merge H expandA full L msg p₀).missTest j d (k, p')

theorem ex_on {α : Type} (q : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x ∈ q.support, F x = G x) : ex q F = ex q G :=
  tsum_congr fun x => by
    by_cases c : q x = 0
    · rw [c, zero_mul, zero_mul]
    · rw [h x c]

theorem accept_eq (B : (merge H expandA full L msg p₀).Attacker) : (merge H expandA full L msg p₀).acceptE B =
    ex (keys _ u) fun k => ok H expandA full L msg k p₀ (B (k, p₀)) := by
  refine (ex_bind _ _ _).trans ((ex_pure () _).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun k => ?_))))
  refine (ex_map _ _ _).trans ((ex_pure (p₀, ()) _).trans ?_)
  refine (congrArg (· True) ((distr_eq ((B (k, p₀)).bind _)).symm.trans (distr_bind _ _))).trans ?_
  refine (Inside.true_eq_ex _).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun o => ?_)))
  exact (congrArg (ex · ind) (distr_ret _)).trans (ex_pure _ _)
theorem runs_rest (j : Fin u) (sk) (a : Prog Empty (fun _ => Unit) (Option (Str 3309))) (l) :
    runs (Γ := mldsa H expandA full L) sk ((plant H expandA full L msg p₀ j).rest a ()) l =
      (distr a).map fun o => (o.elim blank spelled, l) := by
  induction a with
  | ret a => rw [distr_ret, PMF.pure_map]; exact runs_ret ..
  | draw q k ih => rw [distr_draw, PMF.map_bind]; exact (runs_draw ..).trans (congrArg _ (funext ih))
  | ask x _ _ => exact x.elim
theorem first_eq (j : Fin u) (k) : (plant H expandA full L msg p₀ j).first k = PMF.pure ((j, ()), []) := runs_ret ..

variable {η : ℝ} (h : GivesUp H expandA L η)
include h
/-- The honest attacker is accepted exactly if all signers sign, at each position. -/
theorem ok_honest {k} (hk : k ∈ (keys _ u).support) (p : Fin u) :
    ok H expandA full L msg k p ((merge H expandA full L msg p₀).honest (k, p)) =
      ex (each u ((merge H expandA full L msg p₀).signs (k, p₀))) fun σ => ind (allSome σ).isSome := by
  have hs := signs_claim H expandA full L η h
  have e : (merge H expandA full L msg p₀).honest (k, p) = .draw ((merge H expandA full L msg p₀).trial (k, p))
      ((merge H expandA full L msg p₀).give p (pub k)) :=
    congrArg (Prog.draw _) (funext fun t => by rcases t with _ | ⟨σ, y⟩ <;> rfl)
  rw [ok, e, distr_draw, ex_bind, Merge.ex_trial]
  refine ex_on _ fun σ hσ => ?_
  unfold Merge.step
  rcases c : allSome σ with _ | s
  · exact (ex_pure _ _).trans ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans
      ((ind_neg fun ⟨_, e, _⟩ => by cases e).trans (ind_neg (by simp)).symm)))
  · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans
      ((ind_pos ⟨_, rfl, ?_⟩).trans (ind_pos rfl).symm))))
    have m := Inside.Witness.mem_each hσ p
    rw [Merge.allSome_get c p] at m
    rw [spelled_bytes H expandA full L m]
    exact (hs (k p) (Inside.Witness.mem_each hk p) (msg p)).2 _ m

theorem complete : 1 - u * η ≤ (merge H expandA full L msg p₀).accept (merge H expandA full L msg p₀).honest := by
  have hs := signs_claim H expandA full L η h
  obtain ⟨k₀, hk₀⟩ := (distr (mldsa H expandA full L).keygen).support_nonempty
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans (hs k₀ hk₀ []).1
  have key : 1 ≤ (merge H expandA full L msg p₀).acceptE (merge H expandA full L msg p₀).honest + u * ENNReal.ofReal η := by
    rw [accept_eq, ← ex_const (keys _ u) (_ * _), ← ex_add]
    refine Inside.Witness.one_le_ex _ fun k hk => ?_
    rw [ok_honest H expandA full L msg p₀ h hk]
    calc (1 : ℝ≥0∞) ≤ ex (each u ((merge H expandA full L msg p₀).signs (k, p₀))) fun σ =>
          ind (allSome σ).isSome + ∑ i, ind (σ i = none) :=
          Inside.Witness.one_le_ex _ fun σ _ => by
            rcases c : allSome σ with _ | s
            · have : ∃ i ∈ Finset.univ, σ i = none := by
                by_contra n
                rw [allSome, dif_pos fun i => Option.isSome_iff_ne_none.2 fun e => n ⟨i, Finset.mem_univ i, e⟩] at c
                cases c
              exact le_add_left ((ind_pos this).ge.trans (ind_exists_mem_le _ _))
            · exact le_add_right (ind_pos rfl).ge
      _ ≤ _ := by
          rw [ex_add, ex_sum]
          refine add_le_add le_rfl ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal η) fun i _ => ?_).trans (le_of_eq ?_))
          · exact (ex_each_at u _ i fun o => ind (o = none)).trans_le ((Inside.apply_eq_ind _ _).symm.trans_le
              ((ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le
                (ENNReal.ofReal_le_ofReal (hs (k i) (Inside.Witness.mem_each hk i) (msg i)).1)))
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have t := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((merge H expandA full L msg p₀).acceptE_le_one (merge H expandA full L msg p₀).honest)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, by finiteness⟩) key
  rw [ENNReal.toReal_add t (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ← Merge.accept_eq] at this
  simp at this; linarith

theorem ok_tested (χ : (merge H expandA full L msg p₀).View → PMF Bool) {k} (hk : k ∈ (keys _ u).support) (p : Fin u) :
    ok H expandA full L msg k p ((merge H expandA full L msg p₀).tested χ (k, p)) = χ (k, p) true *
      ex (each u ((merge H expandA full L msg p₀).signs (k, p₀))) fun σ => ind (allSome σ).isSome := by
  have e : (merge H expandA full L msg p₀).tested χ (k, p) =
      .draw (χ (k, p)) fun b => if b then (merge H expandA full L msg p₀).honest (k, p) else .ret none := rfl
  rw [← ok_honest H expandA full L msg p₀ h hk p, e, ok, distr_draw, ex_bind, ex_bool, if_pos rfl, if_neg Bool.false_ne_true,
    distr_ret, ex_pure, ind_neg (fun ⟨_, e, _⟩ => by cases e), mul_zero, add_zero]
  rfl

theorem premises : Premises (blind H expandA full L msg p₀) (plant H expandA full L msg p₀) (u * η) 0 0 where
  closed :=
    { honest := fun k hk p p' => by rw [ok_honest H expandA full L msg p₀ h hk, ok_honest H expandA full L msg p₀ h hk]
      tested := fun χ c k hk p p' => by
        rw [ok_tested H expandA full L msg p₀ h χ hk, ok_tested H expandA full L msg p₀ h χ hk, c k p p']
      negate := fun χ c k p p' => by simp only [negate, c k p p']
      missTest := fun _ _ c => c
      quiet := fun {j} _ c => ⟨j, .inl (by rw [c])⟩
      forger := fun {j} _ c => ⟨j, .inr (by rw [c])⟩ }
  efficient _ := rfl
  complete := complete H expandA full L msg p₀ h
  extracts j B hB := by
    rw [Merge.accept_eq, accept_eq, Extractor.extract_eq, sub_zero, ex_on _ fun k hk => hB k hk p₀ j]
    refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _)) (ex_mono _ fun k => ?_)
    rw [first_eq, ex_pure, runs_rest]
    refine le_of_le_of_eq (ex_mono _ fun o => ?_) (ex_map _ _ _).symm
    by_cases g : fits H expandA full L msg (pub k) j o
    · obtain ⟨y, rfl, hy⟩ := g
      refine (ind_le_one _).trans (Eq.ge ((if_pos (by simp)).trans ?_))
      dsimp only [Option.elim]
      exact hy
    · exact (ind_neg g).le.trans zero_le
  strong B hB := by
    obtain ⟨j, rfl | rfl⟩ := hB
    · rw [suf_eq]
      refine (congrArg ENNReal.toReal (Inside.Witness.ex_zero _ fun c _ => ?_)).le
      refine (congrArg (ex · _) (runs_draw _ (keys _ u) (fun _ => .ret (msg j, blank)) [])).trans ((ex_bind _ _ _).trans
        (Inside.Witness.ex_zero _ fun _ _ => (congrArg (ex · _) (runs_ret ..)).trans ((ex_pure _ _).trans ?_)))
      exact (if_pos (by simp)).trans (blank_invalid ..)
    · refine Inside.Witness.forger_zero _ fun k r hr l σ h => ?_
      rw [first_eq, PMF.mem_support_pure_iff] at hr
      subst hr
      unfold Merge.step
      rcases e : allSome σ with _ | s
      · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ blank l)).trans ((ex_pure _ _).trans ?_))
        unfold winF; split_ifs
        exacts [rfl, blank_invalid ..]
      · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ?_)
        refine (congrArg (ex · _) (runs_rest H expandA full L msg p₀ j (k j).2 (.ret (some (bytes (s j)))) l)).trans
          ((ex_map _ _ _).trans ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans ?_)))
        dsimp only [Option.elim]
        rw [spelled_bytes H expandA full L (h s e).2]
        exact if_neg (not_not.2 (h s e).1)

omit h in
/-- **Witness and control.** At two signers, under the zero matrix and for every hash, the selector meets all premises of
`Mldsa65TrapdoorClaim` at `ρ = 1/2`, each fixed guess is a decoder of its class, and the proof is shorter than
`Mldsa65Claim` allows for set-ups that hide the signer. -/
theorem selector_65 (msg : Fin 2 → Bytes) : ∃ δ : ℝ,
    Premises (blind H (fun _ => 0) full 1024 msg 0) (plant H (fun _ => 0) full 1024 msg 0) δ 0 0 ∧ δ + 0 + 0 ≤ 1 / 2 ^ 20 ∧
    (∀ j s, (blind H (fun _ => 0) full 1024 msg 0).decoder j fun _ _ => PMF.pure s) ∧
    Real.logb 2 (Fintype.card (merge H (fun _ => 0) full 1024 msg 0).Y) = 1 / 2 * 26472 * (2 : ℕ) ∧
    Real.logb 2 (Fintype.card (merge H (fun _ => 0) full 1024 msg 0).Y) < 25589.95 * (2 : ℕ) := by
  have c : Real.logb 2 (Fintype.card (merge H (fun _ => 0) full 1024 msg 0).Y) = 26472 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow,
      Real.logb_pow]
    simp
  refine ⟨_, premises H _ full 1024 msg 0 (givesUp_1024 H), by norm_num, fun j s k p p' => ?_, by rw [c]; norm_num,
    by rw [c]; norm_num⟩
  simp only [Merge.missTest_eq, Merge.trial_eq, PMF.bind_bind]
  congr 1; funext σ
  rcases allSome σ with _ | t
  · rfl
  · simp only [PMF.pure_map, PMF.pure_bind]

end LowerBounds.Trapdoor.Mldsa.Witness.Selector
