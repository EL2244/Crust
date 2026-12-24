import LowerBounds.Trapdoor.Mldsa.Witness.Zero
import LowerBounds.Trapdoor.Inside.Witness.Toys
/-! # A finite inner proof at ML-DSA-65

The plain list of signatures in the standard's encoding meets the premises of `LowerBounds.Trapdoor.Statement` against every
test, attacker and decoder, for every hash function and ExpandA. Its only error is the chance that a call gives up, and
it has 26,472 bits a signer. Under the zero matrix that error is small enough for `Mldsa65Claim`, whose bound of
25,589.95 bits a signer is then met within 3.5%. -/
noncomputable section
namespace LowerBounds.Trapdoor.Mldsa.Witness
open Classical Function Common
open scoped ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) {u : ℕ} (msg : Fin u → Bytes)

/-- All listed strings spell valid signatures. -/
def good (pks : Fin u → (mldsa H expandA full L).PK) (o : Option (Fin u → Str 3309)) : Prop :=
  ∃ y, o = some y ∧ ∀ i, valid (Γ := mldsa H expandA full L) (pks i) (msg i) (spelled (y i)) = 1
/-- The list: the inner proof is the signatures, the outer proof passes it on, and the verifier checks each. -/
abbrev list : Merge (mldsa H expandA full L) u where
  msg := msg
  X := Empty
  A _ := Unit
  oracle := Env.closed
  PP := Unit
  setup _ := .ret ()
  Y := Fin u → Str 3309
  inner _ _ σ := PMF.pure fun i => bytes (σ i)
  Out := Fin u → Str 3309
  outer _ _ y := .ret y
  verify _ pks o := .ret (good H expandA full L msg pks o)
/-- A string that no key accepts. -/
def blank : Sig := ⟨[], 0, fun _ => false⟩
/-- The extractor copies the signature of `j`. -/
abbrev copy (j : Fin u) : Extractor (list H expandA full L msg) j :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ o => .ret (o.elim blank fun y => spelled (y j))⟩
/-- All tests, attackers and decoders, with these extractors and their forgers. -/
def all : Efficient (list H expandA full L msg) where
  test _ := True
  attacker _ := True
  extractor {j} E := E = copy H expandA full L msg j
  forger B := ∃ j, B = (copy H expandA full L msg j).quiet ∨ B = (copy H expandA full L msg j).forger
  decoder _ _ := True

theorem blank_invalid (pk) (m : Bytes) : valid (Γ := mldsa H expandA full L) pk m blank = 0 := by
  refine (congrArg (fun p => distr p True) (verify_eq H expandA full L pk m blank)).trans ?_
  rw [distr_ret, PMF.pure_apply, if_neg]
  intro e
  have := congrArg List.length (of_eq_true e.symm).1.2
  rw [length_take48] at this; cases this
theorem accept_eq (B : (list H expandA full L msg).Attacker) : (list H expandA full L msg).acceptE B =
    ex (keys _ u) fun k => ex (distr (B (k, ()))) fun o => ind (good H expandA full L msg (pub k) o) := by
  refine (ex_bind _ _ _).trans ((ex_pure () _).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun k => ?_))))
  refine (ex_map _ _ _).trans ((ex_pure ((), ()) _).trans ?_)
  refine (congrArg (· True) ((distr_eq ((B (k, ())).bind _)).symm.trans (distr_bind _ _))).trans ?_
  refine (Inside.true_eq_ex _).trans ((ex_bind _ _ _).trans (congrArg (ex _) (funext fun o => ?_)))
  exact (congrArg (ex · ind) (distr_ret _)).trans (ex_pure _ _)
theorem runs_rest (j : Fin u) (sk) (p : Prog Empty (fun _ => Unit) (Option (Fin u → Str 3309))) (l) :
    runs (Γ := mldsa H expandA full L) sk ((copy H expandA full L msg j).rest p ()) l =
      (distr p).map fun o => (o.elim blank fun y => spelled (y j), l) := by
  induction p with
  | ret a => rw [distr_ret, PMF.pure_map]; exact runs_ret ..
  | draw q k ih => rw [distr_draw, PMF.map_bind]; exact (runs_draw ..).trans (congrArg _ (funext ih))
  | ask x _ _ => exact x.elim
theorem first_eq (j : Fin u) (k) : (copy H expandA full L msg j).first k = PMF.pure (((), ()), []) := runs_ret ..

theorem complete {η : ℝ} (h : GivesUp H expandA L η) :
    1 - u * η ≤ (list H expandA full L msg).accept (list H expandA full L msg).honest := by
  have hs := signs_claim H expandA full L η h
  obtain ⟨k₀, hk₀⟩ := (distr (mldsa H expandA full L).keygen).support_nonempty
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans (hs k₀ hk₀ []).1
  have key : 1 ≤ (list H expandA full L msg).acceptE (list H expandA full L msg).honest + u * ENNReal.ofReal η := by
    rw [accept_eq, ← ex_const (keys _ u) (_ * _), ← ex_add]
    refine Inside.Witness.one_le_ex _ fun k hk => ?_
    have e : (list H expandA full L msg).honest (k, ()) = .draw ((list H expandA full L msg).trial (k, ()))
        ((list H expandA full L msg).give () (pub k)) :=
      congrArg (Prog.draw _) (funext fun t => by rcases t with _ | ⟨σ, y⟩ <;> rfl)
    rw [e, distr_draw, ex_bind, Merge.ex_trial]
    calc (1 : ℝ≥0∞) ≤ ex (each u ((list H expandA full L msg).signs (k, ()))) fun σ =>
          (ex ((list H expandA full L msg).step () (pub k) σ) fun t => ex (distr ((list H expandA full L msg).give () (pub k) t))
            fun o => ind (good H expandA full L msg (pub k) o)) + ∑ i, ind (σ i = none) :=
          Inside.Witness.one_le_ex _ fun σ hσ => by
            unfold Merge.step
            rcases c : allSome σ with _ | s
            · have : ∃ i ∈ Finset.univ, σ i = none := by
                by_contra n
                rw [allSome, dif_pos fun i => Option.isSome_iff_ne_none.2 fun e => n ⟨i, Finset.mem_univ i, e⟩] at c
                cases c
              exact le_add_left ((ind_pos this).ge.trans (ind_exists_mem_le _ _))
            · refine le_add_right (Eq.ge ((ex_map _ _ _).trans ((ex_pure _ _).trans
                ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans (ind_pos ⟨_, rfl, fun i => ?_⟩))))))
              have m := Inside.Witness.mem_each hσ i
              rw [Merge.allSome_get c i] at m
              rw [spelled_bytes H expandA full L m]
              exact (hs (k i) (Inside.Witness.mem_each hk i) (msg i)).2 _ m
      _ ≤ _ := by
          rw [ex_add, ex_sum]
          refine add_le_add le_rfl ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal η) fun i _ => ?_).trans (le_of_eq ?_))
          · exact (ex_each_at u _ i fun o => ind (o = none)).trans_le ((Inside.apply_eq_ind _ _).symm.trans_le
              ((ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le
                (ENNReal.ofReal_le_ofReal (hs (k i) (Inside.Witness.mem_each hk i) (msg i)).1)))
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have t := ne_top_of_le_ne_top ENNReal.one_ne_top ((list H expandA full L msg).acceptE_le_one (list H expandA full L msg).honest)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, by finiteness⟩) key
  rw [ENNReal.toReal_add t (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ← Merge.accept_eq] at this
  simp at this; linarith

theorem premises {η : ℝ} (h : GivesUp H expandA L η) :
    Premises (all H expandA full L msg) (copy H expandA full L msg) (u * η) 0 0 where
  closed := ⟨trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun {j} _ h => ⟨j, .inl (by rw [h])⟩,
    fun {j} _ h => ⟨j, .inr (by rw [h])⟩⟩
  efficient _ := rfl
  complete := complete H expandA full L msg h
  extracts j B _ := by
    rw [Merge.accept_eq, accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _)) (ex_mono _ fun k => ?_)
    rw [first_eq, ex_pure, runs_rest]
    refine le_of_le_of_eq (ex_mono _ fun o => ?_) (ex_map _ _ _).symm
    by_cases g : good H expandA full L msg (pub k) o
    · obtain ⟨y, rfl, hy⟩ := g
      refine (ind_le_one _).trans (Eq.ge ((if_pos (by simp)).trans ?_))
      dsimp only [Option.elim]
      exact hy j
    · exact (ind_neg g).le.trans zero_le
  strong B hB := by
    obtain ⟨j, rfl | rfl⟩ := hB
    · rw [suf_eq]
      refine (congrArg ENNReal.toReal (Inside.Witness.ex_zero _ fun c _ => ?_)).le
      refine (congrArg (ex · _) (runs_draw _ (keys _ u) (fun _ => .ret (msg j, blank)) [])).trans ((ex_bind _ _ _).trans
        (Inside.Witness.ex_zero _ fun _ _ => (congrArg (ex · _) (runs_ret ..)).trans ((ex_pure _ _).trans ?_)))
      exact (if_pos (by simp)).trans (blank_invalid ..)
    · refine Inside.Witness.forger_zero _ fun k r _ l σ h => ?_
      unfold Merge.step
      rcases e : allSome σ with _ | s
      · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ blank l)).trans ((ex_pure _ _).trans ?_))
        unfold winF; split_ifs
        exacts [rfl, blank_invalid ..]
      · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ?_)
        refine (congrArg (ex · _) (runs_rest H expandA full L msg j (k j).2 (.ret (some fun i => bytes (s i))) l)).trans
          ((ex_map _ _ _).trans ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans ?_)))
        dsimp only [Option.elim]
        rw [spelled_bytes H expandA full L (h s e).2]
        exact if_neg (not_not.2 (h s e).1)

/-- **Witness.** For every hash and ExpandA the list meets the premises, hides the signer and has 26,472 bits a signer. -/
theorem list_meets {η : ℝ} (h : GivesUp H expandA L η) :
    Premises (all H expandA full L msg) (copy H expandA full L msg) (u * η) 0 0 ∧ Hides (copy H expandA full L msg) 0 ∧
    Real.logb 2 (Fintype.card (list H expandA full L msg).Y) = 26472 * u := by
  refine ⟨premises H expandA full L msg h, fun j j' => ?_, ?_⟩
  · have : (copy H expandA full L msg j).view = (copy H expandA full L msg j').view := by
      ext w; rw [apply_eq_ex, apply_eq_ex, Extractor.ex_view, Extractor.ex_view]; simp only [first_eq]
    rw [this, statDist_self]
  · rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.cast_pow, Real.logb_pow]
    simp; ring
/-- **All premises of `Mldsa65Claim` at once**, under the zero matrix, for up to `2^41` signers and every hash. -/
theorem list_65 (hu : u ≤ 2 ^ 41) : ∃ δ : ℝ, Premises (all H (fun _ => 0) full 1024 msg) (copy H (fun _ => 0) full 1024 msg) δ 0 0 ∧
    Hides (copy H (fun _ => 0) full 1024 msg) 0 ∧ δ + 0 + 0 + 0 ≤ 1 / 2 ^ 19 := by
  obtain ⟨a, b, -⟩ := list_meets H (fun _ => 0) full 1024 msg (givesUp_1024 H)
  have : (u : ℝ) ≤ 2 ^ 41 := by exact_mod_cast hu
  exact ⟨_, a, b, by linarith⟩

end LowerBounds.Trapdoor.Mldsa.Witness
