import LowerBounds.Trapdoor.Main
/-! # The premises can be met, and hiding is needed

A toy signer returns one of 1,024 values, and `none` is its only invalid signature. Two merges pass the inner output on
unchanged. The plain list of signatures meets the premises of part (i) against every attacker, test and decoder, with
`log₂ 1025` bits a signer for an entropy of 10. The selector sends one signature, at a position that the set-up names. It
meets the premises for programs that are blind to that position, which stands in for an encrypted one. Its output is
short, so part (iii) applies to it, and the bound of part (i) fails for it: hiding cannot be dropped. -/
noncomputable section
namespace LowerBounds.Trapdoor.Witness
open Classical Function Common
open scoped ENNReal
variable {u : ℕ}

abbrev Sg := Option (Fin 1024)
abbrev toy : Scheme where
  PK := Unit
  SK := Unit
  Sig := Sg
  keygen := .ret ((), ())
  sign _ _ := .draw (unif (Fin 1024)) fun a => .ret (some (some a))
  verify _ _ s := .ret (s ≠ none)

/-- A merge whose outer proof is the inner output itself. -/
structure Pass (u : ℕ) where
  (P Y : Type) (real : P) (plant : Fin u → P)
  (enc : P → (Fin u → Sg) → Y) (good : Y → Prop) (dec : Fin u → Y → Sg)
  enc_good : ∀ p σ, (∀ i, σ i ≠ none) → good (enc p σ)
  dec_valid : ∀ j y, good y → dec j y ≠ none
  dec_enc : ∀ j σ, dec j (enc (plant j) σ) = σ j

namespace Pass
variable (T : Pass u)
abbrev merge : Merge toy u where
  msg _ := []
  X := Empty
  A _ := Unit
  oracle := Env.closed
  PP := T.P
  setup _ := .ret T.real
  Y := T.Y
  inner p _ σ := PMF.pure (T.enc p σ)
  Out := T.Y
  outer _ _ y := .ret y
  verify _ _ o := .ret (∃ y, o = some y ∧ T.good y)
abbrev ext (j : Fin u) : Extractor T.merge j where
  St := Unit
  start _ _ := .ret (T.plant j, ())
  answer x := x.elim
  finish _ o := .ret (o.elim none (T.dec j))
/-- The chance that a program gives an output that the verifier accepts. -/
def ok (p : Prog Empty (fun _ => Unit) (Option T.Y)) : ℝ≥0∞ :=
  ex (distr p) fun o => if ∃ y, o = some y ∧ T.good y then 1 else 0
/-- The programs that are blind to the set-up's output. -/
def blind : Efficient T.merge where
  test χ := ∀ k p p', χ (k, p) = χ (k, p')
  attacker B := ∀ k p p', T.ok (B (k, p)) = T.ok (B (k, p'))
  extractor {j} E := E = T.ext j
  forger B := ∃ j, B = (T.ext j).quiet ∨ B = (T.ext j).forger
  decoder j d := ∀ k p p', T.merge.missTest j d (k, p) = T.merge.missTest j d (k, p')

theorem valid_eq (pk : toy.PK) (m : Bytes) (s : Sg) : valid (Γ := toy) pk m s = if s ≠ none then 1 else 0 := by
  rw [valid, show toy.verify pk m s = .ret (s ≠ none) from rfl, distr_ret, PMF.pure_apply]
  by_cases h : s = none <;> simp [h]
theorem accept_eq (B : T.merge.Attacker) : T.merge.acceptE B = ex (keys toy u) fun k => T.ok (B (k, T.real)) := by
  rw [Merge.acceptE, Merge.begun, ex_bind]
  refine (ex_pure (show T.merge.oracle.σ from ()) _).trans ?_
  rw [ex_bind]
  congr 1; funext k
  rw [ex_map]
  refine (ex_pure (show T.P × T.merge.oracle.σ from (T.real, ())) _).trans ?_
  refine (congrFun (congrArg DFunLike.coe (distr_eq ((B (k, T.real)).bind _)).symm) True).trans ?_
  rw [distr_bind, bind_apply_ex, ok]
  congr 1; funext o
  change distr (.ret _) True = _
  rw [distr_ret, PMF.pure_apply]
  by_cases h : ∃ y, o = some y ∧ T.good y <;> simp [h]
theorem runs_rest (j : Fin u) (p : Prog Empty (fun _ => Unit) (Option T.Y)) (l : Log toy) :
    runs (Γ := toy) () ((T.ext j).rest p ()) l = (distr p).map fun o => (o.elim none (T.dec j), l) := by
  induction p with
  | ret a => rw [distr_ret, PMF.pure_map]; exact runs_ret ..
  | draw q k ih => rw [distr_draw, PMF.map_bind]; exact (runs_draw ..).trans (congrArg _ (funext ih))
  | ask x _ _ => exact x.elim
theorem first_eq (j : Fin u) (k) : (T.ext j).first k = PMF.pure ((T.plant j, ()), []) := runs_ret ..
theorem le_extract (j : Fin u) (B : T.merge.Attacker) :
    (ex (keys toy u) fun k => T.ok (B (k, T.plant j))) ≤ (T.ext j).extractE B := by
  refine ex_mono _ fun k => ?_
  rw [first_eq, ex_pure, runs_rest, ex_map]
  refine ex_mono _ fun o => ?_
  split_ifs with h
  · obtain ⟨y, rfl, hy⟩ := h
    simp [Extractor.winE, valid_eq, T.dec_valid j y hy]
  · exact zero_le
theorem ok_draw {α : Type} (q : PMF α) (k : α → Prog Empty (fun _ => Unit) (Option T.Y)) :
    T.ok (.draw q k) = ex q fun a => T.ok (k a) := by rw [ok, distr_draw, ex_bind]; rfl
theorem ok_ret (o : Option T.Y) : T.ok (.ret o) = if ∃ y, o = some y ∧ T.good y then 1 else 0 := by
  rw [ok, distr_ret, ex_pure]
theorem ok_honest (w : T.merge.View) : T.ok (T.merge.honest w) = 1 := by
  refine le_antisymm (ex_le_one _ fun o => by split_ifs <;> simp) ?_
  have : T.merge.honest w = .draw (T.merge.trial w) (T.merge.give w.2 (pub w.1)) :=
    congrArg (Prog.draw _) (funext fun t => by rcases t with _ | ⟨σ, y⟩ <;> rfl)
  rw [this, ok_draw, Merge.ex_trial]
  let g : Option Sg → ℝ≥0∞ := fun o => if ∃ a, o = some (some a) then 1 else 0
  have one : ∀ i, ex (T.merge.signs w i) g = 1 := fun i => by
    change ex (distr (.draw (unif (Fin 1024)) fun a => .ret (some (some a)))) g = 1
    rw [distr_draw, ex_bind]; simp only [distr_ret, ex_pure, g]; simp [ex_const]
  calc (1 : ℝ≥0∞) = ex (each u (T.merge.signs w)) fun σ => ∏ i, g (σ i) := by
        rw [ex_each_prod u _ fun _ => g]; simp [one]
    _ ≤ _ := ex_mono _ fun σ => by
        by_cases h : ∀ i, ∃ a, σ i = some (some a)
        · have hs : ∀ i, (σ i).isSome := fun i => by obtain ⟨a, e⟩ := h i; simp [e]
          have e : allSome σ = some fun i => (σ i).get (hs i) := dif_pos hs
          simp only [Merge.step, e, ex_map, ex_pure]
          change _ ≤ T.ok (.ret (some _))
          rw [ok_ret, if_pos ⟨_, rfl, T.enc_good _ _ fun i => by obtain ⟨a, e⟩ := h i; simp [e]⟩]
          exact Finset.prod_le_one' fun i _ => by simp only [g]; split_ifs <;> simp
        · push Not at h
          obtain ⟨i, hi⟩ := h
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])]; exact zero_le
theorem ok_tested (χ : T.merge.View → PMF Bool) (w : T.merge.View) : T.ok (T.merge.tested χ w) = χ w true := by
  have : T.merge.tested χ w = .draw (χ w) fun b => if b then T.merge.honest w else .ret none := rfl
  rw [this, ok_draw, ex_bool]; simp [ok_honest, ok_ret]
theorem quiet_zero (j : Fin u) : sufE (T.ext j).quiet = 0 := by
  refine le_antisymm ((ex_mono _ fun c => ?_).trans (ex_const _ 0).le) zero_le
  have : (T.ext j).quiet c.1 = .draw (keys toy u) fun _ => .ret ([], none) := rfl
  rw [this, runs_draw, ex_bind]
  simp only [runs_ret, ex_pure, winF, valid_eq]; simp [ex_const]
theorem tail_zero (j : Fin u) (pks) (σ : Fin u → Option Sg) (l : Log toy) (h : ∀ s, allSome σ = some s → ([], σ j) ∈ l) :
    ex (runs (Γ := toy) () ((T.ext j).tail (T.plant j) pks () σ) l) (winF (Γ := toy) ()) = 0 := by
  rw [Extractor.tail, runs_draw, ex_bind, Merge.step]
  rcases e : allSome σ with _ | s
  · simp only [ex_pure]
    change ex (runs (Γ := toy) () (.ret ([], none)) l) _ = 0
    rw [runs_ret, ex_pure]; simp [winF, valid_eq]
  · simp only [ex_map, ex_pure]
    change ex (runs (Γ := toy) () (.ret ([], T.dec j (T.enc (T.plant j) s))) l) _ = 0
    have := h s e
    rw [Merge.allSome_get e j] at this
    rw [runs_ret, ex_pure, T.dec_enc]; simp [winF, this]
theorem forger_zero (j : Fin u) : sufE (T.ext j).forger = 0 := by
  refine le_antisymm ((ex_mono _ fun c => ?_).trans (ex_const _ 0).le) zero_le
  rw [Extractor.runs_forger, ex_bind]
  refine (ex_mono _ fun k => ?_).trans (ex_const _ 0).le
  rw [ex_bind]
  change ex (runs (Γ := toy) () (.ret (T.plant j, ())) []) _ ≤ 0
  rw [runs_ret, ex_pure, ex_bind]
  refine (ex_mono _ fun σ₀ => ?_).trans (ex_const _ 0).le
  split_ifs with ok
  · rw [ex_bind]
    exact (ex_mono _ fun s => (T.tail_zero j _ _ _ fun _ _ => by simp).le).trans (ex_const _ 0).le
  · refine (T.tail_zero j _ _ _ fun s e => absurd (fun i _ => ?_) ok).le
    rw [Merge.allSome_get e i]; rfl

/-- All three errors are zero. -/
theorem premises : Premises T.blind T.ext 0 0 0 where
  closed :=
    { honest := fun _ _ _ => by rw [ok_honest, ok_honest]
      tested := fun χ h k p p' => by rw [ok_tested, ok_tested, h k p p']
      negate := fun χ h k p p' => by simp only [negate, h k p p']
      missTest := fun _ _ h => h
      quiet := fun {j} _ h => ⟨j, .inl (by rw [h])⟩
      forger := fun {j} _ h => ⟨j, .inr (by rw [h])⟩ }
  efficient _ := rfl
  complete := by rw [Merge.accept_eq, accept_eq]; simp [ok_honest, ex_const]
  extracts j B h := by
    rw [Merge.accept_eq, accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_one _ fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _))) (le_trans (le_of_eq ?_) (T.le_extract j B))
    exact congrArg _ (funext fun k => h k _ _)
  strong B h := by
    obtain ⟨j, rfl | rfl⟩ := h
    · rw [suf_eq, quiet_zero]; simp
    · rw [suf_eq, forger_zero]; simp
theorem spread : KeysSpread T.merge 10 0 := fun i => by
  have : {k : toy.PK × toy.SK | ¬ Spread toy 10 k.2 (T.merge.msg i)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk => hk fun s => by
      change distr (.draw (unif (Fin 1024)) fun a => .ret (some (some a))) (some s) ≤ _
      rw [distr_draw, bind_apply_ex]
      refine (unif_le (f := fun a : Fin 1024 => (some a : Sg)) (Option.some_injective _) s _
        (fun _ => PMF.coe_le_one _ _) fun a h => ?_).trans (le_of_eq ?_)
      · rw [distr_ret, PMF.pure_apply, if_neg fun e => h (Option.some.inj e).symm]
      · rw [Fintype.card_fin, Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity)]
        norm_num
  rw [this]; simp
end Pass

/-- The plain list of signatures. -/
def list (u : ℕ) : Pass u where
  P := Unit
  Y := Fin u → Sg
  real := ()
  plant _ := ()
  enc _ σ := σ
  good y := ∀ i, y i ≠ none
  dec j y := y j
  enc_good _ _ h := h
  dec_valid j _ h := h j
  dec_enc _ _ := rfl
/-- The list meets the premises of part (i) with no error, and no test, attacker or decoder is left out. -/
theorem list_meets : Premises (list u).blind (list u).ext 0 0 0 ∧ Hides (list u).ext 0 ∧ KeysSpread (list u).merge 10 0 ∧
    (∀ χ, (list u).blind.test χ) ∧ (∀ B, (list u).blind.attacker B) ∧ ∀ j d, (list u).blind.decoder j d := by
  refine ⟨Pass.premises _, fun j j' => ?_, Pass.spread _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have : ((list u).ext j).view = ((list u).ext j').view := by
    ext w; rw [apply_eq_ex, apply_eq_ex, Extractor.ex_view, Extractor.ex_view]
    simp only [Pass.first_eq, ex_pure]; rfl
  rw [this, statDist_self]

/-- One signature of two, at the position that the set-up names. -/
def selector : Pass 2 where
  P := Fin 2
  Y := Sg
  real := 0
  plant j := j
  enc p σ := σ p
  good y := y ≠ none
  dec _ y := y
  enc_good p _ h := h p
  dec_valid _ _ h := h
  dec_enc _ _ := rfl
instance : Fintype selector.merge.Y := inferInstanceAs (Fintype Sg)
/-- The selector meets the premises of part (iii) at `ζ₀ = 1/4`, and every fixed guess is a decoder of its class. The
last line is also the control for part (i): without hiding, its bound fails. -/
theorem selector_meets : Premises selector.blind selector.ext 0 0 0 ∧ KeysSpread selector.merge 10 0 ∧
    (∀ j s, selector.blind.decoder j fun _ _ => PMF.pure s) ∧
    Real.logb 2 (Fintype.card selector.merge.Y) < (2 : ℕ) * minBits 10 0 (1 / 4 + 0 + 0 + 0) := by
  refine ⟨Pass.premises _, Pass.spread _, fun j s k p p' => ?_, ?_⟩
  · simp only [Merge.missTest_eq, Merge.trial_eq, PMF.bind_bind]
    congr 1; funext σ
    rcases allSome σ with _ | t
    · rfl
    · simp only [PMF.pure_map, PMF.pure_bind]
  · have c : Fintype.card selector.merge.Y = 1025 := by
      change Fintype.card (Option (Fin 1024)) = _; rw [Fintype.card_option, Fintype.card_fin]
    have t := entropy_term (min (1 / 4 + 0 + 0 + 0) (1 / 2))
    have : Real.logb 2 ((1025 : ℕ) : ℝ) < 11 := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]; norm_num
    rw [c, minBits]; push_cast at this ⊢; linarith

end LowerBounds.Trapdoor.Witness
