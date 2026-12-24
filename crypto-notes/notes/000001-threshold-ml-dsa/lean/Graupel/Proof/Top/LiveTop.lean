import Graupel.Proof.Top.LiveLast
import Graupel.Proof.Top.LiveRate
import Graupel.Proof.Top.LiveWit
import Graupel.Proof.Top.OutBase
open Common Common.Hop Graupel.Proof
/-! # Graupel: the chance that an honest run gives a valid signature -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
open scoped ENNReal

/-! ## Chances at fixed answers -/
section
variable {Z α : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem fixed_one {p : Prog Z V Prop} (h : Sure g p id) : fixed g p True = 1 := by
  induction p with
  | ret a => rw [show a = True from eq_true h]; exact PMF.pure_apply_self _
  | draw q k ih =>
    refine (PMF.bind_apply ..).trans ((tsum_congr fun b => ?_).trans q.tsum_coe)
    by_cases m : b ∈ q.support
    · rw [ih b (h b m), mul_one]
    · rw [not_not.1 m, zero_mul]
  | ask z k ih => exact ih _ h
theorem fixed_zero {p : Prog Z V Prop} (h : Sure g p Not) : fixed g p True = 0 := by
  induction p with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw q k ih =>
    refine (PMF.bind_apply ..).trans (ENNReal.tsum_eq_zero.2 fun b => ?_)
    by_cases m : b ∈ q.support
    · rw [ih b (h b m), mul_zero]
    · rw [not_not.1 m, zero_mul]
  | ask z k ih => exact ih _ h
theorem fixed_le {p : Prog Z V α} {f f' f'' : α → Prog Z V Prop}
    (h : Sure g p fun a => fixed g (f a) True ≤ fixed g (f' a) True + fixed g (f'' a) True) :
    fixed g (p >>= f) True ≤ fixed g (p >>= f') True + fixed g (p >>= f'') True := by
  induction p with
  | ret a => exact h
  | draw q k ih =>
    refine (PMF.bind_apply ..).trans_le (le_of_le_of_eq (ENNReal.tsum_le_tsum fun b => ?_) (ENNReal.tsum_add.trans
      (congrArg₂ _ (PMF.bind_apply ..).symm (PMF.bind_apply ..).symm)))
    by_cases m : b ∈ q.support
    · exact (mul_le_mul_right (ih b (h b m)) _).trans_eq (mul_add ..)
    · rw [not_not.1 m, zero_mul]; exact zero_le
  | ask z k ih => exact ih _ h
theorem May.meets {p : Prog Z V α} {P P' : α → Prop} (h : May g p P) (h' : Sure g p P') : ∃ a, P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨a, h, h'⟩
  | draw q k ih => obtain ⟨b, m, h⟩ := h; exact ih b h (h' b m)
  | ask z k ih => exact ih _ h h'
theorem decided (p : PMF Prop) : p.map (fun a => decide a) true = p True := by
  exact (PMF.map_apply ..).trans ((tsum_eq_single True fun b ne => if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans
    (if_pos (by simp)))
/-- A bound at each fixed table holds for random oracles. -/
theorem random_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' p'' : Prog Z V Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p' True + fixed g p'' True) :
    (Env.random ν).Pr p ≤ (Env.random ν).Pr p' + (Env.random ν).Pr p'' := by
  have := (fixes Unit Empty Unit Z Unit (fun _ => Unit) V ν (pure ((), ())) (fun e => e.elim) (fun _ _ => pure true)
    fun _ => pure ()).2.2 ((fun a => decide a) <$> p) ((fun a => decide a) <$> p') ((fun a => decide a) <$> p'') 1 0
    ENNReal.one_ne_top ENNReal.zero_ne_top fun g => by
      simp only [fixed_map, decided, one_mul, add_zero]; exact h g
  simpa only [lazy_map, decided, ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero, Env.Pr, Out.law_random] using this
end

/-! ## The run -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {I : Finset Attempt} {msg : Bytes}
instance (z : Oracle) : Countable z.Ans := by cases z <;> infer_instance
variable (F T N C t I msg) in
/-- The dealer, and the coordinator's first rounds. -/
def opening : Prog Oracle Oracle.Ans (Keys × Record × Conf F T N) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  (κ, ·) <$> (firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer ((dealtBy F T N κ a K).start F C)
theorem luck_eq : luck F T N C t I msg = (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y =>
    (fun ok => ∃ a, ok a) <$> each 56 (lucky F T N y.1 t y.2.1 y.2.2)) := by
  simp only [luck, opening, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  rfl
theorem delivery_eq : delivery F T N C t I msg = (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y =>
    (lastRound F T N y.1.table.pk t y.2.1).serve (model F T N).answer y.2.2 >>= fun z => delivered F T N msg z.1 z.2) := by
  have serve {α β : Type} (p : Player F T N α) (f : α → Player F T N β) (w) : (p >>= f).serve (model F T N).answer w =
      p.serve (model F T N).answer w >>= fun r => (f r.1).serve (model F T N).answer r.2 := Law.serve_bind ..
  simp only [delivery, Model.adv, Model.game, Model.play, show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl,
    deal, opening, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind, serve]
  exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans (LawfulMonad.bind_assoc ..))))))
theorem sure_key : Sure g keyGen fun κ => κ.table.t = _root_.Common.image κ.table.A κ.s := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
  (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include few many good any has
theorem sure_opening : Sure g (opening F T N C t I msg) fun y => y.1.table.t = _root_.Common.image y.1.table.A y.1.s ∧ ∃ a K,
    Failed g (dealtBy F T N y.1 a K) t y.2.2 ∨ ∃ view kept, Told F T N g (C := C) (dealtBy F T N y.1 a K) t I msg y.2.1 y.2.2 view kept :=
  sure_key.bind fun κ key a _ K _ => sure_map.2 (Sure.mono (plays_first (dealtBy F T N κ a K) few many good any has)
    fun _ h => ⟨key, a, K, h⟩)
omit few many good any has
theorem sure_some (κ r) (w : Conf F T N) :
    Sure g ((fun ok => ∃ a, ok a) <$> each 56 (lucky F T N κ t r w)) (· ↔ ∃ a, Lucky F g κ t r w a) :=
  sure_map.2 ((sure_each fun a => sure_lucky κ t r w a).mono fun _ u => exists_congr u)
/-- The keys on which some phase misses its plaintext have chance at most ε + 2 ^ (-193). -/
theorem inexact_le {ε : ℝ} (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    (keyGenDist.map fun κ => ¬ Two.Up.Setup.Exact (setup E T N C) κ.below) True ≤ .ofReal (ε + 2 ^ (-193 : ℝ)) := by
  have a := (ranged E T N C ε room most few pos right).rare
  have b := Two.Actual.sizes _ _ _ E.host T N C (rosters E T N C) rfl
  have a' : chance (Two.Actual.keys engine) (¬ (rosters E T N C).Exact ·) ≤ _ := a
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply] at a' b
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono fun κ bad => ?_).trans ((MeasureTheory.measure_union_le _ _).trans ((add_le_add a' b).trans ?_))
  · by_contra no
    obtain ⟨x, y⟩ := not_or.1 no
    have same : Up.Held.added κ.below.table 0 = κ.below.table := by simp [Up.Held.added]
    have := (not_not.1 x).table 0 (.inl rfl) (same.symm ▸ not_not.1 y)
    rw [same] at this
    exact of_eq_true bad this
  · have u : (2 : ℝ) ^ (-1248 : ℝ) ≤ 2 ^ (-194 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have v : (2 : ℝ) ^ (-193 : ℝ) = 2 ^ (-194 : ℝ) + 2 ^ (-194 : ℝ) := by
      rw [← two_mul, show (-193 : ℝ) = 1 + -194 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    have w := Real.rpow_nonneg zero_le_two (-194 : ℝ)
    rw [← ENNReal.ofReal_add (add_nonneg pos w) (Real.rpow_nonneg zero_le_two _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## The claims -/
theorem delivers : Delivers := fun E F T N C t I msg few many good any has ε most pos right alike => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  have one : luck F T N C t I msg ≤ delivery F T N C t I msg +
      (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y => pure (bad y.1)) := by
    rw [luck_eq, delivery_eq]
    refine random_le _ fun g => fixed_le ((sure_opening few many good any has).mono ?_)
    rintro ⟨κ, r, w⟩ ⟨key, a, K, h⟩
    by_cases luck : ∃ a, Lucky F g κ t r w a
    swap
    · rw [fixed_zero ((sure_some κ r w).mono fun _ u v => luck (u.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
    obtain ⟨b, luck⟩ := luck
    rcases h with failed | ⟨view, kept, told⟩
    · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
      obtain ⟨_, run, -⟩ := (live j₀ m₀).2
      cases run.symm.trans (failed.2 j₀ m₀).2.1
    · rw [fixed_one (sure_bind.2 (plays_last told few most many good (not_not.1 exact) alike key luck))]; exact le_self_add
  have two : (Env.random Oracle.dist).Pr (opening F T N C t I msg >>= fun y => pure (bad y.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) + (Env.random Oracle.dist).Pr (keyGen >>= fun _ => pure False) := by
    refine random_le _ fun g => ?_
    rw [opening, LawfulMonad.bind_assoc]
    refine fixed_le (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact (PMF.coe_le_one ..).trans le_self_add
    · refine (fixed_zero ?_).trans_le zero_le
      exact sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => e)
  rw [chance_zero (p := keyGen >>= fun _ => pure False) _ fun g => sure_skip fun _ => id, add_zero] at two
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _)) (inexact_le room most few pos right)
  linarith
theorem reached : Delivered := by
  obtain ⟨E, F, κ, g, α, right, alike, draw, streams, passes, hashes, exact, scene⟩ := example_scene
  refine ⟨E, F, right, alike, fun T N C t I msg few most many good any has => ?_⟩
  obtain ⟨a, inside⟩ := any
  have path {f : Keys × Record × Conf F T N → Prog Oracle Oracle.Ans Prop} (h : ∀ r w view kept,
      Told F T N g (C := C) (dealtBy F T N κ 0 0) t I msg r w view kept → κ.table.t = _root_.Common.image κ.table.A κ.s →
      Lucky F g κ t r w a → Sure g (f (κ, r, w)) id) : May g (opening F T N C t I msg >>= f) id := by
    obtain ⟨_, rfl, key⟩ := May.meets draw sure_key
    rw [opening, LawfulMonad.bind_assoc]
    refine draw.next ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, Sure.may (sure_bind.2
      (sure_map.2 (Sure.mono (plays_first (dealtBy F T N _ 0 0) few many good ⟨a, inside⟩ has) ?_)))⟩
    rintro ⟨r, w⟩ (⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩)
    · exact (fails (streams id ▸ passes)).elim
    refine h r w view kept told key ?_
    obtain ⟨b, u, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
    rw [streams id] at eb
    obtain ⟨y, pick⟩ : ∃ y, r.picks a = some y := by
      refine Option.isSome_iff_exists.1 ?_
      rw [show r.picks a = _ from picks, Option.isSome_map, offsetOf, Option.isSome_map]
      exact firstGood_some (hashes _)
    obtain ⟨v', value⟩ : ∃ v', r.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
    obtain ⟨formed, p, found, -⟩ := told.scene (v' := v') (α := α) many good pick fun j m => ⟨made j m, eb⟩
    refine ⟨y, pick, v', value, _, α, view, fun j m => ⟨eb, _, told.run j m, ?_⟩,
      scene T N 0 _ rfl rfl p formed (offsetOf_spec found).1⟩
    dsimp only
    rw [made j m, pick]
    rfl
  exact ⟨luck_eq ▸ chance_pos _ (law_full g) (path fun r w _ _ _ _ l => (sure_some κ r w).mono fun _ u => u.2 ⟨a, l⟩),
    delivery_eq ▸ chance_pos _ (law_full g) (path fun r w _ _ told key l =>
      sure_bind.2 (plays_last told few most many good (exact T N C) alike key l))⟩
theorem idle : Idle := fun E F T N C t I msg few many good any has never => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  rw [luck_eq]
  refine chance_zero _ fun g => (sure_opening few many good any has).bind ?_
  rintro ⟨κ, r, w⟩ ⟨-, a, K, failed | ⟨view, kept, told⟩⟩ <;> refine (sure_some κ r w).mono fun _ u v => ?_
  · obtain ⟨_, _, -, _, -, _, _, _, live, -⟩ := u.1 v
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  · obtain ⟨b, mb⟩ := any
    obtain ⟨_, _, ok, -⟩ := told.made b mb
    exact never _ ok
theorem claims : Claims := ⟨delivers, reached, acceptRate, idle⟩
end Graupel.Live
