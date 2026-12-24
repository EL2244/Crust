import Graupel.Proof.IdealKeygen.Written.Lift
import Graupel.Witness.IdealKeygen.Blind
import Graupel.Witness.IdealKeygen.Game
/-! # Graupel after the ideal key generation: the further games can be played and won, proved -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Test)
open Graupel.Tamper.Control (dealt changed pr_first opening_eq config_start)
open Graupel.Release (Entry)
open scoped ENNReal
attribute [local irreducible] Short
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (test : Test E) (keys : Prog Oracle Oracle.Ans Keys)
  (aim : List Entry → Goal (scheme F T N) (Forgery types))

/-- The game on the given keys, with the given goal. -/
def played (A : Adversary F T N) : Prog Oracle Oracle.Ans Prop := keys >>= fun κ => sample (unif _) >>= fun a => sample (unif _) >>= fun K =>
  (A (hide (κ.table, fun i => if i ∈ C then some ((dealt F T N κ a K).state E T N i) else none))).serve (answer F T N C test)
    (false, (false, κ, (dealt F T N κ a K).start F C), []) >>= fun r =>
      (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> aim r.2.2.2 r.1 r.2.2.1.2.2
def movedBy (c : Choice) (d : Change) : Prog Oracle Oracle.Ans (Keys × Dealt) := keys >>= fun κ => sample (unif _) >>= fun a =>
  sample (unif _) >>= fun K => (fun κ' => (d.moved κ', changed F T N C d κ'
    { dealt F T N κ a K with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) κ.table })) <$> sample (c.draw κ)
def endedBy (p : PK → Player F T N (Forgery types)) (y : Keys × Dealt) : Prog Oracle Oracle.Ans Prop :=
  (p y.2.table.pk).serve (noting F T N test y.1) (y.2.start F C, []) >>= fun r => aim r.2.2 r.1 r.2.1
theorem played_after (c d) (p : PK → Player F T N (Forgery types)) : played F T N C test keys aim (fun y => after F T N c d (p y.1.pk)) =
    movedBy F T N C keys c d >>= fun y => (Short y.1 ∧ ·) <$> endedBy F T N C test aim p y := by
  simp only [played, movedBy, bm, mb, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => congrArg (Prog.draw (c.draw κ)) (funext fun κ' => ?_)
  refine (congrArg (· >>= _) (serve_after F T N C test (p κ.table.pk) (d.moved κ') (d.config F T N C κ' (Dealt.start F C
    { dealt F T N κ a K with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) κ.table })) [])).trans ((bm ..).trans ?_)
  rw [config_start]
  refine Eq.trans (bind_congr fun r => ?_) (mb ..).symm
  exact congrArg (· <$> aim r.2.2 r.1 r.2.1) (funext fun _ => propext (and_iff_right rfl))
theorem measure_movedBy (c d) (P : Keys → Prop) : ((Env.random Oracle.dist).law (movedBy F T N C keys c d)).toOuterMeasure {y | P y.1} =
    ((lazy Oracle.dist keys fun _ => none).bind c.draw).toOuterMeasure {κ | P (d.moved κ)} := by
  have : ((Env.random Oracle.dist).law (movedBy F T N C keys c d)).map (·.1) = ((lazy Oracle.dist keys fun _ => none).bind c.draw).map d.moved := by
    rw [Out.law_random, movedBy, lazy_bind, lazy_eq_map keys, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  have e := congrArg (fun p : PMF Keys => p.toOuterMeasure {κ | P κ}) this
  simp only [PMF.toOuterMeasure_map_apply] at e
  exact e
theorem played_sure (c d) (opens : ∀ g, Sure g (movedBy F T N C keys c d) fun y => ∃ s, Opens y.2.table.pk s) (p : PK → Player F T N (Forgery types)) (P : Prop)
    (h : ∀ g (D : Dealt), (∃ s, Opens D.table.pk s) → ∀ κ, Sure g (endedBy F T N C test aim p (κ, D)) (· ↔ P)) :
    (Env.random Oracle.dist).Pr (played F T N C test keys aim fun y => after F T N c d (p y.1.pk)) =
      (((lazy Oracle.dist keys fun _ => none).bind c.draw).toOuterMeasure {κ | Short (d.moved κ) ∧ P}).toReal := by
  rw [played_after, ← measure_movedBy F T N C keys c d fun κ => Short κ ∧ P]
  exact pr_first _ _ _ _ fun g => (opens g).mono fun y o => sure_map.2 ((h g y.2 o y.1).mono fun _ v => and_congr_right fun _ => v)
theorem often_by (centre) : ∃ c d, Choice.centre c = centre ∧ 1 - 2 ^ (-993 : ℝ) ≤
    (((lazy Oracle.dist keys fun _ => none).bind c.draw).toOuterMeasure {κ | Short (Change.moved d κ) ∧ True}).toReal := by
  obtain ⟨c, e, rare⟩ := drawable centre
  let g : Tamper.Near := ⟨0, by simp⟩
  let d : Change := ⟨payloadSk (0, 0) 0 g, 0, 0, g, false, 0, 0, none⟩
  have h (κ) := Tamper.Premise.moves κ d rfl rfl
  refine ⟨c, d, e, ?_⟩
  simp only [and_true]
  let μ := (lazy Oracle.dist keys fun _ => none).bind c.draw
  have few : μ.toOuterMeasure {κ | ¬ Short κ} ≤ .ofReal (2 ^ (-993 : ℝ)) := by
    rw [PMF.toOuterMeasure_bind_apply]
    exact (mean_mono _ fun κ _ => rare κ).trans_eq (mean_const ..)
  have all : 1 ≤ μ.toOuterMeasure {κ | Short (d.moved κ)} + μ.toOuterMeasure {κ | ¬ Short κ} := by
    refine le_trans ?_ (MeasureTheory.measure_union_le ..)
    refine ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun κ _ => (Classical.em (Short κ)).imp_left fun u => h κ u fun b => ?_).ge
    unfold Short at u; simpa [d] using u.2.1 b
  have top (s) : μ.toOuterMeasure s ≠ ⊤ := ((μ.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))).trans_lt ENNReal.one_lt_top |>.ne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.ofReal_ne_top⟩) (all.trans (add_le_add_right few _))
  rw [ENNReal.toReal_add (top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  exact sub_le_iff_le_add.2 this

/-! ## The first online round -/
theorem opened_sure (c d) (p : PK → Player F T N (Forgery types)) (P : Prop)
    (h : ∀ g (D : Dealt), (∃ s, Opens D.table.pk s) → Plays g (p D.table.pk) (D.start F C) fun r =>
      Sure g (goal F T N .opened r.1 r.2) (· ↔ P)) : Opened.forge F T N C (fun y => after F T N c d (p y.1.pk)) =
    ((keyGenDist.bind c.draw).toOuterMeasure {κ | Short (d.moved κ) ∧ P}).toReal := by
  refine Eq.trans (congrArg (Env.random Oracle.dist).Pr ?_) (played_sure F T N C (fun _ _ _ _ _ => True) keyGen (fun _ => goal F T N .opened)
    c d (fun _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩) p P fun g D o _ => Sure.bind (plays_noting (h g D o)) fun _ u => u)
  simp only [opening, opening_eq, played, bm, mb, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem openedWon : OpenedWon := fun _ F T N C c d msg few =>
  (opened_sure F T N C c d (breaker F T N · msg) True fun _ D opens => Sure.mono (plays_breaker _) (by
    rintro _ ⟨e, e'⟩; rw [e, e']
    exact (sure_wins (shape_start D) few opens (fun _ _ _ _ _ => id) nofun).mono fun _ => (iff_true _).mpr)).trans (by simp [passes])
theorem openedCounts : OpenedCounts := fun E F T N C t I msg few many good any has pass c d => by
  refine ⟨(opened_sure F T N C c d (fun pk => requested F T N pk t I msg t.signers.toList >>= fun _ => breaker F T N pk msg) False
      fun g D _ => (plays_requested D (fun _ => pass ..) few many good any has).bind ?_).trans (by simp),
    fun j m => (opened_sure F T N C c d (fun pk => requested F T N pk t I msg (t.signers.erase j).toList >>= fun _ =>
      breaker F T N pk msg) True fun g D opens => (requested_shape D (fun _ => pass ..) few many good _).bind ?_).trans
      (by simp [passes])⟩
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, -, view, h⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_map.2 (sure_all _ fun _ => (iff_false _).mpr fun u => u.2 view _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl ?_⟩), fun i n _ => ?_,
      fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩)
    iterate 2 exact (h i n).elim fun _ u => u.released
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨n, sh⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine (sure_wins sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_).mono fun _ => (iff_true _).mpr
    rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
    exact ⟨j, m, (good j m).2, fun _ u => u.elim (fun u => by cases u.2) fun u => notMem_erase _ _ u.1⟩

/-! ## Tied seeds, and the game with random functions -/
theorem unreleased (few : #C < T) (msg g) (D : Dealt) (o : ∃ s, Opens D.table.pk s) (κ) :
    Sure g (endedBy F T N C test (Release.goal F T N) (breaker F T N · msg) (κ, D)) (· ↔ True) :=
  Sure.mono (Sure.bind (plays_noting (plays_breaker _)) (by
    rintro ⟨_, _, l⟩ ⟨rfl, rfl⟩
    exact sure_unreleased (shape_start D) few o (fun _ _ _ _ _ => id) fun _ _ _ _ _ => False.elim)) fun _ => (iff_true _).mpr
theorem tiedWon : TiedWon := fun _ F T N C seeds test centre msg few =>
  let ⟨c, d, e, h⟩ := often_by (tiedKeys seeds) centre
  ⟨c, d, e, h.trans_eq (played_sure F T N C test (tiedKeys seeds) (Release.goal F T N)
    c d (fun _ _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩) (breaker F T N · msg) True (unreleased F T N C test few msg)).symm⟩
/-- A program that sends no message to a party reads no random function. -/
theorem serve_quiet {α : Type} (count : Written.Count) (p : Prog (Call F T N) (Reply F T N) α)
    (h : p.Calls (onBelow (onBelow (!Move.isOracle ·))) 0) (s) :
    p.serve (Written.answer F T N C count) s = (p.serve (answer F T N C count.test) s).via Written.ora := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have e : Written.answer F T N C count x s = (answer F T N C count.test x s).via Written.ora := by
      rcases x with ((z | _ | _ | _) | _) | _
      · obtain ⟨_ | _, ⟨_ | _, _⟩, _⟩ := s <;> rfl
      any_goals rfl
      all_goals exact (Nat.not_succ_le_zero 0 h.1).elim
    exact (congrArg (Prog.bind · _) e).trans (Eq.trans (congrArg (Prog.bind _) (funext fun r : Reply F T N x × _ =>
      ih r.1 (by simpa using h.2 r.1) r.2)) (Common.via_bind ..).symm)
theorem rest_quiet (count : Written.Count) (p : Prog (Call F T N) (Reply F T N) (Forgery types))
    (h : p.Calls (onBelow (onBelow (!Move.isOracle ·))) 0) (s) : (p.serve (answer F T N C count.test) s >>= fun r =>
      (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> count.goal F T N r.2.2.2 r.1 r.2.2.1.2.2).via Written.ora =
    Written.rest C count p s := by
  rw [Common.via_bind, Written.rest, serve_quiet F T N C count p h]
  exact bind_congr fun r => Common.via_map ..
theorem writtenWon : WrittenWon := fun E F T N C Ω coin count centre msg few => by
  let keys : Prog Oracle Oracle.Ans Keys := sample coin.law >>= fun ω => Written.keysAt (coin.rho ω) (coin.seed ω)
  obtain ⟨c, d, e, h⟩ := often_by keys centre
  refine ⟨c, d, e, h.trans_eq ((played_sure F T N C count.test keys (count.goal F T N)
    c d (fun _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩) (breaker F T N · msg) True fun g D o κ => ?_).symm.trans ?_)⟩
  · cases count
    rotate_left
    · exact unreleased F T N C _ few msg g D o κ
    · exact unreleased F T N C _ few msg g D o κ
    exact Sure.bind (plays_noting (plays_breaker _)) (by
      rintro ⟨_, _, l⟩ ⟨rfl, rfl⟩
      exact (sure_wins (shape_start D) few o (fun _ _ _ _ _ => id) nofun).mono fun _ => (iff_true _).mpr)
  have two := Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans Oracle.dist Cell.dist Sum.inl (fun _ => id)
    (played F T N C count.test keys (count.goal F T N) fun y => after F T N c d (breaker F T N y.1.pk msg)) Sum.inl_injective fun _ => PMF.map_id _
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((Out.law_random ..).trans (two.symm.trans (Eq.trans (congrArg (lazy _ · _) ?_)
    (Out.law_random ..).symm)))
  refine congrArg (Prog.draw _) (funext fun ω => (Common.via_bind ..).trans (bind_congr fun κ => congrArg (Prog.draw _) (funext fun a =>
    congrArg (Prog.draw _) (funext fun K => rest_quiet F T N C count (after F T N c d (breaker F T N κ.table.pk msg)) ?_ _))))
  exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem otherCounts : OtherCounts := ⟨openedWon, openedCounts, tiedWon, writtenWon, everyBlind⟩
end Graupel.IdealKeygen.Control
