import Graupel.Witness.Tamper.Strong.OnePoint
/-! # Graupel after a tampered key generation: the controls for the strong form by points, proved -/
noncomputable section
namespace Graupel.Tamper.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Player Conf Dealt Sure May sure_all sure_map sure_skip sure_each sure_each_eq law_sure opens_key)
open Graupel.Control.Trace (goal_le sure_valid sure_point play_plain)
open Graupel.Live (may_sample)
open Graupel.Release.Marks (Mark pointGoal)
open Graupel.Tamper.Control (nothing passes serve_reading dealt opening_eq config_start config_nothing moved_nothing short_near
  opens_entries bind_leaves)
open Graupel.Tamper.Release (Test Opens)
open Graupel.Tamper.Strong.Steered
attribute [local irreducible] Short
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type} (win : List Mark → Goal (scheme F T N) α)

theorem success_after (test) (d : Given E → Change) (p : Given E → Player F T N α) :
    (course F T N C test).success C win (fun y => Tamper.Control.after F T N (d y) (p y)) = (Env.random Oracle.dist).Pr (opening F T N C >>= fun y =>
      (Short ((d y.1).moved y.2.1) ∧ ·) <$> ((p y.1).serve (Tamper.Control.reading F T N test ((d y.1).moved y.2.1))
        ((d y.1).config F T N C y.2.1 y.2.2, []) >>= fun r => win (blank r.2.2) r.1 r.2.1)) := by
  refine congrArg (Env.random Oracle.dist).Pr ((bm ..).trans (bind_congr fun y => ?_))
  refine (congrArg (· >>= _) (serve_reading F T N C test (p y.1) ((d y.1).moved y.2.1)
    ((d y.1).config F T N C y.2.1 y.2.2) [])).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
  exact bind_congr fun r => congrArg (· <$> win (blank r.2.2) r.1 r.2.1) (funext fun _ => propext (and_congr_left' (and_iff_right rfl)))

/-! ## A fixed change -/
/-- The keys and the dealt values after the change d. -/
def moved (d : Change) : Prog Oracle Oracle.Ans (Keys × Dealt) := keyGen >>= fun κ => sample (unif _) >>= fun a =>
  sample (unif _) >>= fun K => pure (d.moved κ, Tamper.Control.changed F T N C d κ (dealt F T N κ a K))
theorem success_fixed (test) (d : Change) (p : PK → Player F T N α) :
    (course F T N C test).success C win (fun y => Tamper.Control.after F T N d (p y.1.pk)) =
      Steered.chance (moved F T N C d) (rest F T N C test win p) := by
  rw [success_after, opening_eq]
  refine congrArg (Env.random Oracle.dist).Pr ?_
  simp only [moved, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, config_start]
  rfl
theorem leads (d : Change) : Leads (moved F T N C d) (passes d) := by
  have keys (g) : Sure g keyGen fun κ => ∃ s, Graupel.Control.Opens κ.table.pk s :=
    fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
  refine ⟨fun g => (keys g).bind fun _ o _ _ _ _ => o, ?_, fun some => ?_⟩
  · have : ((Env.random Oracle.dist).law (moved F T N C d)).map (·.1) = keyGenDist.map d.moved := by
      rw [← Tamper.Control.law_keys F T N C, PMF.map_comp, ← Tamper.Control.law_map, ← Tamper.Control.law_map, opening_eq]
      simp only [moved, mb]
      rfl
    have e := congrArg (fun p : PMF Keys => p.toOuterMeasure {κ | Short κ}) this
    simp only [PMF.toOuterMeasure_map_apply] at e
    exact congrArg ENNReal.toReal e
  obtain ⟨κ, pass, m⟩ : ∃ κ, Short (d.moved κ) ∧ κ ∈ keyGenDist.support := by_contra fun none => some.ne' (by
    rw [passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
      ENNReal.toReal_zero])
  obtain ⟨g, lucky, may⟩ := IdealKeygen.Control.may_keys m
  exact ⟨g, (_, Tamper.Control.changed F T N C d κ (dealt F T N κ 0 0)), lucky, pass, may.next (may_sample (PMF.mem_support_uniformOfFintype 0)
    (may_sample (PMF.mem_support_uniformOfFintype 0) rfl))⟩

/-! ## The change that moves nothing -/
/-- For a goal that reads no hash of the record, the game is that with a dealt key, up to long errors of the dealer. -/
theorem tie (pos : 0 < T) (blind : ∀ k, win (blank (k.map (·.1))) = win k) (A : Threshold.Adversary (scheme F T N) α) :
    let p := (course F T N C Opens).success C win fun y => Tamper.Control.after F T N (nothing C y) (A y)
    p ≤ Graupel.Release.Marks.success F T N win C A ∧ Graupel.Release.Marks.success F T N win C A ≤ p + 2 ^ (-993 : ℝ) := by
  let later (y : Given E × Keys × Conf F T N) :=
    (A y.1).serve (Graupel.Release.answer F T N) (y.2.2, []) >>= fun r => win (blank r.2.2) r.1 r.2.1
  have old : Graupel.Release.Marks.success F T N win C A = (Env.random Oracle.dist).Pr (opening F T N C >>= later) := by
    refine congrArg (Env.random Oracle.dist).Pr (Eq.trans (b := Graupel.Release.play F T N C A >>= fun r =>
      win (blank r.2.2) r.1 r.2.1) ?_ ?_)
    · rw [play_plain, bm]; simp only [blind]
    · simp only [Graupel.Release.play, scheme, Tamper.Control.same E F T N, opening, bm, LawfulMonad.bind_assoc]; rfl
  have alike : Leaves (fun y => (A y.1).serve (Tamper.Control.reading F T N Opens y.2.1) (y.2.2, []) =
      (A y.1).serve (Graupel.Release.answer F T N) (y.2.2, [])) (opening F T N C) := by
    rw [opening_eq]
    refine Hop.leaves_bind (Hop.leaves_true _) fun κ _ a K => ?_
    refine Graupel.Release.serve_eq (I := fun g => ∀ i, Graupel.Release.Reached (Graupel.Release.dealt F T N κ a K i) (g.1.state i))
      (fun x g u => ?_) (fun x g u => Leaves.map _ (Graupel.Release.stays F T N x g.1 u)) _ _ fun _ => .start
    exact congrArg (· <$> _) (funext fun r => by rw [opens_entries F T N pos a K g.1 u])
  have new : (course F T N C Opens).success C win (fun y => Tamper.Control.after F T N (nothing C y) (A y)) =
      (Env.random Oracle.dist).Pr (opening F T N C >>= fun y => (Short y.2.1 ∧ ·) <$> later y) := by
    refine (success_after F T N C win Opens (nothing C) A).trans (congrArg _ ((bind_leaves (config_nothing F T N C) fun y e => by
      rw [e, moved_nothing]).trans (bind_leaves alike fun y e => ?_)))
    exact congrArg (fun p => (Short y.2.1 ∧ ·) <$> (p >>= fun r => win (blank r.2.2) r.1 r.2.1)) e
  rw [old, new]
  exact short_near F T N C later
theorem excused_le (msg C) (A : Threshold.Adversary (scheme F T N) (ByAttempt Sig)) :
    Graupel.Release.Marks.success F T N (Graupel.Control.validExcused F T N msg) C A ≤
      Graupel.Release.Marks.success F T N (validExcused F T N msg) C A := by
  refine goal_le fun g => sure_all _ fun ⟨σ, c, k⟩ => ?_
  let value (a : Attempt) : Prop := (σ a).elim False fun s =>
    let h : Threshold.Holding types := ⟨c.log.pub.pk, committee T N⟩
    (OneMore.Up.Fine (fun y => g (.H y)) h.key msg s ∧ (model F T N).Protects c.log true h) ∧
      ¬ Graupel.Release.Marks.Up.Off F T N g k (h, msg, [s]) c.log
  by_cases some : ∃ a, value a
  · refine .inr (sure_map.2 ((sure_each_eq (v := value) fun a => ?_).mono fun _ e => e ▸ some))
    unfold value
    dsimp only
    cases σ a
    exacts [rfl, (sure_valid ..).next (sure_point _).image]
  · refine .inl (sure_map.2 ((sure_each (P := fun a (ok : Prop) => ok → value a) fun a => ?_).mono
      fun _ u ⟨a, v⟩ => some ⟨a, u a v⟩))
    unfold value
    dsimp only
    cases σ a
    exacts [id, (sure_valid ..).next ((sure_point _).next (sure_skip fun _ => sure_skip fun _ u => ⟨u.1, u.2.1⟩))]

/-! ## The claims -/
theorem same : Same := fun _ F T N C test A => (plain_eq (course F T N C test) A).trans (congrArg (Env.random Oracle.dist).Pr
  (bind_congr fun _ => bind_congr fun r => congrArg (· <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1.2.2)
    (funext fun _ => propext and_assoc)))
theorem noHash : NoHash := fun _ _ _ _ => point_blank
theorem contains : Contains := fun _ F T N C A pos => tie F T N C _ pos point_blank A
theorem plainWins : PlainWins := fun E F T N C test A => (same E F T N C test A).ge.trans (plain_le (course F T N C test)
  (fun s => Held C s.1) (fun _ _ _ => .start ..) (fun _ x _ u => (u.move x).mono fun _ v => v.1) (fun _ u => u.2) A)
theorem won : Won := fun _ F T N C test d msg few =>
  ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1,
      fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩, fun _ _ _ _ _ => le_rfl⟩,
    by
      rw [forge, success_fixed F T N C _ test d fun pk => (fun f => (f.origin, f.msg, [f.sig])) <$> Graupel.Control.breaker F T N pk msg]
      exact (leads F T N C d).won few⟩
theorem twinsWin : TwinsWin := fun _ F T N C t I msg few many good any has pass test lie d => by
  rw [forge, success_fixed F T N C _ test d fun pk => Graupel.Control.stopped F T N lie pk t I msg t.signers >>= fun _ =>
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> Graupel.Control.twins F T N pk msg]
  exact (leads F T N C d).twins few many good any has pass lie
theorem picks : Picks := fun _ F T N C t I msg few many good any has pass _ _ fixed v' d => by
  dsimp only
  rw [success_fixed F T N C _ Opens d fun pk => (fun _ => pk) <$> Graupel.Control.stopped F T N (fun _ => v') pk t I msg t.signers]
  exact (leads F T N C d).picks few many good any has pass fixed v'
theorem honestLoses : HonestLoses := by
  have right := Search.searching_dealt
  refine ⟨_, Search.searching_wide, Search.searching_alike, fun hash T N C t I msg few many most good any has =>
    (Luck.some_luck (fun _ => trivial) right hash T N C t I msg few many most good any has).imp fun prf luck => ?_⟩
  have tiny {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := tiny (e := -990) (by norm_num); have b := tiny (e := -193) (by norm_num); have c := tiny (e := -993) (by norm_num)
  intro F
  have one := (Graupel.Control.honestLoses _ F T N C t I msg few many good any has _ most (by positivity) right
    Search.searching_alike).trans ((excused_le F T N msg C _).trans (tie F T N C _ (by omega)
      (fun k => by unfold validExcused; simp only [point_blank]) _).2)
  generalize (2 : ℝ) ^ (-990 : ℝ) = x, (2 : ℝ) ^ (-993 : ℝ) = y, (2 : ℝ) ^ (-193 : ℝ) = z at a b c one
  linarith
theorem claims : Claims := ⟨same, noHash, contains, plainWins, fun _ _ _ _ _ _ => Single.off_wins _,
  Single.onePoint_tamper, won, twinsWin, picks, honestLoses⟩
end Graupel.Tamper.Strong.Control
