import Graupel.Proof.IdealKeygen.Strong.Random
import Graupel.Witness.IdealKeygen.Strong.Spec
import Graupel.Witness.Tamper.Strong.OnePoint
/-! # Graupel after the ideal key generation: the controls for the strong form by points, proved -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Player Conf Dealt Sure sure_map)
open Graupel.IdealKeygen.Control (passes serve_after measure_moved sure_opens may_keys)
open Graupel.Live (may_sample)
open Graupel.Release (Entry)
open Graupel.Release.Marks (Mark)
open Graupel.Tamper (Change Short mb bm)
open Graupel.Tamper.Control (dealt opening_eq config_start)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong.Steered (Held Leads plain_eq plain_le)
attribute [local irreducible] Short
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-! ## A fixed choice and a fixed change -/
theorem success_fixed (win : List Mark → Goal (scheme F T N) α) (test c d) (p : PK → Player F T N α) :
    (course F T N C test).success C win (fun y => IdealKeygen.Control.after F T N c d (p y.1.pk)) =
      Tamper.Strong.Steered.chance (IdealKeygen.Control.moved F T N C c d) (Tamper.Strong.Steered.rest F T N C test win p) := by
  refine congrArg (Env.random Oracle.dist).Pr ?_
  simp only [opening_eq, IdealKeygen.Control.moved, bm, mb, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => congrArg (Prog.draw (c.draw κ)) (funext fun κ' => ?_)
  refine (congrArg (· >>= _) (serve_after F T N C test (p κ.table.pk) (d.moved κ') (d.config F T N C κ' (Dealt.start F C
    { dealt F T N κ a K with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) κ.table })) [])).trans ((bm ..).trans ?_)
  rw [config_start]
  refine Eq.trans (bind_congr fun r => ?_) (mb ..).symm
  exact congrArg (· <$> win (Tamper.Strong.blank r.2.2) r.1 r.2.1)
    (funext fun _ => propext (and_congr_left' (and_iff_right rfl)))
theorem leads (c : Choice) (d : Change) : Leads (IdealKeygen.Control.moved F T N C c d) (passes c d) := by
  refine ⟨fun _ => sure_opens F T N C c d, congrArg ENNReal.toReal (measure_moved F T N C c d Short), fun some => ?_⟩
  obtain ⟨κ', pass, m⟩ : ∃ κ', Short (d.moved κ') ∧ κ' ∈ (keyGenDist.bind c.draw).support := by_contra fun none => some.ne' (by
    rw [passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
      ENNReal.toReal_zero])
  obtain ⟨κ, m, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨g, lucky, may⟩ := may_keys m
  exact ⟨g, (d.moved κ', _), lucky, pass, may.next (may_sample (PMF.mem_support_uniformOfFintype 0)
    (may_sample (PMF.mem_support_uniformOfFintype 0) ⟨κ', m', rfl⟩))⟩

/-! ## Each adversary -/
variable {F T N} in
/-- No change is made before the draw. -/
def Drawing (s : Bool × (Bool × Keys × Conf F T N) × List Entry) : Prop := Held C s.2.1 ∧ (s.1 = false → s.2.1.1 = false)
variable {F T N C} in
theorem Drawing.move {g test s} (u : Drawing C s) (x) : Sure g (answer F T N C test x s) fun r => Drawing C r.2 := by
  obtain ⟨b, ⟨b', κ, w⟩, l⟩ := s
  rcases x with x | c <;> rw [answer] <;> split_ifs with go
  · exact sure_map.2 ((Held.move (s := ((b', κ, w), l)) u.1 x).mono fun _ v => ⟨v.1, fun e =>
      (v.2 (go.resolve_left (Bool.eq_false_iff.1 e))).trans (u.2 e)⟩)
  · exact u
  · exact u
  obtain ⟨D, e⟩ := u.1.1 (u.2 (Bool.eq_false_iff.2 go))
  obtain rfl : w = D.start F C := e
  exact fun κ' _ => ⟨.start κ' { D with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) D.table } false, nofun⟩

/-! ## The claims -/
theorem same : Same := fun _ F T N C test A => by
  rw [plain_eq, IdealKeygen.forge, opening, bm]
  exact congrArg (Env.random Oracle.dist).Pr (bind_congr fun _ => bind_congr fun r =>
    congrArg (· <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2) (funext fun _ => propext and_assoc))
theorem plainWins : PlainWins := fun E F T N C test A => (same E F T N C test A).ge.trans (plain_le (course F T N C test)
  (Drawing C) (fun _ _ _ => ⟨.start .., fun _ => rfl⟩) (fun _ x _ u => u.move x) (fun _ u => u.1.2) A)
theorem won : Won := fun _ F T N C test c d msg few =>
  ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ =>
      ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩, ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩, fun _ _ _ _ _ _ => le_rfl⟩,
    by
      rw [forge, success_fixed F T N C _ test c d fun pk => (fun f => (f.origin, f.msg, [f.sig])) <$> Graupel.Control.breaker F T N pk msg]
      exact (leads F T N C c d).won few⟩
theorem twinsWin : TwinsWin := fun _ F T N C t I msg few many good any has pass test lie c d => by
  rw [forge, success_fixed F T N C _ test c d fun pk => Graupel.Control.stopped F T N lie pk t I msg t.signers >>= fun _ =>
    (fun p => (p.1.origin, p.1.msg, [p.1.sig, p.2])) <$> Graupel.Control.twins F T N pk msg]
  exact (leads F T N C c d).twins few many good any has pass lie
theorem picks : Picks := fun _ F T N C t I msg few many good any has pass _ _ fixed v' c d => by
  dsimp only
  rw [success_fixed F T N C _ Opens c d fun pk => (fun _ => pk) <$> Graupel.Control.stopped F T N (fun _ => v') pk t I msg t.signers]
  exact (leads F T N C c d).picks few many good any has pass fixed v'
theorem oracles_keep {G : Tamper.Strong.Course F T N (Reply F T N)}
    (h : ∀ z s, G.answer (.inl (.inl (.oracle z))) s = (·, s) <$> call z) (p : Prog Oracle Oracle.Ans α) (s) :
    ((Graupel.Control.asks F T N p).via fun x => call (R := Reply F T N) (Sum.inl (Sum.inl x))).serve G.answer s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact (congrArg (Prog.bind · _) (h z s)).trans (congrArg (Prog.ask z) (funext ih))
theorem random_same (win : List Mark → Goal (scheme F T N) α) (c d) (p : PK → Prog Oracle Oracle.Ans α) :
    (randomly F T N C).success C win (fun y => IdealKeygen.Control.after F T N c d (Graupel.Control.asks F T N (p y.1.pk))) =
      (course F T N C Opens).success C win fun y => IdealKeygen.Control.after F T N c d (Graupel.Control.asks F T N (p y.1.pk)) := by
  refine congrArg (Env.random Oracle.dist).Pr ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (bm ..).symm))
  refine congrArg (Prog.draw _) (funext fun κ => ?_)
  refine (congrArg (Prog.bind · _) (oracles_keep F T N (Functions.answer_oracle F T N C) _ _)).trans ((bm ..).trans (Eq.trans
    (bind_congr fun a => ?_) ((congrArg (Prog.bind · _) (oracles_keep F T N (G := course F T N C Opens)
      (answer_oracle F T N C Opens) _ _)).trans (bm ..)).symm))
  exact congrArg (· <$> win [] a _) (funext fun _ => propext (and_congr_left' ⟨fun e => ⟨rfl, of_decide_eq_true (Option.some.inj e)⟩,
    fun e => congrArg some (decide_eq_true e.2)⟩))
theorem random_plain (A : Adversary F T N) : (randomly F T N C).success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A =
    (prf F false).chance fun _ => (IdealKeygen.toPrf F T N C).run A () := by
  let l (f) (s : Keys × Conf F T N × Unit) (l) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) Bool :=
    (fun b => decide b) <$> (Graupel.Release.goal F T N l f s.2.1).via fun z => call (Sum.inr z)
  have e : IdealKeygen.toPrf F T N C = Functions.shape F T N C l := rfl
  rw [e]
  refine (Functions.success_random F T N C l _ A).trans (congrArg (fun p => (prf F false).chance fun _ => aside Oracle.dist p)
    (bind_congr fun y => bind_congr fun r => ?_))
  rw [Tamper.Strong.Steered.blank_fst]
  rfl
theorem random_real (A : Adversary F T N) : IdealKeygen.forge F T N C Opens A ≤
    (randomly F T N C).success C (fun l => Graupel.Release.goal F T N (l.map (·.1))) A + advantage (prf F) ((IdealKeygen.toPrf F T N C).run A ()) := by
  rw [random_plain]
  have a := (IdealKeygen.Top.forge_le F T N C A).trans (IdealKeygen.Top.real_le F T N C A)
  have b := le_abs_self (((prf F true).chance fun _ => (IdealKeygen.toPrf F T N C).run A ()) - (prf F false).chance fun _ => (IdealKeygen.toPrf F T N C).run A ())
  unfold advantage
  linarith
theorem random_won (c d msg) (few : #C < T) : (randomly F T N C).success C (Graupel.Release.Marks.pointGoal F T N) (fun y =>
    IdealKeygen.Control.after F T N c d ((fun f => (f.origin, f.msg, [f.sig])) <$> Graupel.Control.breaker F T N y.1.pk msg)) =
      passes c d := by
  obtain ⟨p, e⟩ : ∃ p : PK → Prog Oracle Oracle.Ans Many, ∀ pk, (fun f : Forgery types => ((f.origin, f.msg, [f.sig]) : Many)) <$>
    Graupel.Control.breaker F T N pk msg = Graupel.Control.asks F T N (p pk) := ⟨_, fun _ => (Common.via_map ..).symm⟩
  have w := (won E F T N C Opens c d msg few).2
  simp only [e] at w ⊢
  exact (random_same F T N C _ c d p).trans w
theorem claims : Claims := ⟨same, plainWins, fun _ _ _ _ _ _ => Tamper.Strong.Single.off_wins _,
  Tamper.Strong.Single.onePoint_ideal, won, twinsWin, picks,
  fun _ F T N C => ⟨fun A => ⟨random_plain F T N C A, random_real F T N C A,
    Tamper.Strong.Single.off_wins _ A⟩, random_won F T N C⟩⟩
end Graupel.IdealKeygen.Strong.Control
