import Steps.End
import Steps.MoreJoin
import AdaptiveBinary.EndN
import MoulinBinary.EndN
/-! The further end theorems. -/
namespace Threshold.Moulin.Free
open Skel Skel.Q Skel.Dist Classical Orc Processor On _root_.Threshold.Moulin.OneOracle
open Guess (given_wrap given_wrapQ play_le play_leQ)

theorem pickS {x y γ z ν B} (l : x ≤ y) (o) (p : reads (3 * z.all 0) B.solve) (h : OneOracle.BoundsS dual y B z ν γ) : OneOracle.BoundsS (form o) x B z ν γ :=
  have h : OneOracle.BoundsS dual x B z ν γ := ⟨Rat.le_trans l h.1, h.2⟩
  match o with | none => h | some _ => .of p h
theorem play0_eq {ι code M} : play0 code M = Guess.play (fun c : CmdOn ι => some c.1) (fun W s c => step0 (M c.2) W s c.1) ()
    (Guess.won0 fun e => On.opened (code e)) := rfl
theorem playT_eq {ι code M} (K : Clock) : playT code M K = Guess.play (fun c : TimedOn ι => c.1.cmd) (fun W s c => stepT (M c.2) W K s c.1) {}
    (wonT (prog code) · K Fips.verify) := rfl
theorem strongT_by {ι B code tr} {X : Callee ι Entry} (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (o)
    {red : (Num → Com) → Clock → AdvA (Timed XQ) Many → Size → RedM × RedA × (E2E.Mat → List Fields.Fq → Dist E2E.Sis) × KemA}
    (f : ∀ W C A z ν γ, Moulin.Within Timed.cmd W A z ν γ → FewA z (red W C A z).1.solve ∧ FewA z (red W C A z).2.1.solve)
    (h : Moulin.StrongTA (fun e => On.opened (code e)) red) :
    StrongTA (form o) B code (machineBy code X) fun W K => liftA (answerT tr) id (red · K) W := fun W K A z ν γ c a b =>
  have le := fun ok => wins_leR (fin := wonMT (codeMachine code) K Fips.verify ok) (fin' := wonMT (prog code) K Fips.verify ok)
    (φ := id) (t := ({}, [])) (fun O => (stepsMT' hX hB hT O K).rel) Timed.cmd
    (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
      simp only [wonMT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl
  have k := OneOracle.back sameA.2.2.2.2.2.2.2.1 h W K _ z ν γ c (within_wrap id a)
  have p := f W K _ z ν γ (within_wrap (an := answerT tr) id a)
  ⟨pickA (le _) o p.1 k.1, pickA (le _) o p.2 k.2.1, below_le (le _) k.2.2⟩
theorem heard_by {ι B code tr room Rep} {X : Callee ι Entry} (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
    (h : Refines code room Rep) : Heard B code (machineBy code X) (On.reduceN tr code room) := by
  intro W A q n k r g γ a b d e z f i j l m
  have s := heard_of (refines_opened h) W (wrap tr (A.map (·.1))) q n k r g γ a b d e (budget_wrap (budget_map f _))
    (budget_wrap (budget_map i _)) (budget_wrap (budget_map j _)) (budget_wrap (budget_map l _)) (budget_wrap (budget_map m _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => heard_via' hX hB hT a O A _ z short_start
theorem strong_dual {ι B code tr} {X : Callee ι Entry} (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
    {red : (Num → Com) → AdvA (Cmd XQ) Many → Size → RedM} (h : Moulin.StrongA (fun e => On.opened (code e)) red) :
    StrongA dual B code (machineBy code X) (liftA (answer tr) id red) := fun W A z ν γ w b =>
  have k := OneOracle.back sameA.2.2.2.2.2.1 h W _ z ν γ (within_wrap id w)
  ⟨below_le (wins_leR (fun O => (stepsM' hX hB hT O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonM, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (w.1 d).1) rfl) k.1, k.2⟩
theorem strongT_dual {ι B code tr} {X : Callee ι Entry} (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
    {red : (Num → Com) → Clock → AdvA (Timed XQ) Many → Size → RedM × RedA × (E2E.Mat → List Fields.Fq → Dist E2E.Sis) × KemA}
    (h : Moulin.StrongTA (fun e => On.opened (code e)) red) :
    StrongTA dual B code (machineBy code X) fun W K => liftA (answerT tr) id (red · K) W := fun W K A z ν γ c a b =>
  have le := fun ok => wins_leR (fin := wonMT (codeMachine code) K Fips.verify ok) (fin' := wonMT (prog code) K Fips.verify ok)
    (φ := id) (t := ({}, [])) (fun O => (stepsMT' hX hB hT O K).rel) Timed.cmd
    (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
      simp only [wonMT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl
  have k := OneOracle.back sameA.2.2.2.2.2.2.2.1 h W K _ z ν γ c (within_wrap id a)
  ⟨⟨below_le (le _) k.1.1, k.1.2⟩, ⟨below_le (le _) k.2.1.1, k.2.1.2⟩, below_le (le _) k.2.2⟩
variable {X : Callee Bool Entry} (hX : Plays (moulin JCode.entry) JCode.entry X) (o : Option Bool) (u : Bool)
include hX
section
attribute [local irreducible] Guess.play QP.den
/-- **By a guess of the corrupt sets**: classical and quantum queries, without and with the clock. -/
theorem picked : Picked (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (Guess.reduceOn (shows JCode.entry) JCode.entry fits) :=
  fun W P _ γ q n k r g b w => refines.elim fun _ h => have h := refines_opened h.1
    summed ((back sameG.1 (Guess.secure_of h) W P _ γ q n k r g (given_wrap w)).below
      (play0_eq ▸ play_le (steps0' hX (fun i => (On.carried i).1) tidy) some () _ w.1 _ b)) fun β _ => pick Rat.le_refl o (guess0_few h (given_wrap w) β)
theorem pickedT : PickedT (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (Guess.reduceOnT (shows JCode.entry) JCode.entry fits) :=
  fun W K P _ γ q n k r g c b w => refines.elim fun _ h => have h := refines_opened h.1
    summed ((back sameG.2.1 (Guess.secureT_of h) W K P _ γ q n k r g c (given_wrap w)).below
      (playT_eq K ▸ play_le (stepsT' hX (fun i => (On.carried i).1) tidy · K) Timed.cmd {} _ w.1 _ b)) fun β _ => pick Rat.le_refl o (guessT_few h (given_wrap w) β)
theorem pickedQ : PickedQ (formQ u) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (Guess.reduceOnQ (shows JCode.entry) JCode.entry fits) :=
  fun G W P _ x γ q n k r g p b w => refines.elim fun _ h => have h := refines_opened h.1
    summed ((back sameG.2.2.1 (Guess.secureQ_of h) G W P _ γ q n k r g (plain_wrapL p) (given_wrapQ w)).below
      (play0_eq ▸ play_leQ id x (steps0' hX (fun i => (On.carried i).1) tidy) (fun _ => rfl) (fun _ _ => rfl) some () _ w.1 _ b))
      fun β _ => pickQ Rat.le_refl u (guessQ_few h (given_wrapQ w) β)
theorem pickedTQ : PickedTQ (formQ u) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (Guess.reduceOnTQ (shows JCode.entry) JCode.entry fits) :=
  fun G W K P _ x γ q n k r g c p b w => refines.elim fun _ h => have h := refines_opened h.1
    summed ((back sameG.2.2.2.1 (Guess.secureTQ_of h) G W K P _ γ q n k r g c (plain_wrapL p) (given_wrapQ w)).below
      (playT_eq K ▸ play_leQ Timed.base x (stepsT' hX (fun i => (On.carried i).1) tidy · K) (fun _ => rfl) (fun _ _ => rfl) Timed.cmd {} _ w.1 _ b))
      fun β _ => pickQ Rat.le_refl u (guessTQ_few h (given_wrapQ w) β)
end
/-- **Where a corruption reveals the coins of make.** -/
theorem secureS : SecureS (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnD :=
  fun W A z ν γ a b => Adaptive.blindOn.elim fun _ h => pickS
    (lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => shown_le (fixes0' hX (fun i => (On.carried i).1) tidy O) some
      (fun o s => won (codeMachine JCode.entry) s.1 s.2.1 Fips.verify o) (fun o s f => by simp only [won, f, if_true]) A _ _ b
      (fun d => (a.1 d).1) short_start) o (lateD_few h.1 (within_wrap id a))
    (back sameA.2.2.1 (Moulin.secureS_of h.1 h.2) W _ z ν γ (within_wrap id a))
theorem secureTS : SecureTS (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnTD :=
  fun W K A z ν γ c a b => Adaptive.blindOn.elim fun _ h => pickS
    (lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => shown_le (fixesT' hX (fun i => (On.carried i).1) tidy O K) Timed.cmd
      (fun o s => wonT (codeMachine JCode.entry) s.1 K Fips.verify o s.2) (fun o s f => by simp only [wonT, f, if_true]) A _ _ b
      (fun d => (a.1 d).1) short_start) o (lateTD_few h.1 K (within_wrap id a))
    (back sameA.2.2.2.1 (Moulin.secureTS_of h.1 h.2) W K _ z ν γ c (within_wrap id a))
theorem coverM {W} (ok) (A : AdvA (CmdOn Bool) Many) (b : A.Budget (·.cost (off (moulin JCode.entry) JCode.entry) 0) 0) (a : ∀ d, (W d).Fit) :
    winsM JCode.entry (machineBy JCode.entry X) W ok A ≤ chance (stepMA (prog JCode.entry)) (W, start _, [])
      (fun o s => wonM (prog JCode.entry) Fips.verify (ok o s) o s) (wrapL (answer (shows JCode.entry)) (A.map id)) :=
  wins_leR (fun O => (stepsM' hX (fun i => (On.carried i).1) tidy O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonM, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b a rfl
/-- **Counts of signatures.** -/
theorem boundA : BoundA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnB :=
  fun W A z ν γ w b => Adaptive.blindOn.elim fun _ h => pickA (coverM hX _ A b fun d => (w.1 d).1) o (lateB_few h.1 (within_wrap id w))
    (back sameA.2.2.2.2.2.2.1 (Adaptive.bound_of h.1 h.2) W _ z ν γ (within_wrap id w))
theorem singleA : SingleA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnC :=
  fun W A z ν γ w b => Adaptive.blindOn.elim fun _ h => below_le (coverM hX _ A b fun d => (w.1 d).1)
    (Adaptive.single_of h.1 h.2 W _ z ν γ (within_wrap id w))
theorem strongTA : StrongTA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) OneOracle.reductionOnMT := Adaptive.blindOn.elim fun _ h => by
  delta OneOracle.reductionOnMT
  exact strongT_by hX (fun i => (On.carried i).1) tidy o (cutT_few h.1) (cut_strongT h.1 h.2)
/-- The same on two oracles, with the reductions of Adaptive.strongOn and strongOnT. -/
theorem strong : StrongA dual (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnM := Adaptive.blindOn.elim fun _ h => by
  delta Adaptive.reductionOnM
  exact strong_dual hX (fun i => (On.carried i).1) tidy (Adaptive.strong_of h.1 h.2)
theorem strongT : StrongTA dual (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnMT := Adaptive.blindOn.elim fun _ h => by
  delta Adaptive.reductionOnMT
  exact strongT_dual hX (fun i => (On.carried i).1) tidy (Adaptive.strongT_of h.1 h.2 (E2E.AC.storeT (E2E.AG.hopsU _) (E2E.AC.hopCalm _)))
/-- **Disputes.** -/
theorem heard : Heard (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceN (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => heard_by hX (fun i => (On.carried i).1) tidy h.1
theorem heardA : HeardA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnN :=
  fun W A z ν γ a => Adaptive.blindOn.elim fun _ h => below_le
    (wins_leR (fun O => (steps0' hX (fun i => (On.carried i).1) tidy O).rel) some (fun O => ⟨fun o W w t _ hW hw e =>
      e ▸ heard_via' hX (fun i => (On.carried i).1) tidy hW O (.ret o) _ trivial (Short.left (s := (W, w, t)) hw), fun o s f => last_flag (w := s.left) O f o⟩)
      A a.2 (fun d => (a.1.1 d).1) rfl) (Adaptive.heard_of h.1 h.2 (E2E.AG.hopsU K) (E2E.AC.hopHeardA K) W _ z ν γ (within_wrap _ a.1))
end Threshold.Moulin.Free
