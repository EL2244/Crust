import Steps.Join
import Steps.Callee
import Steps.KeptAll
import OneOracleAdaptive.EndG
import OneOracleAdaptive.EndM
import CoordinatorBinary.End
import CoordinatorBinary.BatchCoord.End
/-! The end theorems for all programs that follow the relation: x86-64 and AArch64. -/
namespace Threshold.Moulin.Free
open Skel Skel.Q Skel.Dist Classical Orc Processor Processor.Free On _root_.Threshold.Moulin.OneOracle

theorem of_holds {ε : Type} {B : Binary ε} {code bare F} (h : HoldsAll B code bare F) : EndsAll B code bare F :=
  ⟨endsInPlace h.1, endsSteady h.1 h.2.1, h.2.2⟩
/-- **At a valid layout, on inputs on which the program does not fault, the call ends**, carries out the program in constant time and
leaves free registers, stack and workspace at zero. -/
theorem carried (i : Bool) : EndsAll (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) := of_holds (On.carried i)
theorem asm_carried (i : Bool) :
    EndsAll (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) (fun _ => True) (shows (fun _ => JCode.j_asm) i) :=
  of_holds (On.asm_carried i)
theorem shown (i : Bool) : EndsShown (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) :=
  endsShown (On.carried i).1 (On.shown i)

theorem coordinator_carried (i : Bool) : (∃ F, EndsInPlace (phaseCoord JCode.phaseEntry i) JCode.phaseEntry (fun _ => False) F) ∧
    (∃ H : Caller _, H.Ok (phaseCoord JCode.phaseEntry i) JCode.phaseEntry) ∧ Served (phaseCoord JCode.phaseEntry i) JCode.phaseEntry :=
  (On.coordinator_carried i).imp_left (·.imp fun _ => endsInPlace)
theorem batchCoord_carried (i : Bool) : (∃ F, EndsInPlace (batchCoords JCode.batchEntry i) JCode.batchEntry (fun _ => False) F) ∧
    (∃ H : Caller _, H.Ok (batchCoords JCode.batchEntry i) JCode.batchEntry) ∧ Served (batchCoords JCode.batchEntry i) JCode.batchEntry :=
  (On.batchCoord_carried i).imp_left (·.imp fun _ => endsInPlace)

section
variable {x y v γ : Rat} {s q n k r g ν : Nat} {z : Size} (l : x ≤ y)
include l
theorem pick (o) {B} (p : reads (3 * (q + 2 ^ 33 * (n + 1))) B.solve) (h : Bounded dual y B γ q n k r g) : Bounded (form o) x B γ q n k r g :=
  have h : Bounded dual x B γ q n k r g := ⟨Rat.le_trans l h.1, h.2⟩
  match o with | none => h | some _ => .of p h
theorem pickH (o) {B} (p : reads (3 * (q + 2 ^ 33 * (n + 1))) B.solve) (h : BoundedH dual y B γ q n k r g) : BoundedH (form o) x B γ q n k r g :=
  have h : BoundedH dual x B γ q n k r g := ⟨Rat.le_trans l h.1, h.2⟩
  match o with | none => h | some _ => .of p h
theorem pickQ (o) {B} (p : ∀ t t', Target.ReadsQ (3 * (q + 2 ^ 33 * (n + 1))) (one B t t')) (h : BoundedQ dualQ y B γ s q n k r g) :
    BoundedQ (formQ o) x B γ s q n k r g :=
  have h : BoundedQ dualQ x B γ s q n k r g := by
    obtain ⟨⟨z₀, s1⟩, s2⟩ := h
    refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
    obtain ⟨z₁, s3⟩ := s1 z a b
    exact ⟨z₁, fun z' a' b' => Rat.le_trans l (s3 z' a' b')⟩
  match o with | false => h | true => .of p h
theorem pickA (o) {B} (p : reads (3 * z.all 0) B.solve) (h : OneOracle.Bounds dual y v B z ν γ) : OneOracle.Bounds (form o) x v B z ν γ :=
  have h : OneOracle.Bounds dual x v B z ν γ := ⟨below_le l h.1, h.2⟩
  match o with | none => h | some _ => .of p h
end

variable {X : Callee Bool Entry} (hX : Plays (moulin JCode.entry) JCode.entry X) (o : Option Bool) (u : Bool)
include hX
theorem coverQ {G W} (a : ∀ d, (W d).Fit) (A : QP G (CmdOn Bool) Ans Forgery) (x) (z : A.Budget (off (moulin JCode.entry) JCode.entry) 0 0) :
    Processor.wins (fun w c => step (machineBy JCode.entry X c.2) W w c.1) (start _) (fun o w => won (codeMachine JCode.entry) W w Fips.verify o)
      (A.den fun V => (asXof V).mapQ (·, x)) ≤ succ (prog JCode.entry) W Fips.verify ((wrapQ (shows JCode.entry) A).den asXof) := by
  have w := wins_le' hX (fun i => (On.carried i).1) tidy a Fips.verify (A.den fun U => (asXof U).mapQ (·, x))
    ((budget_bind (lift_free x _) fun t => born_free t z _).mono (Nat.le_refl _))
  have e : wrap (shows JCode.entry) (A.den fun U => (asXof U).mapQ (·, x)) = (wrapQ (shows JCode.entry) A).den asXof := by
    unfold QP.den
    rw [wrap_lift]
    simp only [wrap_born]
  rwa [e] at w
theorem coverA {W} (A : AdvA (CmdOn Bool) Forgery) (b : A.Budget (·.cost (off (moulin JCode.entry) JCode.entry) 0) 0) (a : ∀ d, (W d).Fit) :
    chance (adaptive (fun c : CmdOn Bool => some c.1) fun W s c => step0 (machineBy JCode.entry X c.2) W s c.1) (W, start _, ())
      (fun o s => won (codeMachine JCode.entry) s.1 s.2.1 Fips.verify o) A ≤ chance (stepA (prog JCode.entry)) (W, start _, ())
      (fun o s => won (prog JCode.entry) s.1 s.2.1 Fips.verify o) (wrapL (answer (shows JCode.entry)) (A.map id)) :=
  wins_leR (fun O => (steps0' hX (fun i => (On.carried i).1) tidy O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [won, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b a rfl
theorem coverTA {W C} (A : AdvA (TimedOn Bool) Forgery) (b : A.Budget (·.cost (offT (moulin JCode.entry) JCode.entry) 0) 0) (a : ∀ d, (W d).Fit) :
    chance (adaptive (fun c : TimedOn Bool => c.1.cmd) fun W s c => stepT (machineBy JCode.entry X c.2) W C s c.1) (W, start _, {})
      (fun o s => wonT (codeMachine JCode.entry) s.1 C Fips.verify o s.2) A ≤ chance (stepTA (prog JCode.entry) C) (W, start _, {})
      (fun o s => wonT (prog JCode.entry) s.1 C Fips.verify o s.2) (wrapL (answerT (shows JCode.entry)) (A.map id)) :=
  wins_leR (fun O => (stepsT' hX (fun i => (On.carried i).1) tidy O C).rel) Timed.cmd (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b a rfl

/-- **Static corruption**, with the reductions of the statements on the chosen programs. -/
theorem secure : Secure (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduce (shows JCode.entry) JCode.entry fits) :=
  fun W A q n k r g γ a b d e z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pick (wins_le' hX (fun i => (On.carried i).1) tidy a _ A z) o (reduce_few h W k r g e (budget_wrap f) (budget_wrap i))
      (back sameM.1 (secure_of h) W _ q n k r g γ a b d e (budget_wrap f) (budget_wrap i) (budget_wrap j) (budget_wrap l) (budget_wrap m))
theorem secureT : SecureT (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceT (shows JCode.entry) JCode.entry fits) :=
  fun W C A q n k r g γ a c b d e z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pick (wins_leT' hX (fun i => (On.carried i).1) tidy a A z) o (reduceT_few h W k r g C e (budget_wrapT f) (budget_wrapT i))
      (back sameM.2.1 (secureT_of h) W C _ q n k r g γ a c b d e (budget_wrapT f) (budget_wrapT i) (budget_wrapT j) (budget_wrapT l) (budget_wrapT m))
theorem hidden : Hidden (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceH (shows JCode.entry) JCode.entry fits) :=
  fun W A q n k r g γ a b d e z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pickH (wins_leL' hX (fun i => (On.carried i).1) tidy a _ (fun o s => .ret (decide (found (prog JCode.entry) W s o)))
        (fun O o w p p' t => by simp only [under_ret]; exact ind_le_of (ind_nonneg _) fun c => one_le_ind (found_of t c))
        (fun O o s f => by rw [under_ret]; exact one_le_ind (.inl f)) A z) o (reduceH_few h W k r g e (budget_wrap f) (budget_wrap i))
      (back sameM.2.2.1 (hidden_of h) W _ q n k r g γ a b d e (budget_wrap f) (budget_wrap i) (budget_wrap j) (budget_wrap l) (budget_wrap m))
theorem sure : Sure (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceS (shows JCode.entry) JCode.entry fits) :=
  fun W A q n k r g γ a b d e z f i j l m => refines.elim fun _ h =>
    have s := sure_of (refines_opened h.1) W _ q n k r g γ a b d e (budget_wrap f) (budget_wrap i) (budget_wrap j) (budget_wrap l) (budget_wrap m)
    ⟨Rat.le_trans (wins_leL' hX (fun i => (On.carried i).1) tidy a _ (fun _ s => lost W (prog JCode.entry) s) (fun O _ w _ _ t => On.lost_le O w t)
      (fun O _ s f => by rw [lost, if_pos f, under_ret, ind_true]) A z) s.1, s.2⟩
theorem secureQ : SecureQ (formQ u) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceQ (shows JCode.entry) JCode.entry fits) :=
  fun G W A x q n k r g γ a b d e p z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pickQ (coverQ hX a A x z) u (reduceQ_few h W k r g (budgetQ_wrap f) (budgetQ_wrap i))
      (back sameM.2.2.2.1 (secureQ_of h) G W _ q n k r g γ a b d e (plain_wrap p) (budgetQ_wrap f) (budgetQ_wrap i) (budgetQ_wrap j)
        (budgetQ_wrap l) (budgetQ_wrap m))
theorem secureTQ : SecureTQ (formQ u) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceTQ (shows JCode.entry) JCode.entry fits) :=
  fun G W C A x q n k r g γ a c b d e p z f i j l m => refines.elim fun _ h => by
    have h := refines_opened h.1
    have w := wins_leT' (C := C) hX (fun i => (On.carried i).1) tidy a (A.den fun U => (asXof U).mapQ (.base ·, x))
      ((budget_bind (lift_freeT x _) fun t => born_freeT t z _).mono (Nat.le_refl _))
    have v : wrapT (shows JCode.entry) (A.den fun U => (asXof U).mapQ (.base ·, x)) =
        (wrapTQ (shows JCode.entry) A).den fun U => (asXof U).mapQ .base := by
      unfold QP.den
      rw [wrapT_lift]
      simp only [wrapT_born]
    rw [v] at w
    exact pickQ w u (reduceTQ_few h W k r g C (budgetQ_wrapT f) (budgetQ_wrapT i))
      (back sameM.2.2.2.2.1 (secureTQ_of h) G W C _ q n k r g γ a c b d e (plain_wrapT p) (budgetQ_wrapT f) (budgetQ_wrapT i) (budgetQ_wrapT j)
        (budgetQ_wrapT l) (budgetQ_wrapT m))
theorem secureP : SecureP (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) ByRun.reductionOn :=
  fun t W A q n k r g γ a s b d e z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pick (wins_le' hX (fun i => (On.carried i).1) tidy a _ A z) o (per_few h t k r g e (budget_wrap f) (budget_wrap i))
      (back sameF.1 (ByRun.secure_of h) t W _ q n k r g γ a s b d e (budget_wrap f) (budget_wrap i) (budget_wrap j) (budget_wrap l) (budget_wrap m))
theorem securePQ : SecurePQ (formQ u) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) ByRun.reductionOnQ :=
  fun t G W A x q n k r g γ a s b d e p z f i j l m => refines.elim fun _ h => have h := refines_opened h.1
    pickQ (coverQ hX a A x z) u (perQ_few h t k r g (budgetQ_wrap f) (budgetQ_wrap i))
      (back sameF.2.1 (ByRun.secureQ_of h) t G W _ q n k r g γ a s b d e (plain_wrap p) (budgetQ_wrap f) (budgetQ_wrap i) (budgetQ_wrap j)
        (budgetQ_wrap l) (budgetQ_wrap m))

/-- **Adaptive corruption.** -/
theorem secureA : SecureA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOn :=
  fun W A z ν γ w b => Adaptive.blindOn.elim fun _ h => pickA (coverA hX A b fun d => (w.1 d).1) o (lateA_few h.1 (within_wrap id w))
    (back sameA.1 (Adaptive.secure_of h.1 h.2) W _ z ν γ (within_wrap id w))
theorem secureTA : SecureTA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnT :=
  fun W C A z ν γ c w b => Adaptive.blindOn.elim fun _ h => pickA (coverTA hX A b fun d => (w.1 d).1) o (lateT_few h.1 C (within_wrap id w))
    (back sameA.2.1 (Adaptive.secureT_of h.1 h.2) W C _ z ν γ c (within_wrap id w))
theorem secureG : SecureG (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Few.reductionOn :=
  fun t W A z ν γ s w b => Adaptive.blindOn.elim fun _ h => pickA (coverA hX A b fun d => (w.1 d).1) o (lateG_few h.1 t (within_wrap id w))
    (back sameF.2.2.1 (Few.secure_of h) t W _ z ν γ s (within_wrap id w))
theorem secureTG : SecureTG (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Few.reductionOnT :=
  fun t W C A z ν γ s c w b => Adaptive.blindOn.elim fun _ h => pickA (coverTA hX A b fun d => (w.1 d).1) o (lateTG_few h.1 t (within_wrap id w))
    (back sameF.2.2.2.1 (Few.secureT_of h) t W C _ z ν γ s c (within_wrap id w))
theorem sureA : SureA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnS :=
  fun W A z ν γ a => Adaptive.blindOn.elim fun _ h => below_le
    (wins_leR (stepsL' hX (fun i => (On.carried i).1) tidy) some ends_lost A a.2 (fun d => (a.1.1 d).1) ⟨nofun, nofun⟩)
    (Adaptive.sure_of h.1 h.2 W _ z ν γ (within_wrap id a.1))
theorem hiddenA : HiddenA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnH :=
  fun W A z ν γ a => Adaptive.blindOn.elim fun _ h => pickA
    (wins_leR (t := []) (stepsL' hX (fun i => (On.carried i).1) tidy) some (fun O => ⟨fun o W w t t' _ _ r => by
      simp only [under_ret]
      exact ind_le_of (ind_nonneg _) fun c => one_le_ind (found_of r c), fun o s f => by
      rw [under_ret]; exact one_le_ind (.inl f)⟩) A a.2 (fun d => (a.1.1 d).1) ⟨nofun, nofun⟩) o (lateH_few h.1 (within_wrap id a.1))
    (back sameA.2.2.2.2.1 (Adaptive.hidden_of h.1 h.2) W _ z ν γ (within_wrap id a.1))
theorem strongA : StrongA (form o) (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) OneOracle.reductionOnM :=
  fun W A z ν γ w b => Adaptive.blindOn.elim fun _ h => pickA
    (wins_leR (fun O => (stepsM' hX (fun i => (On.carried i).1) tidy O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
      simp only [wonM, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (w.1 d).1) rfl) o (cutM_few h.1 (within_wrap id w))
    (back sameA.2.2.2.2.2.1 (cut_strong h.1 h.2) W _ z ν γ (within_wrap id w))

end Threshold.Moulin.Free
