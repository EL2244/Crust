import Adaptive.Contains
import Steps.Stmt
/-! Controls: the statements on forgery, with a clock, with quantum queries or under adaptive corruption, for each form of the term, on the program and
on binaries for all programs that follow the relation, bound each static classical play; with a clock, on coins that end in eight zero bytes. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Control Processor Test
open E2E (Y)
open OneOracle (Form FormQ Bounded BoundedQ)
variable {φ : Form} {ψ : FormQ}

theorem bounded_le {x x' S γ q n k r g} (e : x ≤ x') (h : Bounded φ x' S γ q n k r g) : Bounded φ x S γ q n k r g := ⟨Rat.le_trans e h.1, h.2⟩
theorem boundedQ_le {x x' S γ s q n k r g} (e : x ≤ x') (h : BoundedQ ψ x' S γ s q n k r g) : BoundedQ ψ x S γ s q n k r g := ⟨large_le e h.1, h.2⟩
theorem boundsA_le {x x' y S z ν γ} (e : x ≤ x') (h : OneOracle.Bounds φ x' y S z ν γ) : OneOracle.Bounds φ x y S z ν γ :=
  ⟨⟨Rat.le_trans e h.1.1, h.1.2⟩, h.2⟩
variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {M : ι × Caller Entry → Machine XQ Lang.Store}
  (R : Reg XQ Y) (W : Num → Com) (C : Clock)
theorem oneT_still {red} (h : OneOracle.SecureT φ code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    Bounded φ (succ (codeMachine code) W Fips.verify (A.mapQ zeroed)) (red W C (A.mapQ .base) n k r g) γ q n k r g :=
  bounded_le (clock_still _ C _ A l) (h W C _ q n k r g γ hW c hγ hq hn
    (budget_up b.xof) (budget_up b.call) (budget_up b.make) (budget_up b.run) (budget_up b.gen))
theorem oneQ_case {red} (h : OneOracle.SecureQ ψ code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    BoundedQ ψ (succ (codeMachine code) W Fips.verify A) (red R W (.ofProg A) n k r g) γ q q n k r g :=
  boundedQ_le (le_of (embed R _ W _ A).symm) (h R W _ q n k r g γ hW hγ hq hn (plain_ofProg _)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen))
theorem oneTQ_still {red} (h : OneOracle.SecureTQ ψ code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    BoundedQ ψ (succ (codeMachine code) W Fips.verify (A.mapQ zeroed)) (red R W C (.ofProg (A.mapQ .base)) n k r g) γ q q n k r g :=
  boundedQ_le (clock_both R _ C _ A l) (h R W C _ q n k r g γ hW c hγ hq hn (plain_ofProg _)
    (embed_budget R 1 (budget_up b.xof)) (embed_budget R 0 (budget_up b.call)) (embed_budget R 0 (budget_up b.make))
    (embed_budget R 0 (budget_up b.run)) (embed_budget R 0 (budget_up b.gen)))
theorem onePQ_case {red} (h : OneOracle.SecurePQ ψ code red) (A : Adv XQ) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    BoundedQ ψ (succ (codeMachine code) W Fips.verify A) (red m R W (.ofProg A) n k r g) γ q q n k r (g / m) :=
  boundedQ_le (le_of (embed R _ W _ A).symm) (h m R W _ q n k r g γ hW s hγ hq hn (plain_ofProg _)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen))
theorem oneA_case {red} (h : OneOracle.SecureA φ code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    OneOracle.Bounds φ (succ (codeMachine code) W Fips.verify A) 0 (red W (raised A) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ :=
  raised_static (W := W) _ _ A ▸ h W _ _ _ γ (within_plain hW hγ hq hn b)
theorem oneTA_still {red} (h : OneOracle.SecureTA φ code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves id A q n k r g) :
    OneOracle.Bounds φ (succ (codeMachine code) W Fips.verify (A.mapQ zeroed)) 0 (red W C (raised (A.mapQ .base)) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ :=
  boundsA_le (Rat.le_trans (clock_still _ C _ A l) (le_of (static_clock _ C _ _).symm)) (h W C _ _ _ γ c (within_raised (up := Timed.base) (fun _ => rfl) hW hγ hq hn b))
theorem free_case {red} (h : Free.Secure φ B code M red) (A : Prog (CmdOn ι) Ans Forgery)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    Bounded φ (succOn code M W A) (red W A n k r g) γ q n k r g :=
  h W A q n k r g γ hW hγ hq hn o b.xof b.call b.make b.run b.gen
theorem freeT_still {red} (h : Free.SecureT φ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    Bounded φ (succOn code M W (A.mapQ zeroedOn)) (red W C (A.mapQ baseOn) n k r g) γ q n k r g :=
  bounded_le (clock_on C A l) (h W C _ q n k r g γ hW c hγ hq hn (off_base o)
    (budget_up b.xof) (budget_up b.call) (budget_up b.make) (budget_up b.run) (budget_up b.gen))
theorem freeQ_case {red} (h : Free.SecureQ ψ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    BoundedQ ψ (succOn code M W A) (red R W (.ofProg A) n k r g) γ q q n k r g :=
  boundedQ_le (le_of (quantum_on R x A).symm) (h R W _ x q n k r g γ hW hγ hq hn (plain_ofProg _) (embed_budget R 0 o)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen))
theorem freeTQ_still {red} (h : Free.SecureTQ ψ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    BoundedQ ψ (succOn code M W (A.mapQ zeroedOn)) (red R W C (.ofProg (A.mapQ baseOn)) n k r g) γ q q n k r g :=
  boundedQ_le (both_on R x C A l) (h R W C _ x q n k r g γ hW c hγ hq hn (plain_ofProg _) (embed_budget R 0 (off_base o))
    (embed_budget R 1 (budget_up b.xof)) (embed_budget R 0 (budget_up b.call)) (embed_budget R 0 (budget_up b.make))
    (embed_budget R 0 (budget_up b.run)) (embed_budget R 0 (budget_up b.gen)))
theorem freePQ_case {red} (h : Free.SecurePQ ψ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    BoundedQ ψ (succOn code M W A) (red m R W (.ofProg A) n k r g) γ q q n k r (g / m) :=
  boundedQ_le (le_of (quantum_on R x A).symm) (h m R W _ x q n k r g γ hW s hγ hq hn (plain_ofProg _) (embed_budget R 0 o)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen))
theorem freeA_case {red} (h : Free.SecureA φ B code M red) (A : Prog (CmdOn ι) Ans Forgery)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    OneOracle.Bounds φ (succOn code M W A) 0 (red W (raised A) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ :=
  boundsA_le (le_of (raised_on code M A)) (h W _ _ _ γ (within_plain hW hγ hq hn b) (budget_raised 0 o))
theorem freeTA_still {red} (h : Free.SecureTA φ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    OneOracle.Bounds φ (succOn code M W (A.mapQ zeroedOn)) 0 (red W C (raised (A.mapQ baseOn)) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ :=
  boundsA_le (Rat.le_trans (clock_on C A l) (le_of (raised_onT code M C _)))
    (h W C _ _ _ γ c (within_raised (up := baseOn) (fun _ => rfl) hW hγ hq hn b) (budget_raised 0 (off_base o)))
theorem freeG_case {red} (h : Free.SecureG φ B code M red) (A : Prog (CmdOn ι) Ans Forgery) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    OneOracle.Bounds φ (succOn code M W A) 0 (red m W (raised A) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g / m, n⟩ (2 ^ 128) γ :=
  boundsA_le (le_of (raised_on code M A)) (h m W _ _ _ γ s (within_plain hW hγ hq hn b) (budget_raised 0 o))
theorem freeTG_still {red} (h : Free.SecureTG φ B code M red) (A : Prog (CmdOn ι) Ans Forgery) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    OneOracle.Bounds φ (succOn code M W (A.mapQ zeroedOn)) 0 (red m W C (raised (A.mapQ baseOn)) ⟨q, n, k, r, g, n⟩) ⟨q, n, k, r, g / m, n⟩ (2 ^ 128) γ :=
  boundsA_le (Rat.le_trans (clock_on C A l) (le_of (raised_onT code M C _)))
    (h m W C _ _ _ γ s c (within_raised (up := baseOn) (fun _ => rfl) hW hγ hq hn b) (budget_raised 0 (off_base o)))
theorem freeQ_calls {red} (h : Free.SecureQ ψ B code M red) (A : QP R (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (o : A.Budget (off B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.isXof) 1 q) (b1 : A.Budget (·.1.isCall) 0 n) (b2 : A.Budget (·.1.isMake) 0 k)
    (b3 : A.Budget (·.1.isKeyRun) 0 r) (b4 : A.Budget (·.1.isKeygen) 0 g) :
    BoundedQ ψ (succOn code M W (A.den fun U => (asXof U).mapQ (·, x))) (red R W A n k r g) γ q q n k r g :=
  h R W A x q n k r g γ hW hγ hq hn u o b0 b1 b2 b3 b4
theorem freeTQ_calls {red} (h : Free.SecureTQ ψ B code M red) (A : QP R (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (o : A.Budget (offT B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.cost Cmd.isXof) 1 q) (b1 : A.Budget (·.1.cost Cmd.isCall) 0 n) (b2 : A.Budget (·.1.cost Cmd.isMake) 0 k)
    (b3 : A.Budget (·.1.cost Cmd.isKeyRun) 0 r) (b4 : A.Budget (·.1.cost Cmd.isKeygen) 0 g) :
    BoundedQ ψ (succOnT code M W C (A.den fun U => (asXof U).mapQ (.base ·, x))) (red R W C A n k r g) γ q q n k r g :=
  h R W C A x q n k r g γ hW c hγ hq hn u o b0 b1 b2 b3 b4
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.oneT_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.oneT_still
/-- info: 'Threshold.Moulin.Contains.oneQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.oneQ_case
/-- info: 'Threshold.Moulin.Contains.oneTQ_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.oneTQ_still
/-- info: 'Threshold.Moulin.Contains.onePQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.onePQ_case
/-- info: 'Threshold.Moulin.Contains.oneA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.oneA_case
/-- info: 'Threshold.Moulin.Contains.oneTA_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.oneTA_still
/-- info: 'Threshold.Moulin.Contains.freeT_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeT_still
/-- info: 'Threshold.Moulin.Contains.freeQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeQ_case
/-- info: 'Threshold.Moulin.Contains.freeTQ_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTQ_still
/-- info: 'Threshold.Moulin.Contains.freePQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freePQ_case
/-- info: 'Threshold.Moulin.Contains.freeA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeA_case
/-- info: 'Threshold.Moulin.Contains.freeTA_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTA_still
/-- info: 'Threshold.Moulin.Contains.freeG_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeG_case
/-- info: 'Threshold.Moulin.Contains.freeTG_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTG_still
/-- info: 'Threshold.Moulin.Contains.freeQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeQ_calls
/-- info: 'Threshold.Moulin.Contains.freeTQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTQ_calls
/-- info: 'Threshold.Moulin.Contains.free_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.free_case
