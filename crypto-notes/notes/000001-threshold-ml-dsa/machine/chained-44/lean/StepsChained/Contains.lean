import MoulinBinary.ContainsKit
import StepsChained.Stmt
/-! Controls: as MoulinBinary/Contains, for all programs that follow the relation. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Processor Test
open E2E (Y advMLWE succSTM)
variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {M : ι × Caller Entry → Machine XQ Lang.Store} (R : Reg XQ Y) (W : Num → Com) (C : Clock)

theorem free_case {red} (h : Free.Secure B code M red) (A : Prog (CmdOn ι) Ans Forgery)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let S := red W A n k r g
    succOn code M W A ≤
      21 / 20 * (g * (27 / 20 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 131 + seeds all n) + advKem k r S.kem + delta γ all n (k * r)) :=
  (h W A q n k r g γ hW hγ hq hn o b.xof b.call b.make b.run b.gen).1
theorem freeT_still {red} (h : Free.SecureT B code M red) (A : Prog (CmdOn ι) Ans Forgery) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let S := red W C (A.mapQ baseOn) n k r g
    succOn code M W (A.mapQ zeroedOn) ≤
      21 / 20 * (g * (27 / 20 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 131 + seeds all n) + advKem k r S.kem + delta γ all n (k * r)) :=
  Rat.le_trans (clock_on C A l) (h W C _ q n k r g γ hW c hγ hq hn (off_base o)
    (budget_up b.xof) (budget_up b.call) (budget_up b.make) (budget_up b.run) (budget_up b.gen)).1
theorem freeQ_case {red} (h : Free.SecureQ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W (.ofProg A) n k r g
    Large fun z => Large fun z' => succOn code M W A ≤
      21 / 20 * (21 / 20 * g * (137 / 100 * S.adv z z' + 1 / 2 ^ 130) + advKem k r S.kem + deltaQ γ all n (k * r) g) :=
  large_le (le_of (quantum_on R x A).symm) (h R W _ x q n k r g γ hW hγ hq hn (plain_ofProg _) (embed_budget R 0 o)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen)).1
theorem freeTQ_still {red} (h : Free.SecureTQ B code M red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W C (.ofProg (A.mapQ baseOn)) n k r g
    Large fun z => Large fun z' => succOn code M W (A.mapQ zeroedOn) ≤
      21 / 20 * (21 / 20 * g * (137 / 100 * S.adv z z' + 1 / 2 ^ 130) + advKem k r S.kem + deltaQ γ all n (k * r) g) :=
  large_le (both_on R x C A l) (h R W C _ x q n k r g γ hW c hγ hq hn (plain_ofProg _) (embed_budget R 0 (off_base o))
    (embed_budget R 1 (budget_up b.xof)) (embed_budget R 0 (budget_up b.call)) (embed_budget R 0 (budget_up b.make))
    (embed_budget R 0 (budget_up b.run)) (embed_budget R 0 (budget_up b.gen))).1
theorem freeQ_calls {red} (h : Free.SecureQ B code M red) (A : QP R (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59) (o : A.Budget (off B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.isXof) 1 q) (b1 : A.Budget (·.1.isCall) 0 n) (b2 : A.Budget (·.1.isMake) 0 k)
    (b3 : A.Budget (·.1.isKeyRun) 0 r) (b4 : A.Budget (·.1.isKeygen) 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W A n k r g
    Large fun z => Large fun z' => succOn code M W (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * g * (137 / 100 * S.adv z z' + 1 / 2 ^ 130) + advKem k r S.kem + deltaQ γ all n (k * r) g) :=
  (h R W A x q n k r g γ hW hγ hq hn u o b0 b1 b2 b3 b4).1
theorem freeTQ_calls {red} (h : Free.SecureTQ B code M red) (A : QP R (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 120) (hn : n ≤ 2 ^ 59) (o : A.Budget (offT B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.cost Cmd.isXof) 1 q) (b1 : A.Budget (·.1.cost Cmd.isCall) 0 n) (b2 : A.Budget (·.1.cost Cmd.isMake) 0 k)
    (b3 : A.Budget (·.1.cost Cmd.isKeyRun) 0 r) (b4 : A.Budget (·.1.cost Cmd.isKeygen) 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W C A n k r g
    Large fun z => Large fun z' => succOnT code M W C (A.den fun U => (asXof U).mapQ (.base ·, x)) ≤
      21 / 20 * (21 / 20 * g * (137 / 100 * S.adv z z' + 1 / 2 ^ 130) + advKem k r S.kem + deltaQ γ all n (k * r) g) :=
  (h R W C A x q n k r g γ hW c hγ hq hn u o b0 b1 b2 b3 b4).1
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.freeT_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeT_still
/-- info: 'Threshold.Moulin.Contains.freeQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeQ_case
/-- info: 'Threshold.Moulin.Contains.freeTQ_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTQ_still
/-- info: 'Threshold.Moulin.Contains.freeQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeQ_calls
/-- info: 'Threshold.Moulin.Contains.freeTQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.freeTQ_calls
/-- info: 'Threshold.Moulin.Contains.free_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.free_case
