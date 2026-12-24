import MoulinBinary.ContainsKit
import MoulinBinary.QStmt
/-! Controls: the statements on binaries for quantum queries and with a clock bound each static classical play on the binaries;
with a clock, on coins that end in eight zero bytes. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Processor Test
open E2E (Y advMLWE succSTM)
variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} (R : Reg XQ Y) (W : Num → Com) (C : Clock)

/-- succOn is the chance that SecureOn bounds. -/
theorem secureOn_case {red} (h : SecureOn B code red) (A : Prog (CmdOn ι) Ans Forgery)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let S := red W A n k r g
    succOn code (machine B code) W A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r S.kem + delta γ all n (k * r)) :=
  (h W A q n k r g γ hW hγ hq hn o b.xof b.call b.make b.run b.gen).1
theorem secureOnT_still {red} (h : SecureOnT B code red) (A : Prog (CmdOn ι) Ans Forgery) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let S := red W C (A.mapQ baseOn) n k r g
    succOn code (machine B code) W (A.mapQ zeroedOn) ≤
      21 / 20 * (g * (153 / 100 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r S.kem + delta γ all n (k * r)) :=
  Rat.le_trans (clock_on C A l) (h W C _ q n k r g γ hW c hγ hq hn (off_base o)
    (budget_up b.xof) (budget_up b.call) (budget_up b.make) (budget_up b.run) (budget_up b.gen)).1
/-- Ticks are free. -/
theorem secureOnT_ticks {red} (h : SecureOnT B code red) (A : Prog (TimedOn ι) Ans Forgery) (c : 0 < C.per)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (offT B code) 0)
    (b0 : A.Budget (paid Cmd.isXof ·.1) q) (b1 : A.Budget (paid Cmd.isCall ·.1) n) (b2 : A.Budget (paid Cmd.isMake ·.1) k)
    (b3 : A.Budget (paid Cmd.isKeyRun ·.1) r) (b4 : A.Budget (paid Cmd.isKeygen ·.1) g) :
    let all := q + 2 ^ 33 * (n + 1)
    let S := red W C A n k r g
    succOnT code (machine B code) W C A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r S.kem + delta γ all n (k * r)) :=
  have e : ∀ f : Cmd XQ → Nat, (fun c : TimedOn ι => paid f c.1) = (·.1.cost f) := fun f => funext fun (c, _) => by cases c <;> rfl
  (h W C A q n k r g γ hW c hγ hq hn o (e _ ▸ b0) (e _ ▸ b1) (e _ ▸ b2) (e _ ▸ b3) (e _ ▸ b4)).1
theorem secureOnQ_case {red} (h : SecureOnQ B code red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W (.ofProg A) n k r g
    Large fun z => Large fun z' => succOn code (machine B code) W A ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * S.adv z z' + 1 / 2 ^ 194) + advKem k r S.kem + deltaQ γ q all n (k * r) g) :=
  large_le (le_of (quantum_on R x A).symm) (h R W _ x q n k r g γ hW hγ hq hn (plain_ofProg _) (embed_budget R 0 o)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen)).1
theorem secureOnTQ_still {red} (h : SecureOnTQ B code red) (A : Prog (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W C (.ofProg (A.mapQ baseOn)) n k r g
    Large fun z => Large fun z' => succOn code (machine B code) W (A.mapQ zeroedOn) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * S.adv z z' + 1 / 2 ^ 194) + advKem k r S.kem + deltaQ γ q all n (k * r) g) :=
  large_le (both_on R x C A l) (h R W C _ x q n k r g γ hW c hγ hq hn (plain_ofProg _) (embed_budget R 0 (off_base o))
    (embed_budget R 1 (budget_up b.xof)) (embed_budget R 0 (budget_up b.call)) (embed_budget R 0 (budget_up b.make))
    (embed_budget R 0 (budget_up b.run)) (embed_budget R 0 (budget_up b.gen))).1
theorem secureOnQ_calls {red} (h : SecureOnQ B code red) (A : QP R (CmdOn ι) Ans Forgery) (x : ι × Caller Entry)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (o : A.Budget (off B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.isXof) 1 q) (b1 : A.Budget (·.1.isCall) 0 n) (b2 : A.Budget (·.1.isMake) 0 k)
    (b3 : A.Budget (·.1.isKeyRun) 0 r) (b4 : A.Budget (·.1.isKeygen) 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W A n k r g
    Large fun z => Large fun z' => succOn code (machine B code) W (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * S.adv z z' + 1 / 2 ^ 194) + advKem k r S.kem + deltaQ γ q all n (k * r) g) :=
  (h R W A x q n k r g γ hW hγ hq hn u o b0 b1 b2 b3 b4).1
theorem secureOnTQ_calls {red} (h : SecureOnTQ B code red) (A : QP R (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (c : 0 < C.per)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (o : A.Budget (offT B code) 0 0)
    (u : Plain A) (b0 : A.Budget (·.1.cost Cmd.isXof) 1 q) (b1 : A.Budget (·.1.cost Cmd.isCall) 0 n) (b2 : A.Budget (·.1.cost Cmd.isMake) 0 k)
    (b3 : A.Budget (·.1.cost Cmd.isKeyRun) 0 r) (b4 : A.Budget (·.1.cost Cmd.isKeygen) 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let S := red R W C A n k r g
    Large fun z => Large fun z' => succOnT code (machine B code) W C (A.den fun U => (asXof U).mapQ (.base ·, x)) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * S.adv z z' + 1 / 2 ^ 194) + advKem k r S.kem + deltaQ γ q all n (k * r) g) :=
  (h R W C A x q n k r g γ hW c hγ hq hn u o b0 b1 b2 b3 b4).1
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.secureOnT_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnT_still
/-- info: 'Threshold.Moulin.Contains.secureOnQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnQ_case
/-- info: 'Threshold.Moulin.Contains.secureOnTQ_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnTQ_still
/-- info: 'Threshold.Moulin.Contains.secureOnQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnQ_calls
/-- info: 'Threshold.Moulin.Contains.secureOnTQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnTQ_calls
/-- info: 'Threshold.Moulin.Contains.secureOn_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOn_case
/-- info: 'Threshold.Moulin.Contains.secureOnT_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnT_ticks
