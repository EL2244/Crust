import Adaptive.Contains
import Moulin.Contains
import ByRun.Controls
/-! Controls: the statements with key generations counted by run bound each static classical play, for each m up to N − f;
with a clock, on coins that end in eight zero bytes. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Control Processor Test
open E2E (Y advMLWE succSTM)
variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} (R : Reg XQ Y) (W : Num → Com) (C : Clock)

theorem byRun_case {red} (h : ByRun.Secure code red) (A : Adv XQ) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let B := red m W A n k r g
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * ((g / m : Nat) * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) :=
  (h m W A q n k r g γ hW s hγ hq hn b.xof b.call b.make b.run b.gen).1
theorem byRunQ_case {red} (h : ByRun.SecureQ code red) (A : Adv XQ) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let B := red m R W (.ofProg A) n k r g
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * (21 / 20 * (g / m : Nat) * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) (g / m : Nat)) :=
  large_le (le_of (embed R _ W _ A).symm) (h m R W _ q n k r g γ hW s hγ hq hn (plain_ofProg _)
    (embed_budget R 1 b.xof) (embed_budget R 0 b.call) (embed_budget R 0 b.make) (embed_budget R 0 b.run) (embed_budget R 0 b.gen)).1
theorem secureG_case {red} (h : SecureG code red) (A : Adv XQ) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red m W (raised A) ⟨q, n, k, r, g, n⟩
    succ (codeMachine code) W Fips.verify A ≤ beside (keyed S q n (g / m) + checked n + 0) S.kem γ q n k r :=
  bounds_le (le_of (raised_static _ _ A).symm) (h m W _ _ _ γ s (within_plain hW hγ hq hn b))
theorem secureTG_still {red} (h : SecureTG code red) (A : Adv XQ) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red m W C (raised (A.mapQ .base)) ⟨q, n, k, r, g, n⟩
    succ (codeMachine code) W Fips.verify (A.mapQ zeroed) ≤ beside (keyed S q n (g / m) + checked n + 0) S.kem γ q n k r :=
  bounds_le (Rat.le_trans (clock_still _ C _ A l) (le_of (static_clock _ C _ _).symm)) (h m W C _ _ _ γ s c (within_raised (up := Timed.base) (fun _ => rfl) hW hγ hq hn b))
theorem secureOnG_case {red} (h : SecureOnG B code red) (A : Prog (CmdOn ι) Ans Forgery) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let S := red m W (raised A) ⟨q, n, k, r, g, n⟩
    succOn code (machine B code) W A ≤ beside (keyed S q n (g / m) + checked n + 0) S.kem γ q n k r :=
  bounds_le (le_of (static_on B code W _ A).symm) (h m W _ _ _ γ s (within_plain hW hγ hq hn b) (budget_raised 0 o))
theorem secureOnTG_still {red} (h : SecureOnTG B code red) (A : Prog (CmdOn ι) Ans Forgery) {m : Nat} (s : 0 < m ∧ ∀ d, m + (W d).f ≤ (W d).N) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let S := red m W C (raised (A.mapQ baseOn)) ⟨q, n, k, r, g, n⟩
    succOn code (machine B code) W (A.mapQ zeroedOn) ≤ beside (keyed S q n (g / m) + checked n + 0) S.kem γ q n k r :=
  bounds_le (Rat.le_trans (clock_on C A l) (le_of (static_onT B code W C _ _).symm))
    (h m W C _ _ _ γ s c (within_raised (up := baseOn) (fun _ => rfl) hW hγ hq hn b) (budget_raised 0 (off_base o)))
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.byRun_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.byRun_case
/-- info: 'Threshold.Moulin.Contains.byRunQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.byRunQ_case
/-- info: 'Threshold.Moulin.Contains.secureG_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureG_case
/-- info: 'Threshold.Moulin.Contains.secureTG_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureTG_still
/-- info: 'Threshold.Moulin.Contains.secureOnG_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnG_case
/-- info: 'Threshold.Moulin.Contains.secureOnTG_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnTG_still
/-- info: 'Threshold.Moulin.Control.per_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.per_static
/-- info: 'Threshold.Moulin.Control.per_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.per_quantum
/-- info: 'Threshold.Moulin.Control.per_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.per_on
/-- info: 'Threshold.Moulin.Control.per_onQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.per_onQ
/-- info: 'Threshold.Moulin.Control.per_try' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.per_try
