import Moulin.ContainsKit
/-! Controls: the statements for quantum queries and with a clock bound each static classical play with the same budgets;
with a clock, on coins that the clock dates. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Test
open E2E (Y advMLWE succSTM)
variable {code : Entry → Lang.Proc} (R : Reg XQ Y) (W : Num → Com) (C : Clock)

/-- **SecureT bounds the static play on coins that end in eight zero bytes, with the bound of Secure.** -/
theorem secureT_still {red} (h : SecureT code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W C (A.mapQ .base) n k r g
    succ (codeMachine code) W Fips.verify (A.mapQ zeroed) ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) :=
  Rat.le_trans (clock_still _ C _ A l) (h W C _ q n k r g γ hW c hγ hq hn
    (budget_up b.xof) (budget_up b.call) (budget_up b.make) (budget_up b.run) (budget_up b.gen)).1
/-- Ticks are free, and while they add up to less than the lifetime they only date the coins. -/
theorem secureT_ticks {red} (h : SecureT code red) (A : Prog (Timed XQ) Ans Forgery) (c : 0 < C.per) {L : Nat} (t : A.Budget ticks L) (l : L < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b0 : A.Budget (paid Cmd.isXof) q) (b1 : A.Budget (paid Cmd.isCall) n) (b2 : A.Budget (paid Cmd.isMake) k)
    (b3 : A.Budget (paid Cmd.isKeyRun) r) (b4 : A.Budget (paid Cmd.isKeygen) g) :
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W C A n k r g
    succ (codeMachine code) W Fips.verify (flat C id (fun _ x => x) A 0) ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) :=
  Rat.le_trans (clock_contains _ C _ A t l) (h W C _ q n k r g γ hW c hγ hq hn
    (paid_cost b0) (paid_cost b1) (paid_cost b2) (paid_cost b3) (paid_cost b4)).1
/-- **SecureQ and SecureTQ bound the classical play.** -/
theorem secureQ_case {red} (h : SecureQ code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let B := red R W (.ofProg A) n k r g
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g) :=
  classical_case h R W A q n k r g γ hW hγ hq hn b.xof b.call b.make b.run b.gen
theorem secureTQ_still {red} (h : SecureTQ code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 32 * (n + 1)
    let B := red R W C (.ofProg (A.mapQ .base)) n k r g
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.mapQ zeroed) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g) :=
  large_le (clock_both R _ C _ A l) (h R W C _ q n k r g γ hW c hγ hq hn (plain_ofProg _)
    (embed_budget R 1 (budget_up b.xof)) (embed_budget R 0 (budget_up b.call)) (embed_budget R 0 (budget_up b.make))
    (embed_budget R 0 (budget_up b.run)) (embed_budget R 0 (budget_up b.gen))).1
/-- A call in superposition counts as a query, and as no move. -/
theorem secureQ_calls {red} (h : SecureQ code red) (A : QAdv R)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (u : Plain A) (b0 : A.Budget Cmd.isXof 1 q) (b1 : A.Budget Cmd.isCall 0 n) (b2 : A.Budget Cmd.isMake 0 k)
    (b3 : A.Budget Cmd.isKeyRun 0 r) (b4 : A.Budget Cmd.isKeygen 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let B := red R W A n k r g
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g) :=
  (h R W A q n k r g γ hW hγ hq hn u b0 b1 b2 b3 b4).1
theorem secureTQ_calls {red} (h : SecureTQ code red) (A : QP R (Timed XQ) Ans Forgery) (c : 0 < C.per)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (u : Plain A) (b0 : A.Budget (·.cost Cmd.isXof) 1 q) (b1 : A.Budget (·.cost Cmd.isCall) 0 n) (b2 : A.Budget (·.cost Cmd.isMake) 0 k)
    (b3 : A.Budget (·.cost Cmd.isKeyRun) 0 r) (b4 : A.Budget (·.cost Cmd.isKeygen) 0 g) :
    let all := q + 2 ^ 32 * (n + 1)
    let B := red R W C A n k r g
    Large fun z => Large fun z' => succT (codeMachine code) W C Fips.verify (A.den fun U => (asXof U).mapQ .base) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g) :=
  (h R W C A q n k r g γ hW c hγ hq hn u b0 b1 b2 b3 b4).1
/-- A bound for all large lists is a bound for some lists. -/
theorem large_some {X : Type} {P : List X → Prop} (h : Large P) : ∃ z, P z := by
  obtain ⟨z, k⟩ := h
  have : ∃ u : List X, u.Nodup ∧ ∀ x ∈ z, x ∈ u := by
    clear k
    induction z with
    | nil => exact ⟨[], .nil, nofun⟩
    | cons a z ih =>
      obtain ⟨u, n, m⟩ := ih
      by_cases c : a ∈ u
      · exact ⟨u, n, List.forall_mem_cons.2 ⟨c, m⟩⟩
      · exact ⟨a :: u, List.nodup_cons.2 ⟨c, n⟩, List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x y => List.mem_cons_of_mem _ (m x y)⟩⟩
  exact this.elim fun u e => ⟨u, k u e.1 e.2⟩
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.secureT_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureT_still
/-- info: 'Threshold.Moulin.Contains.secureT_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureT_ticks
/-- info: 'Threshold.Moulin.Contains.secureQ_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureQ_case
/-- info: 'Threshold.Moulin.Contains.secureTQ_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureTQ_still
/-- info: 'Threshold.Moulin.Contains.large_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.large_some
/-- info: 'Threshold.Moulin.Test.embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Test.embed
/-- info: 'Threshold.Moulin.Test.classical_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Test.classical_case
/-- info: 'Threshold.Moulin.Contains.secureQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureQ_calls
/-- info: 'Threshold.Moulin.Contains.secureTQ_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureTQ_calls
