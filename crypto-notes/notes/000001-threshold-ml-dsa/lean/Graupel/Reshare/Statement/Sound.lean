import Graupel.Reshare.Statement.ZeroRows
import Graupel.Statement.Resharing.Steps
/-! # Graupel's resharing: the test on the lists, with its premises joined

The file ZeroRows gives the lemmas on the three encryptions of zero one by one. This file joins them, at the figures that
their proofs give, and ties them to the test that a party runs.

Three of the premises differ in kind. A party tests that the halves are spread when it loads the table, so that premise
is part of the event and costs nothing. The protocol has no test that the halves are not bad, so that chance is a term of
the bound. That the errors are short is a property of the dealer's table, and stays a premise here. With fewer than t honest
new parties all claims on false shares are void.

The bound is for each set of weights that is tried. Corrupt new parties may send their bytes last, so a classical
adversary may try one set for each call of the oracle that gives the weights. An adversary that picks the honest
parties after it has seen the lists gains a factor, the number of sets that it could pick. Calls in superposition are
not covered here. The claims on the game, with static corruption, are TrueShares and QuantumTrueShares in
Statement/Resharing. -/
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Graupel.Reshare.Range Graupel.Proof Graupel.Proof.Bind
open Common (each)
open scoped ENNReal

/-! ## False shares -/
/-- The halves c0 of the three rows that encrypt zero under key, with the uniform halves c1 and the errors e. -/
def bodies (key : RQ) (c1 : Fin 3 → RQ) (e : Fin 3 → Coefficients) (r : Fin 3) : RQ := -c1 r * key + ringElement (e r)
/-- The true lists of all parties of H pass the forty tests together, and their shares F are not a sharing of key. -/
def Cheated (t : ℕ) (H : Finset ℕ) (key : RQ) (c1 : Fin 3 → RQ) (e : Fin 3 → Coefficients) (F : ℕ → RQ)
    (b : ℕ → Fin 40 → ZMod Q) (rho : Fin 40 → Fin 46080 → ℤ) : Prop :=
  Tested (Under (2 ^ 85)) t H (bodies key c1 e) c1 F b rho ∧ ¬ Shares t H F key
/-- One draw of the weights, for halves that are spread and not bad, short errors, and t or more honest parties whose
shares and blinds are fixed before the draw. The main term is (65 / 4096) ^ 40, about 2 ^ (-239.1). -/
def OneDraw : Prop := ∀ t H key c1 e F b, Fits t H c1 e →
  Range.chance (vectors 46080) (Cheated t H key c1 e F b) ≤ 2 ^ (-239 : ℝ)
/-- For each B up to 2 ^ 92.01, uniform halves are bad with chance at most 2 ^ (-482000). -/
def BadRare : Prop := ∀ B : ℕ, (B : ℝ) ≤ 2 ^ (92.01 : ℝ) → Range.chance halves (Bad B) ≤ 2 ^ (-482000 : ℝ)
/-- What is fixed before a try at the weights: the threshold, the candidate sets of honest parties, all shares and all
blinds. -/
structure Plan where (t : ℕ) (sets : Finset (Finset ℕ)) (F : ℕ → RQ) (b : ℕ → Fin 40 → ZMod Q)
/-- At most m candidate sets, each of t or more parties among 1 to 128. -/
def Plan.Sized (p : Plan) (m : ℕ) : Prop := #p.sets ≤ m ∧ ∀ H ∈ p.sets, H ⊆ Icc 1 128 ∧ p.t ≤ #H
/-- The weights of n tries. -/
abbrev Tries (n : ℕ) := Fin n → Fin 40 → Fin 46080 → ℤ
/-- The plan of try j reads the weights of earlier tries alone. -/
def Before {n : ℕ} (plan : Fin n → Tries n → Plan) : Prop :=
  ∀ j w w', (∀ j' < j, w j' = w' j') → plan j w = plan j w'
/-- One bound over uniform halves and n tries at the weights. The key, the errors and the plans may read the halves.
The errors have norm at most 42,200, and each plan reads the weights of earlier tries alone. The event is that the
halves pass the spread test and that false shares pass in some try, for one of its m sets. -/
def Joined : Prop := ∀ (n m : ℕ) (key : (Fin 3 → RQ) → RQ) (e : (Fin 3 → RQ) → Fin 3 → Coefficients)
  (plan : (Fin 3 → RQ) → Fin n → Tries n → Plan), (∀ c1 r, Bind.norm (e c1 r) ≤ 42200) → (∀ c1, Before (plan c1)) →
  (∀ c1 j w, (plan c1 j w).Sized m) →
  Range.chance (halves.bind fun c1 => (each n fun _ => vectors 46080).map (c1, ·)) (fun (c1, w) => Spread c1 ∧
    ∃ j, let p := plan c1 j w; ∃ H ∈ p.sets, Cheated p.t H (key c1) c1 (e c1) p.F p.b (w j)) ≤
    n * (m * 2 ^ (-239 : ℝ)) + 2 ^ (-482000 : ℝ)

/-! ## The test that a party runs -/
/-- The party at the point i. -/
def partyAt (i : ℕ) : Party := .ofNat 128 (i - 1)
/-- The coefficients that these files read are those of the protocol. Let one reply l pass a party's test, and hold the
true list of each party of H under the same weights. Then these lists pass together. In the protocol this is the state
in which all honest new parties have stored under one handle, unless the hash collides. That step is not part of this
claim, and TrueShares covers it in the game. -/
def Tied : Prop := (∀ (x : RQ) (k : Fin 15360), coefs x k = coefficients x k) ∧
  ∀ (table : Table) (w : Weights) (T N : ℕ) (H : Finset Party) (p l : Party → _), 0 < T → Reshare.Passes T N l →
    (∀ i ∈ H, i.val < N ∧ l i = listOf table w (p i)) →
    Tested (Under (2 ^ 85)) T (H.image (·.val + 1)) (fun z => (zeroRow table z).1) (fun z => (zeroRow table z).2)
      (fun i => (p (partyAt i)).1) (fun i => (p (partyAt i)).2) w

/-! ## True shares -/
/-- The weighted sum of the errors. -/
def errorSum (e : Fin 3 → Coefficients) (rho : Fin 46080 → ℤ) : ZMod Q := Range.inner rho (joined fun r => ringElement (e r))
/-- If F is a sharing of key and the blinds b share the value β, then the listed values share the weighted sum of the
errors plus β. -/
def HonestValue : Prop := ∀ t H key c1 e (F : ℕ → RQ) (b : ℕ → ZMod Q) β rho, Shares t H F key → Shares t H b β →
  Shares t H (fun i => Range.inner rho (joined fun r => bodies key c1 e r + c1 r * F i) + b i) (errorSum e rho + β)
/-- With short errors and weights in range, that sum is at most 2 ^ 30.91 in size. -/
def SmallSum : Prop := ∀ e rho, (∀ r, Bind.norm (e r) ≤ 42200) → (∀ k, -128 ≤ rho k ∧ rho k < 128) →
  ∃ z : ℤ, |(z : ℝ)| ≤ 2 ^ (30.91 : ℝ) ∧ errorSum e rho = z
/-- So true shares pass all forty tests for sure, if the blinds share values under 2 ^ 85 - 2 ^ 31. No claim here bounds
the blinds. -/
def HonestPass : Prop := ∀ t H key c1 e F (b : ℕ → Fin 40 → ZMod Q) (β : Fin 40 → ZMod Q),
  (∀ r, Bind.norm (e r) ≤ 42200) → Shares t H F key → (∀ l, Shares t H (b · l) (β l) ∧ Under (2 ^ 85 - 2 ^ 31) (β l)) →
  Range.chance (vectors 46080) (Tested (Under (2 ^ 85)) t H (bodies key c1 e) c1 F b) = 1
/-- The three claims on true shares. -/
def Honest : Prop := HonestValue ∧ SmallSum ∧ HonestPass
end Graupel.Reshare.ZeroRows
