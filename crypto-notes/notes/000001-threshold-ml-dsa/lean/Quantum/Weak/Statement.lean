import Quantum.Puncture.Statement
/-! # One-way to hiding by weak tests

The semi-classical lemma tests, before each layer of queries, whether some query lies in a set, and stops at a find. A
full test costs a factor of the depth d. A weak test with pass w keeps a part w of the amplitude on the set and finds
with the rest, so at w = 1 it does nothing and at w = 0 it is the full test. The distance between the run with no test
and the run with full tests is bounded by the chances of a find at a few passes between, which add up to a factor of the
order of log d in place of sqrt d on the roots of those chances. The argument is that of proofs/adaptive-quantum-kem.md.

The gain holds for terms of the chance of a find that do not grow with the pass, such as the advantage of a reduction.
A search term grows with the pass by Luck, as e^(2y), and the walk gains nothing on it. So a use bounds the finds at all
passes at once by an advantage and a search term, as Adaptive/Tables/Statement/Weak.lean does. Walk is the elementary
form. With one bound on the finds at all passes it costs 1 + 2 J sinh (ln d / (4 J)) times the root of that bound, which is
12.2 at d = 2^32 and J = 22. Statement/Sharp.lean has the better walk, with 11.26, and the claim on two hosts.

The run reads the game's state for its set, as Quantum.Puncture does, and a classical call in the set ends the run at
all passes. Limits. The test is one operation with no price, so a use must show a short reversible test from the
game's state, which compares each query with all hidden points, a turn by arccos w and a measurement. A turn that is off
by ε adds up to d ε to each root. At a pass between 0 and 1 the run reads the host's answers on the set, so the tester
must hold them. Statement/Steps.lean has the split of finds over many secrets, the stop at an exposure and the move of a key
to a challenger. A private oracle needs a PRF or an independent family. -/
noncomputable section
namespace Quantum.Weak
open Classical Common Textbook Puncture
variable {I Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-- The weak test with pass w on the basis states in P. Outcome 0 keeps the state, with the part on P scaled by w.
Outcome 1 is a find, with the part on P scaled by sqrt (1 - w²). -/
def trial (w : ℝ) (P : S.Basis → Prop) : Fin 2 → Matrix S.Basis S.Basis ℂ
  | 0 => .diagonal fun z => if P z then (w : ℂ) else 1
  | 1 => .diagonal fun z => if P z then ((√(1 - w ^ 2) : ℝ) : ℂ) else 0
variable (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The run under the host h with a weak test of pass w on the set hit before each layer. A classical call in hit is a
classical find, and one that stop marks, such as a message that exposes a secret, stops the run. -/
def weak (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop) (w : ℝ) : Tree S Q R α → σ → Tree S G RG (Verdict β)
  | .ret a, s => after (fin a s) fun b => .ret (.done b)
  | .draw p k, s => .draw p fun b => weak fin hit stop w (k b) s
  | .ask x k, s => if hit s x then .ret (.found false) else if stop s x then .ret .stopped
      else after (h x s) fun r => weak fin hit stop w (k r.1) r.2
  | .act m op k, s => .act m op fun o => weak fin hit stop w (k o) s
  | .layer l f k, s => .act 1 (trial w (Meets (hit s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (weak fin hit stop w k s)
      | 1 => .ret (.found true)
/-- The same run, which after a find in a layer measures the inputs and outputs them with the host's state. At a
classical find it outputs the point if cl is set, and else nothing. -/
def wreport (cl : Bool) (hit stop : σ → Q → Prop) (w : ℝ) : Tree S Q R α → σ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _ => .ret none
  | .draw p k, s => .draw p fun b => wreport cl hit stop w (k b) s
  | .ask x k, s => if hit s x then .ret (if cl then some ({x}, s) else none) else if stop s x then .ret none
      else after (h x s) fun r => wreport cl hit stop w (k r.1) r.2
  | .act m op k, s => .act m op fun o => wreport cl hit stop w (k o) s
  | .layer l f k, s => .act 1 (trial w (Meets (hit s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (wreport cl hit stop w k s)
      | 1 => .act _ (measure S) fun o =>
          .ret (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s))
/-- The same run with no test in layers, up to layer i, where it measures the inputs of that layer. It outputs the queried
points with the host's state. -/
def sample (hit stop : σ → Q → Prop) : Tree S Q R α → σ → ℕ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _, _ => .ret none
  | .draw p k, s, i => .draw p fun b => sample hit stop (k b) s i
  | .ask x k, s, i => if hit s x ∨ stop s x then .ret none else after (h x s) fun r => sample hit stop (k r.1) r.2 i
  | .act m op k, s, i => .act m op fun o => sample hit stop (k o) s i
  | .layer l f k, s, i => if i = 0 then .act _ (measure S) fun o =>
        .ret (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s))
      else .layer l (fun x => Prod.fst <$> (f x).serve h s) (sample hit stop k s (i - 1))
/-- The run with weak tests on the set test, which a classical call in halt ends. With i = some n it measures the inputs
of layer n before the test and outputs them. With i = none it outputs the point of the call that ends it. -/
def survey (test halt : σ → Q → Prop) (w : ℝ) : Tree S Q R α → σ → Option ℕ → Tree S G RG (Option (Set Q × σ))
  | .ret _, _, _ => .ret none
  | .draw p k, s, i => .draw p fun b => survey test halt w (k b) s i
  | .ask x k, s, i => if halt s x then .ret (if i = none then some ({x}, s) else none)
      else after (h x s) fun r => survey test halt w (k r.1) r.2 i
  | .act m op k, s, i => .act m op fun o => survey test halt w (k o) s i
  | .layer l f k, s, i => if i = some 0 then .act _ (measure S) fun o =>
        .ret (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s))
      else .act 1 (trial w (Meets (test s) l f)) fun
      | 0 => .layer l (fun x => Prod.fst <$> (f x).serve h s) (survey test halt w k s (i.map (· - 1)))
      | 1 => .ret none

variable {I' Q' α' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
/-- The program that runs A under L with weak tests. -/
def tested (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) : Over L (Verdict α') :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => weak L.host L.last hit stop w (A.tree y.1) y.2⟩
def reporter (A : Attacker I Q R α) (cl : Bool) (hit stop : L.σ → Q → Prop) (w : ℝ) : Over L (Option (Set Q × L.σ)) :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => wreport L.host cl hit stop w (A.tree y.1) y.2⟩
def sampled (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (n : ℕ) : Over L (Option (Set Q × L.σ)) :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => sample L.host hit stop (A.tree y.1) y.2 n⟩
def surveyed (A : Attacker I Q R α) (test halt : L.σ → Q → Prop) (w : ℝ) (n : Option ℕ) : Over L (Option (Set Q × L.σ)) :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => survey L.host test halt w (A.tree y.1) y.2 n⟩
/-- The output holds a point of the set W of that moment. -/
def Shows (W : σ → Q → Prop) (r : Option (Set Q × σ)) : Prop := ∃ y ∈ r, ∃ x ∈ y.1, W y.2 x
variable (E : Env Q' R') (i : I')
/-- The chance of an event V on the verdict at pass w. -/
def outcome (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) (V : Verdict α' → Prop) : ℝ :=
  chance L E i (tested L A hit stop w) V
/-- The chance of a find in a layer at pass w. -/
def found (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) : ℝ := chance L E i (tested L A hit stop w) (· = .found true)
/-- The chance of an event on the output at pass w, on the runs with no find and no stop. -/
def event (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) (P : α' → Prop) : ℝ :=
  chance L E i (tested L A hit stop w) fun v => ∃ b, v = .done b ∧ P b
/-- The weight on the set at the layers of the run with no test: the sum over layers of the chance that the measured
inputs meet the set of that moment. -/
def weight (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (d : ℕ) : ℝ :=
  ∑ n ∈ Finset.range d, chance L E i (sampled L A hit stop n) fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x
/-- The weight on W at the layers of the run with tests on another set, and the chance that this run ends at a
classical call in W. -/
def partWeight (A : Attacker I Q R α) (W test halt : L.σ → Q → Prop) (w : ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ Finset.range d, chance L E i (surveyed L A test halt w (some n)) (Shows W)
def partCalls (A : Attacker I Q R α) (W test halt : L.σ → Q → Prop) (w : ℝ) : ℝ :=
  chance L E i (surveyed L A test halt w none) (Shows W)
/-- The two forms of closeness that chain: roots within x and chances within 2 x. -/
def Near2 (p p' x : ℝ) : Prop := |√p - √p'| ≤ x ∧ |p - p'| ≤ 2 * x

/-! ## The claims -/
/-- Tested, reporting, sampled and surveyed runs are quantum programs with A's registers, slots and layers, whose classical calls are among
those of L's code on A's classical steps. -/
def Counts : Prop := Puncture.Each fun L _ i A _ c a k q d _ => ∀ cl hit stop w n m, 0 ≤ w → w ≤ 1 →
  let Good {β : Type} (B : Over L β) := B.Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 ∧ ∀ mark N,
    Law.Calls mark (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2 >>= fun r => L.last r.1 r.2) N →
    Law.Calls mark (B.tree i).skel N
  Good (tested L A hit stop w) ∧ Good (reporter L A cl hit stop w) ∧ Good (sampled L A hit stop n) ∧
    Good (surveyed L A hit stop w m)
/-- The chance of a classical find at pass w. -/
def calls (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) : ℝ := chance L E i (tested L A hit stop w) (· = .found false)
/-- The chance of a classical find or a stop at pass w. -/
def stops (A : Attacker I Q R α) (hit stop : L.σ → Q → Prop) (w : ℝ) : ℝ :=
  chance L E i (tested L A hit stop w) (fun v => v = .found false ∨ v = .stopped)
/-- Full tests are those of Quantum.Puncture, where stop marks messages alone. With no test the run is the game up to a
stop. The reporter outputs a point of the set exactly when the run finds in a layer, or, if cl is set, classically. -/
def Ends : Prop := Puncture.Each fun L E i A o _ _ _ _ _ _ => ∀ hit stop P, (∀ s x, stop s x → ¬ o x) →
  found L E i A hit stop 0 = finds L E i A hit stop true ∧
  (∀ V, outcome L E i A hit stop 0 V = chance L E i (watched L A hit stop) V) ∧
  found L E i A hit stop 1 = 0 ∧
  event L E i A hit stop 1 P ≤ pr (E.law (L.run A.shadow i)) P ∧
    pr (E.law (L.run A.shadow i)) P ≤ event L E i A hit stop 1 P + stops L E i A hit stop 1 ∧
  ∀ cl w, 0 ≤ w → w ≤ 1 → chance L E i (reporter L A cl hit stop w) (Shows hit) =
    found L E i A hit stop w + if cl then calls L E i A hit stop w else 0
/-- Two passes tanh y and tanh y' are near by the chances of a find in a layer at both, for each event that leaves out
such finds. It may hold classical finds and stops. -/
def Pairwise : Prop := Puncture.Each fun L E i A _ _ _ _ _ _ _ => ∀ hit stop (y y' : ℝ) V, ¬ V (.found true) → 0 ≤ y → 0 ≤ y' →
  Near2 (outcome L E i A hit stop (Real.tanh y) V) (outcome L E i A hit stop (Real.tanh y') V)
    (2 * Real.sinh (|y - y'| / 2) * (found L E i A hit stop (Real.tanh y) * found L E i A hit stop (Real.tanh y')) ^ (1 / 4 : ℝ))
/-- No test is near the pass tanh y by e^(-y) sqrt (d F). -/
def Last : Prop := Puncture.Each fun L E i A _ _ _ _ _ d _ => ∀ hit stop (y : ℝ) V, ¬ V (.found true) → 0 ≤ y →
  Near2 (outcome L E i A hit stop 1 V) (outcome L E i A hit stop (Real.tanh y) V)
    (√d * Real.exp (-y) * √(found L E i A hit stop (Real.tanh y)))
/-- The walk from full tests to no test through the passes tanh (j s). -/
def Walk : Prop := Puncture.Each fun L E i A _ _ _ _ _ d _ => ∀ hit stop (s : ℝ) (J : ℕ) V, ¬ V (.found true) → 0 < s →
  let F (j : ℕ) := found L E i A hit stop (Real.tanh (j * s))
  Near2 (outcome L E i A hit stop 1 V) (outcome L E i A hit stop 0 V)
    (∑ j ∈ Finset.range J, 2 * Real.sinh (s / 2) * (F (j + 1) * F j) ^ (1 / 4 : ℝ) + √d * Real.exp (-(J * s)) * √(F J))
/-- A search under weak tests, for one set (LuckTwo is the form for one secret among many). The host h₀ agrees with L's
host off the set. At the pass tanh y the chance of a find in a layer is at most 4 e^(2y) times the weight W on the set of
the run under h₀ with no test. The last clause bounds classical finds, at every pass, and no other event. -/
def Luck : Prop := Puncture.Each fun L E i A o _ a k _ d _ => ∀ (h₀ : Host L) hit stop (y : ℝ), 0 ≤ y →
  Law.Pointwise o (Sum.elim a fun _ => true) k h₀ → (∀ s x, ¬ hit s x → h₀ x s = L.host x s) →
  let W := weight (withHost L h₀) E i A hit stop d
  found L E i A hit stop (Real.tanh y) ≤ 4 * Real.exp (2 * y) * W ∧
    ∀ w, 0 ≤ w → w ≤ 1 → calls L E i A hit stop w ≤ (√(calls (withHost L h₀) E i A hit stop 1) + 2 * √(d * W)) ^ 2
/-- A set that is drawn apart from the game, which does not read it, and holds each point with chance at most μ, has
weight at most q μ and classical finds at most n μ in the mean, where n counts the classical calls that c marks. -/
def Thin : Prop := Puncture.Each fun L E i A _ c _ _ q d n => ∀ (κ : Type) (ω : PMF κ) (hit : κ → L.σ → _ → Prop) stop (μ : ℝ),
  0 ≤ μ → (∀ s x, pr ω (hit · s x) ≤ μ) → (∀ w s x, hit w s x → c x) →
  ∑' w, (ω w).toReal * weight L E i A (hit w) stop d ≤ q * μ ∧ ∑' w, (ω w).toReal * calls L E i A (hit w) stop 1 ≤ n * μ
/-- Luck for one part W of the tested set, as a reduction for one of many secrets needs it. The run is tested on W and
on the rest. The host h₀ agrees with L's host off W, and the run under h₀ is tested on the rest alone, at the same pass.
The reporter's finds in W, in layers, are at most 4 e^(2y) times the weight X of that run on W. Its classical finds in W
are those of the surveyed run, and grow as in Luck. W and the rest may overlap. -/
def LuckTwo : Prop := Puncture.Each fun L E i A o _ a k _ d _ => ∀ (h₀ : Host L) (W rest stop : L.σ → _ → Prop),
  Law.Pointwise o (Sum.elim a fun _ => true) k h₀ → (∀ s x, ¬ W s x → h₀ x s = L.host x s) →
  let hit s x := W s x ∨ rest s x; let halt s x := hit s x ∨ stop s x
  let X w := partWeight (withHost L h₀) E i A W rest halt w d
  (∀ y, 0 ≤ y → chance L E i (reporter L A false hit stop (Real.tanh y)) (Shows W) ≤ 4 * Real.exp (2 * y) * X (Real.tanh y)) ∧
  ∀ w, 0 ≤ w → w ≤ 1 → chance L E i (reporter L A true hit stop w) (Shows W) =
      chance L E i (reporter L A false hit stop w) (Shows W) + partCalls L E i A W hit halt w ∧
    partCalls L E i A W hit halt w ≤ (√(partCalls (withHost L h₀) E i A W rest halt w) + 2 * √(d * X w)) ^ 2
/-- Thin for the run that is tested on the rest, which does not read the part W. -/
def ThinTwo : Prop := Puncture.Each fun L E i A _ c _ _ q d n => ∀ (κ : Type) (ω : PMF κ) (W : κ → L.σ → _ → Prop) (rest stop : L.σ → _ → Prop) (μ w : ℝ),
  0 ≤ μ → (∀ s x, pr ω (W · s x) ≤ μ) → (∀ k s x, W k s x → c x) → 0 ≤ w → w ≤ 1 →
  let halt k s x := (W k s x ∨ rest s x) ∨ stop s x
  ∑' k, (ω k).toReal * partWeight L E i A (W k) rest (halt k) w d ≤ q * μ ∧
    ∑' k, (ω k).toReal * partCalls L E i A (W k) rest (halt k) w ≤ n * μ
def Claim : Prop := Counts ∧ Ends ∧ Pairwise ∧ Last ∧ Walk ∧ Luck ∧ Thin ∧ LuckTwo ∧ ThinTwo
end Quantum.Weak
