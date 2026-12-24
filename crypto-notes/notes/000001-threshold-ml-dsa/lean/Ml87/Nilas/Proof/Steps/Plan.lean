import Ml87.Nilas.Statement.Bound
import Ml87.Nilas.Proof.Labels
import ShortLived.Proof.Veiled
-- A copy of `Nilas.Proof.Steps.Plan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the bound that pays each rule on commitments once

1. `Splits`: forged vouches and two signatures at one point, as before; no vouch is tested after this step.
2. `Collides`: no Reveal on another message has the message's digest.
3. `ToEarly`: `toBox` plays the game and makes the commitments of all runs in the box `ShortLived.Veiled`, under the handles
   (run, 0) for a share and (run, k + 1) for nonce `k`. In the early world this is the game itself, corruptions included.
4. `Veiled.Veiling` passes to the late world, once.
5. `Guesses`: a union bound over the run `u` that wins, in the late world.
6. `Veiled.Deferring` draws the secrets of run `u` when they are shown, and `FromLate` finds the one-signer game played by
   `toCore u`. -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Nilas.Plan
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## Events -/
abbrev Event := (Rho × Mat) → Output I → State P I → Vouch → List (Vec 8 (ZMod 16)) → Code I.PK P.b Prop
/-- The verifier's tests but the vouches pass on distinct signatures, and the condition `E` holds. -/
def passesIf (E : Event P I) (x : (Rho × Mat) × Output I × State P I) : Code I.PK P.b Prop := do
  let ok ← tests P I x.1 x.2.1
  let v ← certVouch P I x.1 x.2.1
  let pts ← x.2.1.sigs.mapM fun s => (·.2.1) <$> recompute hashH (x.2.1.c.pk x.1) (formatted x.2.1.ctx x.2.1.M) s
  let e ← E x.1 x.2.1 x.2.2 v pts
  pure (ok ∧ x.2.1.sigs.Nodup ∧ e)
/-- At most `U` runs were made, digests and points are distinct, and one of the runs in `runs` wins. -/
def among (U : ℕ) (runs : Finset ℕ) : Event P I := fun a out g v pts => do
  let d ← apart P I a out g v
  pure (d ∧ pts.Nodup ∧ g.next ≤ U ∧ ∃ ℓ ∈ runs, WinningRun a out g v ℓ)

/-! ## All runs through the box -/
variable (U : ℕ)
/-- The verdict: one of `runs` wins. -/
def verdict (runs : Finset ℕ) (out : Output I) (s : Held P I) : Code I.PK P.b Bool :=
  (fun p : Prop => decide p) <$> passesIf P I (among P I U runs) (s.1.1, out, s.2)
def toBox (n : ℕ) (runs : Finset ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  ⟨Held P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (first P I n).via (routeOwn P I U), boxHost P I U,
    fun out s => (verdict P I U runs out s).via (routeOwn P I U)⟩
/-- The late world in which the secrets of the handles `J` are drawn when shown. -/
abbrev lateBox (J : Set (Handle P U)) := Veiled.late Seed Dig Pair (Label.Pd P.b) J

/-! ## The steps -/
def Splits : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n qS U w qI : ℕ)
  (𝒜 : Adversary P I), Given P I qS U w qI 𝒜 →
  chance P I n 𝒜 ≤ outside P I n w 𝒜 + (real P I).prob (run P I n 𝒜 >>= passesIf P I (honest P I))
def Collides : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ)
  (𝒜 : Adversary P I) (v : Rules), Given P I qS U w qI 𝒜 → v.Bounds Move.isOracle 𝒜 →
  (real P I).prob (run P I n 𝒜 >>= passesIf P I (honest P I)) ≤
    (real P I).prob (run P I n 𝒜 >>= passesIf P I (honestApart P I)) + v.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
def ToEarly : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Adversary P I),
  Given P I qS U w qI 𝒜 → (real P I).prob (run P I n 𝒜 >>= passesIf P I (honestApart P I)) ≤
    (Veiled.early (Handle P U) Seed Dig Pair (Label.Pd P.b)).chance ((toBox P I U n (Finset.range U)).run 𝒜)
def Guesses : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n U : ℕ) (𝒜 : Adversary P I),
  (lateBox P U ∅).chance ((toBox P I U n (Finset.range U)).run 𝒜) ≤
    ∑ u ∈ Finset.range U, (lateBox P U ∅).chance ((toBox P I U n {u}).run 𝒜)
def FromLate : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n U u : ℕ) (𝒜 : Adversary P I),
  (lateBox P U {h | h.1.val = u}).chance ((toBox P I U n {u}).run 𝒜) ≤ ShortLived.chance (signer P) (toCore P I n U u 𝒜)
/-- An oracle call is one call of the box or one private call, the layer makes no call of the box's oracle itself, and a
move makes at most `T + 1` counted messages. -/
def BoxCounts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Adversary P I) (runs : Finset ℕ),
  Given P I qS U w qI 𝒜 → (toBox P I U n runs).Profile Move.isOracle Veiled.Call.isAsk (max · 1) ∧
  (toBox P I U n runs).Own Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 0 ∧
  Law.Calls Veiled.Call.counts ((toBox P I U n runs).run 𝒜 ()) ((P.T + 1) * qS)
def CoreRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ)
  (𝒜 : Adversary P I) (v : Rules), Given P I qS U w qI 𝒜 → v.Bounds Move.isOracle 𝒜 → ∀ u,
  (v.under (fun k => max k 2) (own P n qS w qI)).Bounds ShortLived.Move.isHash (toCore P I n U u 𝒜) ∧
  ∀ a, Leaves (fun r => r.2.length ≤ w) (toCore P I n U u 𝒜 a)
def Counts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n q qS U w qI : ℕ)
  (𝒜 : Adversary P I), Bounded I qI → Counted P I 𝒜 q qS U w → ∀ u,
  ShortLived.Plan.Counted (toCore P I n U u 𝒜) (calls P n q qS w qI) w
end Nilas.Steps
