import Glaze.Game.Quantum.Statement.Tosses

/-! # The engine's tosses against calls in superposition: counts, meaning and range

This file adds to `Statement/Tosses` what its claims leave to the reader: the calls of a step, the two forms of the private oracles around any program, what the ideal host gives, the
reading for a quantum caller, the region where the bound is void, and figures off the caps. The limits and costs of that file hold here. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function _root_.Quantum
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Q Z : Type} {V : Z → Type}

/-! ## Code on any source -/
/-- The four reads of a source, as calls. -/
inductive Want (P : Plan) | com (a : P.S × P.Id) (r : P.Rnd) | pad (a : P.S × P.Id) (fp : P.Fp) | toss (s : P.S) (m : P.M) | crs (m : P.M)
abbrev Want.Ans : Want P → Type | .com .. => P.Fp × P.W | .pad .. => P.W | .toss .. => P.V | .crs _ => P.U
/-- The source that leaves each read open, and the routine by which a source answers a read. -/
def wanting (P : Plan) : Source P (Want.Ans (P := P)) := let O (x : Want P) := call (R := Want.Ans) x
  ⟨fun a r => O (.com a r), fun a fp => O (.pad a fp), fun s m => O (.toss s m), fun m => O (.crs m)⟩
def Source.gives (σ : Source P V) : (x : Want P) → Prog Z V x.Ans
  | .com a r => σ.com a r | .pad a fp => σ.pad a fp | .toss s m => σ.toss s m | .crs m => σ.crs m
/-- The reads go to the private oracles of the source, and all other calls go on. -/
def Source.serves (σ : Source P V) (R : Q → Type) : (y : Q ⊕ Want P) → Prog (Q ⊕ Z) (Two R V) (Two R Want.Ans y)
  | .inl x => .ask (.inl x) .ret
  | .inr x => (σ.gives x).via fun z => .ask (.inr z) .ret

/-! ## Games and circuits -/
/-- The ideal game, won only if the step `s` is settled on a view `k` with a value and matrices in `E k`. -/
def settledIn (s : P.S) (E : P.κ → Set (P.V × P.U)) : Game Unit (Call.Ans P) Bool :=
  Hop.box (Point.law P) (.init P) (host (points P) false) fun z => ∃ k v, z.done s = some (k, v) ∧ v ∈ E k
/-- A fresh value, with fresh matrices at a seeded step. -/
def freshPair (s : P.S) : PMF (P.V × P.U) := P.μ.bind fun v => P.ν.map fun u => (v, if P.seeded s then u else default)
/-- The host around a quantum caller, as one circuit on the oracles of the source. -/
def hosted (σ : Source P V) (real : Bool) (A : Attacker Unit (Call P) (Call.Ans P) Bool) : Attacker Unit Z V Prop :=
  A.inside ⟨State P, fun _ => pure ((), .init P), host σ real, fun b _ => pure (b = true)⟩

/-! ## Claims -/
/-- **The calls of a step**, extraction included: at most `2 (N + 1)` on points, and `N + 2` on `G` or on bundles. -/
def TossSteps : Prop := ∀ (P : Plan) real x (z : State P), Law.Calls (fun _ => true) (host (points P) real x z) (2 * (P.N + 1)) ∧
  Law.Calls (fun _ => true) (host (direct P) real x z) (P.N + 2) ∧ Law.Calls (fun _ => true) (host (bundles P) real x z) (P.N + 2)
/-- **Points and bundles give one distribution around each program**, beside any calls below. The host and the late opening on a source are such programs. -/
def OnSources : Prop := (∀ (P : Plan) (Q β : Type) (R : Q → Type) (p : Prog (Q ⊕ Want P) (Two R Want.Ans) β),
    Same (aside (Point.law P) (p.via ((points P).serves R))) (aside (Bundle.law P) (p.via ((bundles P).serves R)))) ∧
  ∀ (P : Plan) (Z : Type) (V : Z → Type) (σ : Source P V) (z : State P), (∀ real x, (host (wanting P) real x z).via σ.gives = host σ real x z) ∧
    ∀ s j k c v u, (opening (wanting P) s j k c v u z).via σ.gives = opening σ s j k c v u z
/-- **What the ideal host gives.** No caller brings the settled value and matrices of a step into a set more often than a fresh draw falls there. The set may depend on the view, which the caller
picks before the first late opening, so a guess can stand in it. A reader on the settled view gets this value or nothing. -/
def Fresh : Prop := (∀ (P : Plan) [Countable P.V] [Countable P.U] (B : Caller (Call.Ans P)) s E (ε : ℝ), 0 ≤ ε →
    (∀ k, (freshPair s).toOuterMeasure (E k) ≤ .ofReal ε) → (settledIn s E).chance B ≤ ε) ∧
  ∀ (P : Plan) (Z : Type) (V : Z → Type) (σ : Source P V) (z : State P) s k r v, z.done s = some (k, v) →
    Leaves (fun y => y.1 = none ∨ y.1 = some v) (host σ false (.read s k r) z)
/-- **`Nearby` for a quantum caller** with `q` queries in `d` layers, `h` classical calls of `G` and `n` steps. The two circuits keep its slots and layers, with one call a slot and with two.
The bound holds for its shadow, and for the chances by Born's rule on tables that are drawn whole. -/
def ForQuantum : Prop := ∀ (P : Plan) [Countable P.V] [Countable P.U] (A : Attacker Unit (Call P) (Call.Ans P) Bool) (q d h n : ℕ), A.Caps isG 1 q d h → Sends isG A.shadow n →
  let v := Gains.quantum q d h; let all {Z : Type} (_ : Z) := true
  let Bound (p p' : ℝ) := Near p p' (tossRoot v P.N n (Fintype.card P.Rnd) (Fintype.card P.M)) (tossPlain v P.N n (Fintype.card P.Rnd) (Fintype.card P.Fp) (Fintype.card P.M))
  (hosted (direct P) true A).Meets (fun _ => false) (Law.Plain all · 1) q d 0 ∧ (hosted (points P) false A).Meets (fun _ => false) (Law.Plain all · 2) q d 0 ∧
  Bound ((realGame P).chance A.shadow) ((idealGame P).chance A.shadow) ∧ Tabled (.random (hashLaw P)) all ∧ Tabled (.random (Point.law P)) all ∧
  ∀ (T : Mixture (.random (hashLaw P)) fun _ => true) (T' : Mixture (.random (Point.law P)) fun _ => true),
    Bound (byBorn T (hosted (direct P) true A) ()) (byBorn T' (hosted (points P) false A) ())
/-- **Where the bound is void**: from `2 q + h = 2¹⁷¹` on, at each depth, for fingerprints of 512 bits. There `Nearby` holds for no reason. -/
def TossVoid : Prop := ∀ q d h N n a c : ℕ, 2 ^ 171 ≤ 2 * q + h → 1 ≤ tossPlain (.quantum q d h) N n a (2 ^ 512) c
/-- **Figures off the caps**, for strings of 512 bits, 128 holders and `2⁷⁴` steps: a classical caller with `2¹⁸⁰` calls, then `2¹²⁸` queries at full depth with `2⁹⁶` classical calls, then
the three root terms one by one at the caps of `TossSizes`, where the term for seeds leads. -/
def TossLines : Prop := let root v := tossRoot v 128 (2 ^ 74) (2 ^ 512) (2 ^ 512); let plain v := tossPlain v 128 (2 ^ 74) (2 ^ 512) (2 ^ 512) (2 ^ 512)
  let deep := Gains.quantum (2 ^ 128) (2 ^ 128) (2 ^ 96); let capped := Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 96)
  (root (.counted (2 ^ 180)) = 0 ∧ plain (.counted (2 ^ 180)) ≤ 1 / 2 ^ 151) ∧
  (1 / 2 ^ 90 ≤ root deep ∧ root deep ≤ 1 / 2 ^ 89 ∧ plain deep ≤ 1 / 2 ^ 122) ∧
  ∀ t, capped.hideX 1 t (2 ^ 74 / 2 ^ 512) = 1 / 2 ^ 122 ∧ capped.hideX 1 t (1 / 2 ^ 512) = 1 / 2 ^ 159

end Glaze.Game.Quantum.Tossing
