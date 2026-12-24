import Graupel.Adaptive.Keygen.Statement.Back
import Graupel.Adaptive.Keygen.Proof.Back.Plan
/-! # The way back: the steps above the ideal key generation

Below the calls of the ideal key generation stands any host. The steps compare programs that make these calls. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Lattice Common.Threshold Graupel.Falls
open Graupel.Keygen.Whole (Names Made Draw Place Point Padded View Halves Public Stream Lead Others Tuple Ideal
  handed lead standIn rowsOf tuple Narrow)
open scoped ENNReal
variable (T N : ℕ) (h : Party) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## Hosts below -/
/-- The three oracles that expand seeds. -/
def Expands : Oracle → Prop | .expandA _ | .halvesSk _ | .halvesOk _ => True | _ => False
/-- A host for the calls of the ideal key generation, with a verdict that is 0 on the signature that no key accepts. It serves
fewer than T falls, and a refused fall changes nothing. A second call of an oracle that expands a seed gets the first answer and changes nothing. -/
structure Under where
  (σ : Type) (answer : (x : After.Call After.ideal F T N) → σ → PMF (After.Reply After.ideal F T N x × σ))
  (wins : Forgery types → σ → ℝ≥0∞) (le_one : ∀ f u, wins f u ≤ 1)
  (spoilt : ∀ (f : Forgery types) u, wins { f with sig := ⟨[], 0, fun _ => false⟩ } u = 0)
  (fallen : σ → Finset Party)
  (falls : ∀ i u, ∀ r ∈ (answer (.inl (.inl (.corrupt i))) u).support, (r.1.isSome ↔ i ∉ fallen u ∧ #(fallen u) + 1 < T) ∧
    fallen r.2 = if r.1.isSome then insert i (fallen u) else fallen u)
  (refuses : ∀ i u, ¬ (i ∉ fallen u ∧ #(fallen u) + 1 < T) → answer (.inl (.inl (.corrupt i))) u = .pure (none, u))
  (keeps : ∀ x u, (∀ i, x ≠ .inl (.inl (.corrupt i))) → ∀ r ∈ (answer x u).support, fallen r.2 = fallen u)
  (seen : σ → (z : Oracle) → Option z.Ans)
  (recalls : ∀ z u a, seen u z = some a → answer (.inl (.inl (.oracle (.inl z)))) u = .pure (a, u))
  (learns : ∀ z u, Expands z → ∀ r ∈ (answer (.inl (.inl (.oracle (.inl z)))) u).support,
    seen r.2 z = some r.1 ∧ ∀ z' a, seen u z' = some a → seen r.2 z' = some a)
variable {T N F} in
def Under.worth (U : Under T N F) (p : Prog (After.Call After.ideal F T N) (After.Reply After.ideal F T N) (Forgery types)) (u : U.σ) :
    ℝ≥0∞ := mean (lawWith U.answer p u) fun r => U.wins r.1 r.2
/-- The lower layers of the forger oblivious, over the game judge. -/
def lowered (κ : Made) (B : After.Adversary After.ideal F T N) : ℝ≥0∞ := .ofReal ((judge c.late).chance (fresh
  ((After.toCore exactly).run (central F T N (fun _ => ringElement κ.ok) (reseeded T N F B)))))
/-- These layers are such a host, which starts from a law on tables and states. -/
def Hosts : Prop := ∀ T N (E : Evaluator) (F : Primitives E) c κ, ∃ (U : Under T N F) (μ : PMF (Table × U.σ)),
  (∀ y ∈ μ.support, U.fallen y.2 = ∅) ∧ ∀ B, lowered T N F c κ B = mean μ fun y => U.worth (B (y.1, fun _ => none)) y.2

/-! ## The game with one party, played over such a host -/
/-- Whether the shares are named, the state of h, and the fallen parties. -/
abbrev Lone := Bool × Solo × Finset Party
/-- The code of h on the sum w of all shares. It adds o to its message of round 23, and Γ gives the total on a view. -/
def alone (P : Public) (κ : Made) (b : Halves) (w : Keygen.Whole.Held) (o : Padded) (Γ : View → Gamma) : (x : Solo.Call T N F ⊕ Names) → Lone →
    Below T N F (Tamper.Named (Solo.Call.Ans T N F) Names x × Lone)
  | .inr σ, (n, s, C) => pure ((), true, if n then s else { s with held := handed N (others N h) σ w h, round := 22 }, C)
  | .inl (.move (.corrupt i)), (n, s, C) => if i = h then pure (none, n, s, C) else (·.elim (none, n, s, C) fun u =>
      (some (if s.changed then u else blank T N i), n, s, insert i C)) <$> pass T N F (.corrupt i)
  | .inl (.move x), k => (·, k) <$> pass T N F x
  | .inl (.stream z), k => (·, k) <$> relay T N F P (.inr z)
  | .inl (.reply r), (n, s, C) => (fun y => (y.1.map fun m => if y.2.round = 23 then { m with padded := m.padded + o } else m,
      n, y.2, C)) <$> (s.step T N h C r).via (relay T N F P)
  | .inl (.list i), k => pure (k.2.1.list i, k)
  | .inl (.point i), k => pure (if i ∈ k.2.2 then some (k.2.1.point i) else none, k)
  | .inl (.change d), (n, s, C) => if s.Ready N h then (fun _ => ((), n, { s with changed := true }, C)) <$>
      call (Sum.inl (Sum.inl (Sum.inr (settle κ b s.view (Γ s.view)
        (fun j => coefficientElement (s.point j).1 + d.shares j) d.keys (some d.handle))))) else pure ((), n, s, C)
variable (B : (solo T N h F c).Adversary) (t : Table) (P : Public) (κ : Made)
/-- The choice of the dummy run, and then B against alone. The forgery goes on if G holds of the last state of h. -/
def played (w : Keygen.Whole.Held) (o : Padded) (Γ : View → Gamma) (s : Solo) (G : Solo → Prop) :
    Prog (After.Call After.ideal F T N) (After.Reply After.ideal F T N) (Forgery types) := aside Stream.dist do
  let b ← (rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
  (fun r => if G r.2.2.1 then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }) <$>
    (B ()).serve (alone T N h F P κ (b.getD 0) w o Γ) (false, s, ∅)
/-- The secrets moved to the vector t. -/
def target : Place → ℤ := κ.value + moved t.A t.t κ.s
/-- The run on stand-ins for the tuple X, with the shares x behind the points. The change was made, and the last view has
true coins, the drawn matrix and halves, and a short Γ. -/
def standRun (X : Tuple) (R : Others) (x : Party → RQ) :=
  let L := standIn P X.toSeen (rowsOf P X (target t κ)) t.t
  let Γ (v : View) : Gamma := X.gamma + Keygen.Whole.drift X.toSeen R v
  played T N h F c B P κ (L.whole P.coin R) 0 Γ (.start L.draw (R.streams h) (unlisted P ∘ x))
    fun s => s.changed ∧ s.view.coin = P.coin ∧ s.view.table.A = P.A ∧ (s.view.table.halvesSk, s.view.table.halvesOk) = P.halves ∧
      ∑ k, (Γ s.view k - round (gammaCentre κ.s k)) ^ 2 ≤ 11900 ^ 2
/-- The run of the true code of h on the engine's draws d and on its own draws f and y. -/
def trueRun (d : Keygen.Whole.Drawn) (f : Draw) (y : Party → Point) :=
  played T N h F c B P κ d.whole (offset P (moved t.A t.t κ.s)) (totalOf d) (.start f y 0) fun _ => True
/-- Both as adversaries of the ideal key generation. -/
def standAll (x : Party → RQ) : After.Adversary After.ideal F T N := fun y => do
  let P ← sample (publics y.1); let I ← sample (loose P κ.value); let R ← sample Others.law
  standRun T N h F c B y.1 P κ I.tuple R x
def trueAll : After.Adversary After.ideal F T N := fun y => do
  let P ← sample (publics y.1); let d : Keygen.Whole.Drawn := ⟨κ, ← sample (unif _), P.coin, ← sample (unif _), ← sample (unif _)⟩
  trueRun T N h F c B y.1 P κ d (← sample exact) (← sample (unif _))

/-! ## Steps -/
def Every (p : ∀ T N h (E : Evaluator) (F : Primitives E) c, (solo T N h F c).Adversary → Made → Prop) : Prop :=
  ∀ T N h E F c B κ, Fit T N h → κ ∈ Made.law.support → κ.bit = 1 → Keygen.Whole.Bounded κ.value → p T N h E F c B κ
/-- The table with true rows and the shares x gives way to a uniform table and the shares ok, under the named change. -/
def Lowers : Prop := Every fun T N h _ F c B κ => ∀ x ∈ (sharing T κ.ok).support,
  (mean (unif Halves) fun a => judged c.late κ.s a (trueRows κ a) (central F T N x (Solo.forger T N F c h B))) ≤
    lowered T N F c κ (standAll T N h F c B κ x) + .ofReal (2 ^ (-144 : ℝ))
/-- While the coins are true, the true code of h with its offset mirrors the run on stand-ins. -/
def Mirrors : Prop := Every fun T N h _ F c B κ => ∀ (U : Under T N F) u t P f, U.fallen u = ∅ → P ∈ (publics t).support →
  (mean Others.law fun R => mean (sharing T κ.ok) fun x => U.worth
      (standRun T N h F c B t P κ (tuple P (target t κ) (lessened P (moved t.A t.t κ.s) f)) R x) u) ≤
    mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' => mean (unif _) fun y =>
      U.worth (trueRun T N h F c B t P κ ⟨κ, β, P.coin, k, k'⟩ f y) u
/-- The cells of all h, played with pads, lie inside the run that makes no guess. -/
def Gathers : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Pads.Adversary T N D F) κ (U : Under T N F) u t,
  2 ≤ T → T ≤ N → N ≤ 128 → U.fallen u = ∅ →
  ∑ h : Party with h.val < T, U.worth (trueAll T N h F c (guess T N loads D F c h (Pads.padding T N loads D F c A)) κ (t, fun _ => none)) u ≤
    U.worth (dummy T N loads D F κ A (t, fun _ => none)) u
/-- The split by the party that never falls, with exact draws for the other parties at a factor near 1. -/
def Parts : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Keygen.Adversary T N loads D F c), 1 ≤ T → T ≤ N → N ≤ 128 →
  forge T N loads D F c A ≤ Real.exp (2 ^ (-70 : ℝ)) *
    ∑ h : Party with h.val < T, (solo T N h F c).chance N (others N h) (guess T N loads D F c h A)
end Graupel.Adaptive.Keygen.Back
