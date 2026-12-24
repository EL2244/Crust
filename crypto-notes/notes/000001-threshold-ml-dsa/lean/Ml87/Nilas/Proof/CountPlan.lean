import Ml87.Nilas.Statement.Count
import Ml87.Nilas.Proof.LeakCopies
-- A copy of `Nilas.Proof.CountPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the bound with approvals counted at Answer

1. `Splits`: forged vouches and two signatures at one point are paid as in the game with leaks, and `spread` plays the rest in the
   game with copied keys, where some run wins (`honestFew`).
2. `ToEarly`, `Veiled.Veiling` with `BoxCounts`, `Guesses` and `Veiled.Deferring`, as in `Nilas.Proof.Steps.Plan`.
3. `FromLate`: the game of `ShortLived.Answered`, played by `toCoreOn u`. -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Leak
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

variable {P I} in
/-- Run `ℓ` finished on `v`, its party was never corrupted, and the run meets `X`. -/
def Alive (a : Rho × Mat) (g : State P I) (v : Vouch) (X : Run I.PK P.b → Prop) (ℓ : ℕ) : Prop :=
  ∃ r, g.runs ℓ = some r ∧ r.p ∉ g.corrupt ∧ r.vouch a = some v ∧ X r
def muOf (a : Rho × Mat) (out : Output I) : Code I.PK P.b Bytes := digest hashH (out.c.pk a) (formatted out.ctx out.M)
/-- The points are distinct, and a run tried fewer Answers than there are signatures. -/
def honestFew : Event P I := fun a out g v pts => do
  let mu ← muOf P I a out
  pure (pts.Nodup ∧ ∃ ℓ, Alive a g v (tried · mu < out.sigs.length) ℓ)
def amongFew (U : ℕ) (runs : Finset ℕ) : Event P I := fun a out g v pts => do
  let mu ← muOf P I a out
  pure (pts.Nodup ∧ g.next ≤ U ∧ ∃ ℓ ∈ runs, Alive a g v (tried · mu < out.sigs.length) ℓ)
variable (U : ℕ)
def verdictFew (runs : Finset ℕ) (out : Output I) (s : Held P I) : Code I.PK P.b Bool :=
  (fun p : Prop => decide p) <$> passesIf P I (amongFew P I U runs) (s.1.1, out, s.2)
def toBoxFew (n : ℕ) (runs : Finset ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  ⟨Held P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (firstC P I n U).via (routeOwn P I U), boxHost P I U,
    fun out s => (verdictFew P I U runs out s).via (routeOwn P I U)⟩

def Splits : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n qS U w : ℕ)
  (𝒜 : Leak.Adversary P I), Leak.Moves P I 𝒜 qS U w → chance P I n 𝒜 ≤
    Leak.outside P I n w 𝒜 + (real P I).prob (runC P I n U (spread P I n U 𝒜) >>= passesIf P I (honestFew P I))
def ToEarly : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Nilas.Adversary P I),
  Given P I qS U w qI 𝒜 → (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (honestFew P I)) ≤
    (Veiled.early (Handle P U) Seed Dig Pair (Label.Pd P.b)).chance ((toBoxFew P I U n (Finset.range U)).run 𝒜)
def Guesses : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n U : ℕ) (𝒜 : Nilas.Adversary P I),
  (lateBox P U ∅).chance ((toBoxFew P I U n (Finset.range U)).run 𝒜) ≤
    ∑ u ∈ Finset.range U, (lateBox P U ∅).chance ((toBoxFew P I U n {u}).run 𝒜)
def BoxCounts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Nilas.Adversary P I)
  (runs : Finset ℕ), Given P I qS U w qI 𝒜 → (toBoxFew P I U n runs).Profile Move.isOracle Veiled.Call.isAsk (max · 1) ∧
  (toBoxFew P I U n runs).Own Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 0 ∧
  Law.Calls Veiled.Call.counts ((toBoxFew P I U n runs).run 𝒜 ()) ((P.T + 1) * qS)
def FromLate : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n U u : ℕ) (𝒜 : Nilas.Adversary P I),
  (lateBox P U {h | h.1.val = u}).chance ((toBoxFew P I U n {u}).run 𝒜) ≤ Answered.chance (signer P) (toCoreOn P I n U u 𝒜)

/-! ## What a move does to run `u` on the desk -/
variable {P I} in
/-- A move that is no Answer of run `u` keeps the run's answers, ledger and used-up nonces. A bound nonce keeps its slot, and a
newly bound one takes the slot of the count. -/
def DeskKeeps (u : ℕ) (d d' : Desk P I) : Prop := match d.g.runs u, d'.g.runs u with
  | none, none => True
  | none, some r' => r'.answered = 0 ∧ r'.spent = []
  | some _, none => False
  | some r, some r' => r.count ≤ r'.count ∧ r'.answered = r.answered ∧ r'.ledger = r.ledger ∧ r'.spent = r.spent ∧
      ∀ n e', r'.nonces n = some e' → e'.bound ≠ none →
        (∃ e, r.nonces n = some e ∧ e.bound ≠ none ∧ d'.slots n = d.slots n) ∨ d'.slots n = r.count
/-- A request for a response below. -/
def asksAnswer : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool | .inl (.answer _) => true | _ => false
def DeskEffects : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U u : ℕ) (a : Rho × Mat) (x : Move P I)
  (d : Desk P I), (∀ n ops, x ≠ .answer u n ops) → (∀ r, d.g.runs u = some r → u < d.g.next) →
  Leaves (fun y => DeskKeeps u d y.2) (coreHost P I U u a x d) ∧ (coreHost P I U u a x d).Calls (asksAnswer P I) 0
end Nilas.Count
