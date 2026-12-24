import ExactSeeds.Statement.Dealings
import ExactSeeds.Statement.Redraw
/-! # The game with real dealers

The dealers of `Statement.Dealings` draw their pieces as a batch begins, and all else is the game of `Statement.Rounds`. The claims join
this game to the ideal preparation and to the stock signer. The reduction samples the rule of `Statement.Redraw`, so its draw at a spoil
is a program, and the rest that it draws is a linear function of uniform residues.

**What the premises do.** The clauses of `Sets.Valid` on lines and gates, and those of `Coded.Valid`, make the residues uniform. That `H` has
`f` members and contains `C` bounds the corrupt set. Beyond this no proof reads that `H` contains `C`. It is what makes the model apply, since the
game hides the pieces from the adversary by its definition. A valid profile leaves holders outside `H`.

**Limits.** Those of `Statement.Rounds`, `Statement.Dealings` and `Statement.Redraw` hold. The game is on values, with true gates, one ideal key,
one set `H` among all holders and static corruption. Set-ups among fewer holders, each with a set of its own, are not written. No
claim counts the cost of the reduction. Leaders that open no difference have no game. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Function Common Protocol

section Game
variable (W : World) (Γ : Profile) {G : Program Γ.N} (X : Dealers G) (S : Sets Γ.N G.f) (h : X.Sound) (cap : ℕ)
/-- The steps of `Statement.Rounds` over the circuits, but real dealers draw their pieces as a batch begins. The batch keeps them as
residues and cleared pieces, and a spoil shows these. The circuits read the pieces through `fit`, which gives them back. -/
def Dealers.steps (pk : Online.Key) (s : Pair) (x : W.Q ⊕ Move (X.dealing S h)) :=
  let back := circuits W Γ (X.dealing S h) S.C cap pk s
  Batch.steps pk.1.2 (match x with
    | .inr (.begin _ p) => { back with start := fun b r st => do
        let v ← sample (X.deal S r p)
        pure { st with values := (st.values.1, st.values.2.1, update st.values.2.2 b (some (v.2, X.clear r v.1))) } }
    | _ => back) x
/-- The game on these steps. -/
def Dealers.game (strong : Bool) (B : Forger W Γ (X.dealing S h)) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk : Online.Key := (a, image a.2 s)
  let ((m, σ), _, st) ← (B pk).serve (X.steps W Γ S h cap pk s)
    (⟨[], fun _ => false, fun _ => none⟩, State.start (Held.empty _, fun _ => none, fun _ => none))
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ if strong then (m, σ) ∉ st.given else m ∉ st.signed)
end Game
/-- All ties can be met, and true ties give true lines. The entries that the circuits form from what a batch keeps are those of the
dealers on the pieces that they drew. The game is won as often as the game over the ideal preparation, and within its bound. -/
def Dealers.Realize (Γ : Profile) {G : Program Γ.N} (X : Dealers G) (S : Sets Γ.N G.f) : Prop :=
  (∀ r p F D, ∃ y, X.Tie r p F y D) ∧ ∃ h : X.Sound,
    let Δ := X.dealing S h
    (∀ r p, ∀ v ∈ (X.deal S r p).support, Δ.entries r p (X.clear r v.1) v.2 = X.entries r p.1 v.1) ∧
    (∀ (W : World) cap strong B,
      W.Pr (X.game W Γ S h cap strong B) = W.Pr (Protocol.game W Γ Δ.written S.C cap strong (toWritten W Γ Δ B))) ∧
    ∀ H expandA Q L B, Γ.σ.delta < 1 → Within H expandA Γ Δ.written S.C Q L (toWritten _ Γ Δ B) fun strong =>
      (World.plain H expandA).Pr (X.game _ Γ S h Q strong B)
/-- The profile is valid, the program has its slots and number of leaders, and the layouts cover the parts. -/
def Program.Under (Γ : Profile) (G : Program Γ.N) : Prop :=
  Γ.Valid ∧ G.slots = Γ.σ ∧ G.f = Γ.f ∧ ∀ P : Part, P.width * P.height = 8 * (G.lay P).size

/-! ## The claims -/

/-- **One step.** For dealers that give the draws of the model, each step has the same distribution of answer and state as in
`Statement.Rounds`, under each host of the oracles. So the two games are won equally often. This holds for any sets, and for any ties that give true lines when they hold. -/
def RealDealers : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (X : Dealers G) (S : Sets Γ.N G.f) (h : X.Sound) (cap : ℕ),
  X.Give S h → (∀ pk s x u (E : Type) (g : (y : W.Q) → E → PMF (W.R y × E)) e, lawWith g (X.steps W Γ S h cap pk s x u) e =
    lawWith g (steps pk.1.2 (circuits W Γ (X.dealing S h) S.C cap pk s) x u) e) ∧
  ∀ strong B, W.Pr (X.game W Γ S h cap strong B) = W.Pr (game W Γ (X.dealing S h) S.C cap strong B)
/-- **Dealers on a code, end to end.** -/
def CodesRealize : Prop := ∀ (Γ : Profile) (G : Program Γ.N) (K k : ℕ) [NeZero K] (P ι : Type) [Fintype ι] (S : Sets Γ.N G.f)
    (c : Coded Γ.N K P ι), G.Under Γ → S.Valid → c.Valid S.H k → 2 ≤ k → (c.dealers G S k).Realize Γ S
/-- **Leaders, end to end,** where a difference opens, with and without targets. -/
def LeadersRealize : Prop := ∀ (Γ : Profile) (G : Program Γ.N) (c : ℕ) (S : Sets Γ.N G.f), G.Under Γ → S.Valid → G.f ≤ 3 → c ≤ 20 →
  (G.f + 1) * 2 ^ c + 8191 * (G.f + 1) + (8192 + G.f) ≤ 2 ^ 20 → (S.leaders G c).Realize Γ S ∧ (S.targets G c).Realize Γ S
end ExactSeeds.Batch
