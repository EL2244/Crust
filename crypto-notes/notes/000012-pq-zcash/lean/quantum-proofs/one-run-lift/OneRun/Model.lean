import OneRun.Tools
/-! Games, strategies, quantum attackers, reductions and chains of steps. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

/-- A probability law with finite support. -/
structure Law (α : Type) where
  I : Type
  [fin : Fintype I]
  w : I → ℝ
  prob : w ∈ stdSimplex ℝ I
  val : I → α
attribute [instance] Law.fin

/-- The mean of f. -/
def Law.ex {α : Type} (μ : Law α) (f : α → ℝ) : ℝ := ∑ i, μ.w i * f (μ.val i)

/-- The uniform law on a finite set. -/
def Law.unif (α : Type) [Fintype α] [Nonempty α] : Law α where
  I := α
  w _ := (Fintype.card α : ℝ)⁻¹
  prob := ⟨fun _ => by positivity, by simp⟩
  val := id

/-- A classical randomised partner that sends messages in Q, receives messages in A and ends with an outcome in O. -/
inductive Game (Q A O : Type) : Type 1
  | done (o : O)
  | coin {X : Type} (μ : Law X) (k : X → Game Q A O)
  | ask (q : Q) (k : A → Game Q A O)

/-- A conversation, newest exchange first. -/
abbrev Conv (Q A : Type) := List (Q × A)

/-- A deterministic rule for the next message, from the conversation so far and the message just received. -/
abbrev Strategy (Q A : Type) := Conv Q A → Q → A

variable {Q A O O' Q' A' W : Type}

namespace Game
/-- The game takes at most n messages from the attacker. -/
def Turns : Game Q A O → ℕ → Prop
  | done _, _ => True
  | coin μ k, n => ∀ i, (k (μ.val i)).Turns n
  | ask _ k, n => 0 < n ∧ ∀ a, (k a).Turns (n - 1)

/-- Play G, then the game chosen by its outcome. -/
def bind : Game Q A O → (O → Game Q A O') → Game Q A O'
  | done o, g => g o
  | coin μ k, g => coin μ fun x => (k x).bind g
  | ask q k, g => ask q fun a => (k a).bind g

/-- The same game, with the conversation added to its outcome. -/
def log : Game Q A O → Conv Q A → Game Q A (Conv Q A × O)
  | done o, c => done (c, o)
  | coin μ k, c => coin μ fun x => (k x).log c
  | ask q k, c => ask q fun a => (k a).log ((q, a) :: c)

/-- The mean of f on the outcome when the strategy σ continues the conversation c. -/
def val (σ : Strategy Q A) : Game Q A O → Conv Q A → (O → ℝ) → ℝ
  | done o, _, f => f o
  | coin μ k, c, f => μ.ex fun x => (k x).val σ c f
  | ask q k, c, f => (k (σ c q)).val σ ((q, σ c q) :: c) f
end Game

/-- The probability of the event P on the outcome of G against σ. -/
def Strategy.pr (σ : Strategy Q A) (G : Game Q A O) (P : O → Prop) : ℝ :=
  G.val σ [] fun o => if P o then 1 else 0

/-- A quantum attacker, with a finite register E and a classical memory M. It starts in a mixed state: history i of
start has the memory start.out i and the unnormalised vector start.K i 1. At each turn the memory and the message
received select an instrument, whose outcome is the new memory and the message sent. -/
structure Attacker (Q A : Type) : Type 1 where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [fin : FiniteDimensional ℂ E]
  M : Type
  start : Prog ℂ E M
  unit : start.wt 1 = 1
  step : M → Q → Prog E E (M × A)
  whole : ∀ m q ψ, (step m q).wt ψ = ‖ψ‖ ^ 2
attribute [instance] Attacker.norm Attacker.inner Attacker.fin

/-- Drawing from μ, as a program that leaves the register alone. -/
def Law.toss {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (μ : Law X) : Prog E E X :=
  .meas μ.val fun i => ((√(μ.w i) : ℝ) : ℂ) • 1

namespace Attacker
/-- The run of G against 𝒜 from the memory m, as one program on the register. -/
def play (𝒜 : Attacker Q A) : Game Q A O → 𝒜.M → Prog 𝒜.E 𝒜.E (O × 𝒜.M)
  | .done o, m => .one (o, m) 1
  | .coin μ k, m => μ.toss.bind fun x => 𝒜.play (k x) m
  | .ask q k, m => (𝒜.step m q).bind fun r => 𝒜.play (k r.2) r.1

/-- The probability of the event P on the outcome of G against 𝒜. The game is fixed before the start is drawn. -/
def pr (𝒜 : Attacker Q A) (G : Game Q A O) (P : O → Prop) : ℝ :=
  (𝒜.start.bind (𝒜.play G)).pr (fun r => P r.1) 1

theorem toss_bind {E X β : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (μ : Law X) (g : X → Prog E E β)
    (f : β → ℝ) (ψ : E) : mean (μ.toss.bind g) f ψ = μ.ex fun x => mean (g x) f ψ := by
  rw [mean_bind]
  refine Finset.sum_congr rfl fun i _ => ?_
  show mean (g (μ.val i)) f (((√(μ.w i) : ℝ) : ℂ) • ψ) = _
  rw [mean_smul, Real.sq_sqrt (μ.prob.1 i)]

theorem _root_.OneRun.Law.toss_whole {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (μ : Law X) (ψ : E) :
    μ.toss.wt ψ = ‖ψ‖ ^ 2 := by
  show ∑ i : μ.I, ‖((√(μ.w i) : ℝ) : ℂ) • ψ‖ ^ 2 = _
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (μ.prob.1 _),
    ← Finset.sum_mul, μ.prob.2, one_mul]

/-- A run loses no weight. -/
theorem play_whole (𝒜 : Attacker Q A) (G : Game Q A O) : ∀ m ψ, (𝒜.play G m).wt ψ = ‖ψ‖ ^ 2 := by
  simp only [wt_eq]
  induction G with
  | done o => intro m ψ; simp [play, mean_one]
  | coin μ k ih => intro m ψ; simp only [play, toss_bind, ih, Law.ex, ← Finset.sum_mul, μ.prob.2, one_mul]
  | ask q k ih => intro m ψ; simp only [play, mean_bind, ih]; exact 𝒜.whole m q ψ
end Attacker

/-- A game and an event on its outcome. -/
structure Trial (Q A : Type) : Type 1 where
  {O : Type}
  G : Game Q A O
  P : O → Prop

namespace Trial
def cl (T : Trial Q A) (σ : Strategy Q A) : ℝ := σ.pr T.G T.P
def qu (T : Trial Q A) (𝒜 : Attacker Q A) : ℝ := 𝒜.pr T.G T.P
/-- The event that never occurs. -/
def never : Trial Q A := ⟨.done (), fun _ => False⟩
/-- The advantage of 𝒜 against the assumption that the events of C and C' are about equally likely.
For a search problem C' is never. -/
def adv (C C' : Trial Q A) (𝒜 : Attacker Q A) : ℝ := |C.qu 𝒜 - C'.qu 𝒜|
end Trial

/-- A classical reduction with memory S. On a message from the challenger it plays the next part of a game with
the attacker, whose outcome is the new memory and the reply to the challenger. -/
structure Reduction (Q A Q' A' : Type) : Type 1 where
  S : Type
  s₀ : S
  step : S → Q' → Game Q A (S × A')

namespace Reduction
/-- The challenger and the reduction together: a game for the attacker. -/
def inside (R : Reduction Q A Q' A') : Game Q' A' O → R.S → Game Q A O
  | .done o, _ => .done o
  | .coin μ k, s => .coin μ fun x => R.inside (k x) s
  | .ask q k, s => (R.step s q).bind fun r => R.inside (k r.2) r.1

/-- The challenger's event, in that game. -/
def on (R : Reduction Q A Q' A') (C : Trial Q' A') : Trial Q A := ⟨R.inside C.G R.s₀, C.P⟩

/-- The reduction and the attacker together: a quantum attacker against the challenger. It has the attacker's
register and one copy of its start, and it touches the register only through the attacker's instruments. -/
def around (R : Reduction Q A Q' A') (𝒜 : Attacker Q A) : Attacker Q' A' where
  E := 𝒜.E
  M := R.S × 𝒜.M
  start := relabel 𝒜.start fun m => (R.s₀, m)
  unit := 𝒜.unit
  step m q := relabel (𝒜.play (R.step m.1 q) m.2) fun r => ((r.1.1, r.2), r.1.2)
  whole m q := 𝒜.play_whole (R.step m.1 q) m.2
end Reduction

/-- Chain T T' B: a proof that Pr[T] ≤ Pr[T'] + B. Every side condition speaks of strategies only. The bound B is a
function of the attacker, through the assumed advantages. -/
inductive Chain {Q A : Type} : Trial Q A → Trial Q A → (Attacker Q A → ℝ) → Prop
  /-- Statistical step: the outcomes are within distance δ. -/
  | near {O : Type} (G G' : Game Q A O) (P : O → Prop) (δ : ℝ) (h : ∀ (σ : Strategy Q A) S, σ.pr G S ≤ σ.pr G' S + δ) :
      Chain ⟨G, P⟩ ⟨G', P⟩ fun _ => δ
  /-- Statistical step: the outcomes are equal until the flag F, whose probability is bounded by further steps. -/
  | flag {O : Type} (G G' : Game Q A O) (P F : O → Prop) {B}
      (h : ∀ (σ : Strategy Q A) (S : O → Prop), σ.pr G (fun o => S o ∧ ¬F o) = σ.pr G' fun o => S o ∧ ¬F o)
      (hF : Chain ⟨G', F⟩ .never B) : Chain ⟨G, P⟩ ⟨G', P⟩ B
  /-- A probability that is bounded for every strategy. -/
  | last (T : Trial Q A) (δ : ℝ) (h : ∀ σ, T.cl σ ≤ δ) : Chain T .never fun _ => δ
  /-- A reduction to the assumption C, C'. The price is the advantage of the reduction with the attacker inside. -/
  | reduce {Q' A' : Type} (R : Reduction Q A Q' A') (C C' : Trial Q' A') :
      Chain (R.on C) (R.on C') fun 𝒜 => C.adv C' (R.around 𝒜)
  /-- A term that is assumed for the attacker itself, such as an extractor's error. -/
  | assume (T T' : Trial Q A) : Chain T T' (T.adv T')
  /-- A linear inequality that ties Pr[T] − Pr[T'] to differences that are bounded by further steps. -/
  | linear {ι : Type} [Fintype ι] (T T' : Trial Q A) (U U' : ι → Trial Q A) (c : ι → ℝ) (d : ℝ)
      {B : ι → Attacker Q A → ℝ} (hc : ∀ i, 0 ≤ c i)
      (h : ∀ σ, T.cl σ - T'.cl σ ≤ ∑ i, c i * ((U i).cl σ - (U' i).cl σ) + d)
      (hU : ∀ i, Chain (U i) (U' i) (B i)) : Chain T T' fun 𝒜 => ∑ i, c i * B i 𝒜 + d
  | trans {T T' T'' B B'} : Chain T T' B → Chain T' T'' B' → Chain T T'' fun 𝒜 => B 𝒜 + B' 𝒜

/-- The game G against an attacker that sends a witness beside each message. G does not read the witnesses. -/
def Game.beside (W : Type) : Game Q A O → Game Q (A × W) O
  | .done o => .done o
  | .coin μ k => .coin μ fun x => (k x).beside W
  | .ask q k => .ask q fun a => (k a.1).beside W

/-- 𝒳 is 𝒜 joined with an extractor: in G, the conversation without the witnesses and the outcome have the joint
distribution that they have with 𝒜. -/
def Extends (𝒳 : Attacker Q (A × W)) (𝒜 : Attacker Q A) (G : Game Q A O) : Prop :=
  ∀ S : Conv Q A × O → Prop, 𝒜.pr (G.log []) S =
    𝒳.pr ((G.beside W).log []) fun r => S (r.1.map fun e => (e.1, e.2.1), r.2)

end OneRun
