import Common.Channels.Quantum.Statement
import Common.Channels.Statement.Goals
/-! # The real game and the two solvers as quantum programs, and the claim for forgeries

The real game keeps the table of `G` among its resources and fills it as it is read. Here the same game calls `G` as a
private random oracle. It then answers each quantum call by one call, with no draw and no change of state. So the chance
of a shadow in the real game is the chance by Born's rule (`Played`), and the solver against the PRF and the finder of two
views with one digest are quantum programs with the adversary's own registers, slots and layers (`Solvers`). No step
draws a table whole. The challenge of the PRF is called by the honest parties' code alone, so it gets classical calls only.
The solvers' classical calls, those of the challenge among them, have no number here. The solvers hold `G` as a private
oracle, at the price that `Statement` names for the simulator's functions. The solvers also run the set-up, the model's test of steps, the other resources and the goal. That work is not
counted, so the PRF and digest terms have content only where they are cheap. No step from many keys to one key is named for quantum
solvers. Calls are counted, and gates, time and memory are not. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite _root_.Quantum MeasureTheory
variable {τ : Types} [LinearOrder τ.Id] {O O' α β : Type} {RO : O → Type} {RO' : O' → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-! ## The game with `G` as an oracle -/
/-- Programs that call the oracles `O'` and `G`. -/
abbrev Hashed (RO' : O' → Type) (Γ : Suite ρ) := Prog (O' ⊕ ρ.Cx × τ.Id × Γ.Rnd) (Two RO' fun _ => Γ.Com)
def up (p : Prog O' RO' β) : Hashed RO' Γ β := p.via fun x => .ask (.inl x) .ret
section
variable (ora : (x : O) → Prog O' RO' (RO x)) (src : Γ.Source O' RO')
/-- The resources of the protocol on real messages, where a call of `G` is a call of the oracle. -/
def resource (bad : τ.Id → Prop) (c : Option τ.Id) : (x : P.Ask ⊕ Γ.Prim) → (P.onWire Γ ora src).Shared →
    Hashed RO' Γ ((P.onWire Γ ora src).Ans x × (P.onWire Γ ora src).Shared)
  | .inr (.G a j r), z => .ask (.inr (a, j, r)) fun y => .ret (y, z)
  | x, z => up ((P.onWire Γ ora src).ideal bad c x z)
/-- The game's answer to a move, as in `Model.answer`, on these resources. -/
def gameHost (M : Model P.onBoard) : (x : Move (Real P Γ)) → Config (P.onWire Γ ora src) →
    Hashed RO' Γ (x.Reply × Config (P.onWire Γ ora src))
  | .oracle x, g => (·, g) <$> up (ora x)
  | .corrupt _, g => pure (none, g)
  | .step i n x, g =>
    if ¬ g.log.Corrupt i ∧ (wired M).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then do
      let ((y, s), z) ← ((P.onWire Γ ora src).step i n x (← sample P.coins) (g.state i)).serve (fun
        | .inl o, z => .ask (.inl o) fun r => .ret (r, z)
        | .inr y, z => resource ora src g.log.Corrupt (some i) y z) g.shared
      pure (some y, ⟨g.log.add (.step i n x y.1 y.2), update g.state i s, z⟩)
    else pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, g.log.Corrupt i then
      (fun r => (some r.1, { g with shared := r.2 })) <$> resource ora src g.log.Corrupt c x g.shared
    else pure (none, g)
/-- The game as a layer around the adversary, whose private oracle is `G`. -/
def gameLayer (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) :
    Layer (Start P Γ) (Move.Reply (S := Real P Γ)) α Unit RO' Prop where
  σ := Config (P.onWire Γ ora src)
  Z := ρ.Cx × τ.Id × Γ.Rnd
  V _ := Γ.Com
  ν _ := unif Γ.Com
  first _ := (fun r => ((r.1, fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨r.1, C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    up (P.onWire Γ ora src).setup
  host := gameHost ora src M
  last a g := up (win.onWire a g)
end
variable (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α)
/-- The real game. -/
def realLayer := gameLayer (Γ := Γ) (fun x => call x) Γ.keyed M C win
/-- The game of `openGame`, with the streams of honest pairs left open as calls. -/
def openLayer := gameLayer (Γ := Γ) (O' := O ⊕ Γ.Handle × Γ.Input) (RO' := Two RO fun _ => Γ.Stream) (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩ M C win

/-! ## The solvers -/
/-- Code below the open game, with no oracle of its own. -/
def below {G σ : Type} {RG : G → Type} (s : σ)
    (host : (y : O ⊕ Γ.Handle × Γ.Input) → σ → Prog G RG (Two RO (fun _ => Γ.Stream) y × σ)) (last : Prop → σ → β) :
    Layer Unit (Two RO fun _ : Γ.Handle × Γ.Input => Γ.Stream) Prop Unit RG β :=
  ⟨σ, Empty, Nothing, fun _ => .pure (), fun _ => pure ((), s), fun y u => (host y u).via fun x => .ask (.inl x) .ret,
    fun b u => pure (last b u)⟩
/-- The solver against the PRF: it passes oracle calls on, and asks the challenge for a stream at the hashed view. -/
def prfLayer := (openLayer (Γ := Γ) M C win).comp (below (G := O ⊕ Γ.Handle × Label Γ.Fp Γ.W Γ.Rnd × τ.Id × τ.Id × Γ.Dig)
  (RG := Two RO fun _ => Γ.Stream) () (fun
    | .inl y, u => .ask (.inl y) fun r => .ret (r, u)
    | .inr y, u => .ask (.inr (y.1, Γ.hashed y.2)) fun r => .ret (r, u)) fun b _ => b)
/-- The finder of two views with one digest: it draws each stream when a party first reads it, and at the end it searches
the views of the streams that were read. -/
def digestLayer (v₀ : Γ.View) := (openLayer (Γ := Γ) M C win).comp (below (RG := RO) (fun _ => none) (keeps fun _ => unif Γ.Stream)
  fun _ T => let Met (v : Γ.View) := ∃ x, T x ≠ none ∧ x.2.2.2.2 = v
    if h : ∃ p : Γ.View × Γ.View, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Γ.digest p.1 = Γ.digest p.2 then h.choose else (v₀, v₀))
/-- The layer answers a quantum call by at most one call, of its private oracle or of an oracle below that `o` marks, with
no draw and no change of state. Around a quantum adversary, its run has the distribution of the program `𝒜.through L`, which
has `q` slots in `d` layers. The classical calls of that program are those of the layer's code on the adversary's classical moves. -/
def Lifts {G : Type} {RG : G → Type} (L : Layer (Start P Γ) (Move.Reply (S := Real P Γ)) α Unit RG β) (o : G → Bool) : Prop :=
  let m := Sum.elim o fun _ : L.Z => true
  Law.Pointwise quantumMove m 1 L.host ∧ Hop.Uniform L.ν [Γ.Com] ∧
  ∀ (𝒜 : Attacker P Γ α) q d h, 𝒜.Caps quantumMove 1 q d h →
    Same (L.run 𝒜.shadow ()) (aside L.ν ((𝒜.through L).shadow ())) ∧
    (𝒜.through L).Meets (fun _ => false) (Law.Plain m · 1) q d 0 ∧
    ((𝒜.through L).tree ()).skel = L.first () >>= fun y => (𝒜.tree y.1).skel.serve L.host y.2 >>= fun r => L.last r.1 r.2

/-! ## The claims -/
/-- **The chance of the shadow is the chance by Born's rule.** The real game is the run of `realLayer`. On tables of the
oracles and of `G` that are drawn whole, the chance in the real game is the weight of the branches of the quantum run on
which the adversary wins. -/
def Played : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α), let L := realLayer (Γ := Γ) M C win
  (∀ A, (wired M).game C win.onWire A = L.run A ()) ∧ Lifts L (fun _ => true) ∧
  ∀ ν : (x : O) → PMF (RO x), Tabled (.random (laws ν L.ν)) (fun _ => true) ∧
    ∀ (𝒜 : Attacker P Γ α) q d h (T : Mixture (.random (laws ν L.ν)) fun _ => true), 𝒜.Caps quantumMove 1 q d h →
      (wired M).adv (.random ν) C win.onWire 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.through L).tree ()).form
        (T.part ω).answer (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **The two solvers of `Realizes` are quantum programs with the adversary's quantum calls and layers.** No quantum call
reaches the challenge of the PRF. -/
def Solvers : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (v₀ : Γ.View),
  ((∀ A : Adversary (Real P Γ) α, Same (toPrf (openGame M C win A)) ((prfLayer M C win).run A ())) ∧ Lifts (prfLayer (Γ := Γ) M C win) Sum.isLeft) ∧
  (∀ A, Same (toCollision (openGame M C win A) v₀) ((digestLayer M C win v₀).run A ())) ∧
    Lifts (digestLayer M C win v₀) fun _ => true
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (A : Adversary (Real P Γ) α) (h : ℕ), (∀ w, Law.Calls quantumMove (A w) h) →
  ∃ 𝒜 : Attacker P Γ α, 𝒜.shadow = A ∧ 𝒜.Caps quantumMove 1 0 0 h
/-- The advantages of the two solvers, for the goal `win`. -/
def solved (E : Env O RO) (win : LogGoal P α) (A : Adversary (Real P Γ) α) (v₀ : Γ.View) : ℝ :=
  prfMany E Γ.F (toPrf (openGame M C win A)) + collision E (fun v => pure (Γ.digest v)) (toCollision (openGame M C win A) v₀)
/-- **Forgeries on real messages, by quantum adversaries.** The four notions of `Statement/Goals`. The value `z` only fills the
parts of the state that these goals do not read. -/
def Forgeries : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (level : Fin 5)
  (n q d h b : ℕ) (v₀ : Γ.View) (z : (τ.Id → P.State) × P.onBoard.Shared),
  let Holds {α : Type} (real : Goal (Real P Γ) α) (ideal : Goal P.onBoard α) : Prop := ∀ 𝒜 : Attacker P Γ α,
    𝒜.Caps quantumMove 1 q d h → Budget P Γ 𝒜 n b →
    Near ((wired M).adv (.random ν) C real 𝒜.shadow - solved M C (.random ν) (onLog ideal z) 𝒜.shadow v₀)
      (M.adv (.random ν) C ideal (simulator b 𝒜.shadow)) (root Γ n q d h b) (extra Γ n q d h b)
  Holds ((wired M).unapproved level) (M.unapproved level) ∧ Holds ((wired M).unanswered level) (M.unanswered level) ∧
  Holds ((wired M).unreleased level) (M.unreleased level) ∧
  ∀ K : Marking P.onBoard, Holds ((wired M).strong (realMarks K) level) (M.strong K level)
/-- **The simulator calls the oracles, the parties and the other resources as often as the adversary does**, as in the
classical claim. So a cap on steps over the board is met at the adversary's own count. -/
def SameCalls : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (A : Adversary (Real P Γ) α) (b m : ℕ) o step a, (∀ w, (A w).Calls (realMoves o step a) m) →
  ∀ w, (simulator b A w).Calls (marks o step a) m
end Common.Channels.Quantum
