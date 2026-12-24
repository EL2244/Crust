import Common.Channels.Statement
import Common.Tools.Coupled
import Common.Tools.OracleTable
import Common.Tools.Calls
/-! # The channels as a host, and the plan of the proof

The adversary and the protocol's own code form one program `around`, which calls the channels. Two hosts answer: the
parties' channel code on random streams, and the board with the simulator. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

/-- A party tests a reply, a party carries out an act, or the adversary calls a primitive. -/
inductive Core (Γ : Suite ρ) | hear (i : τ.Id) (e : Γ.Proof) | emit (i : τ.Id) (n : ℕ) (x : Act ρ ρ.V ρ.D)
  | prim (c : Option τ.Id) (y : Γ.Prim)
abbrev Core.Ans : Core Γ → Type | .hear .. => Prop | .emit .. => Γ.Msg | .prim _ y => y.Ans
def Suite.Prim.idle : (y : Γ.Prim) → y.Ans | .stream .. => (0, 0, default) | .G .. => (default, 0) | .key .. => ()
/-- Programs with draws alone. -/
abbrev Draws := Prog Empty fun _ => Unit
def Draws.law {β : Type} (p : Draws β) : PMF β := (lawWith (fun x (_ : Unit) => x.elim) p ()).map Prod.fst
/-- A release or a pass needs the reply that a party accepted last. -/
def Allowed (cur : Option Γ.Proof) (l : Γ.Local) : Act ρ ρ.V ρ.D → Prop
  | .release a => (∃ e ∈ cur, e.releases = some a) ∧ l.got a = none
  | .passes a => ∃ e ∈ cur, e.passes = some a
  | _ => True
abbrev Table (Γ : Suite ρ) := Γ.Handle × Γ.Input → Option Γ.Stream
variable (bad : τ.Id → Prop)

/-! ## The parties' code on random streams -/
structure RealSt (Γ : Suite ρ) where
  (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (net : Γ.Net) (tab : Table Γ)
def RealSt.init : RealSt Γ := ⟨fun _ => .init Γ, fun _ => none, .init Γ, fun _ => none⟩
def RealSt.run {β : Type} (s : RealSt Γ) (c : Option τ.Id) (p : Γ.Code β) : Draws (β × RealSt Γ) :=
  (fun r => (r.1, { s with net := r.2.1, tab := r.2.2 })) <$> p.serve (serve Γ.random bad c) (s.net, s.tab)
def realCore : (x : Core Γ) → RealSt Γ → Draws (x.Ans × RealSt Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1, { r.2 with
      loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$> s.run bad i (hear i (s.loc i) e)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$>
        s.run bad i (emit i n ((s.cur i).getD .none) (s.loc i) x)
  | .prim c y, s => if ∀ i ∈ c, bad i then s.run bad c (.ask y .ret) else pure (y.idle, s)

/-! ## The board with the simulator -/
structure IdealSt (Γ : Suite ρ) where (sim : Sim Γ) (cur : τ.Id → Option Γ.Proof) (board : Board ρ)
def IdealSt.init : IdealSt Γ := ⟨.init, fun _ => none, .init ρ⟩
def onBoard {β : Type} (p : Looks ρ β) (b : Board ρ) : Draws (β × Board ρ) := p.serve (fun x b => pure (b.look bad x)) b
/-- A pass also needs the board's verdict. -/
def verdict (b : Board ρ) (e : Γ.Proof) (ok : Prop) : Prop := ok ∧ ∀ a ∈ e.passes, b.Passes bad a
def idealCore : (x : Core Γ) → IdealSt Γ → Draws (x.Ans × IdealSt Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (verdict bad r.2 e r.1.1,
      ⟨r.1.2, update s.cur i (if verdict bad r.2 e r.1.1 then some e else none), r.2⟩)) <$> onBoard bad (s.sim.hear bad i e) s.board
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.sim.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, ⟨r.1.2, s.cur, r.2⟩)) <$>
        onBoard bad (s.sim.emit bad i n ((s.cur i).getD .none) x.head) (s.board.act bad i x).2
  | .prim c y, s => if ∀ i ∈ c, bad i then (fun r => (r.1.1, ⟨r.1.2, s.cur, r.2⟩)) <$>
      onBoard bad (s.sim.run bad c (.ask y .ret)) s.board else pure (y.idle, s)

/-! ## The program around the channels -/
abbrev Around (O : Type) (RO : O → Type) (Γ : Suite ρ) := Prog (O ⊕ Core Γ) (Two RO Core.Ans)
/-- The chance that `Z` returns true, when `E` answers the oracles and `h` the other calls from the state `s`. -/
def beside {Q σ : Type} {R : Q → Type} (E : Env O RO) (h : (x : Q) → σ → Draws (R x × σ)) :
    (x : O ⊕ Q) → E.σ × σ → PMF (Two RO R x × E.σ × σ)
  | .inl x, u => (E.answer x u.1).map fun r => (r.1, r.2, u.2)
  | .inr x, u => (h x u.2).law.map fun r => (r.1, u.1, r.2)
def chance {Q σ : Type} {R : Q → Type} (E : Env O RO) (h : (x : Q) → σ → Draws (R x × σ)) (s : σ)
    (Z : Prog (O ⊕ Q) (Two RO R) Prop) : ℝ≥0∞ := mean E.start fun e => mean (lawWith (beside E h) Z (e, s)) fun r => ind r.1
variable (P : Protocol τ O RO ρ)
def lift {β : Type} (p : Prog O RO β) : Around O RO Γ β := p.via fun y => .ask (.inl y) .ret
/-- The state of the game without the channels. -/
structure Outer where (log : Log P.onBoard) (state : τ.Id → P.State) (shared : P.Shared)
/-- The calls of a step of party `i`. -/
def inner (i : τ.Id) (ok : Prop) (e : Γ.Proof) : (y : (O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) → List (Act ρ ρ.V ρ.D) × P.Shared →
    Around O RO Γ (Two (Two RO P.Ans) (Act.Ans ρ) y × List (Act ρ ρ.V ρ.D) × P.Shared)
  | .inl (.inl y), t => .ask (.inl y) fun r => .ret (r, t)
  | .inl (.inr y), t => (fun r => (r.1, t.1, r.2)) <$> lift (P.ideal bad (some i) y t.2)
  | .inr y, t => pure ((answer ok e y t.1).1, (answer ok e y t.1).2, t.2)
variable {P} (M : Model P.onBoard)
def outer : (x : Move (Real P Γ)) → Outer P → Around O RO Γ (x.Reply × Outer P)
  | .oracle x, g => .ask (.inl x) fun r => .ret (r, g)
  | .corrupt _, g => pure (none, g)
  | .ideal c (.inl y), g => if ∀ i ∈ c, bad i then
      (fun r => (some r.1, { g with shared := r.2 })) <$> lift (P.ideal bad c y g.shared) else pure (none, g)
  | .ideal c (.inr y), g => if ∀ i ∈ c, bad i then .ask (.inr (.prim c y)) fun r => .ret (some r, g) else pure (none, g)
  | .step i n x, g => let x' := x.map id (·.1)
    if ¬ bad i ∧ M.allows g.log i n x' ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then do
      let e := x.elim (fun _ => .none) (·.2)
      let c ← sample P.coins
      let ok ← (.ask (.inr (.hear i e)) .ret : Around O RO Γ Prop)
      let ((y, s), acts, z) ← (P.step i n x' c (g.state i)).serve (inner bad P i ok e) ([], g.shared)
      let msgs ← acts.mapM fun a => (.ask (.inr (.emit i n a)) .ret : Around O RO Γ Γ.Msg)
      pure (some ((y.1, msgs), y.2), ⟨g.log.add (.step i n x' y.1 y.2), update g.state i s, z⟩)
    else pure (none, g)
def around (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) : Around O RO Γ Prop := do
  let (pub, state, shared) ← lift P.setup
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i, .init Γ) else none)).serve (outer (· ∈ C) M)
    ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩
  lift (win a g.log)

/-! ## The steps of the proof -/
/-- The weight of a call in calls of `G`. -/
def weight : O ⊕ Core Γ → ℕ
  | .inr (.hear ..) => ρ.N | .inr (.emit ..) | .inr (.prim _ (.G ..)) => 1 | _ => 0
def isHear : O ⊕ Core Γ → Bool | .inr (.hear ..) => true | _ => false
variable (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α)
/-- The real game is the open game under keys. -/
def GlueKeys : Prop := (wired M).adv E C win.onWire A =
  E.Pr (Prod.fst <$> (toPrf (openGame M C win A)).serve (underKeys Γ.F) fun _ => none)
/-- Hashed views and plain views differ on a collision alone. -/
def Digests : Prop := ∀ (D : Prog (O ⊕ Γ.Handle × Γ.Input) (Two RO fun _ => Γ.Stream) Prop) (v₀ : Γ.View),
  E.Pr (aside (fun _ => unif Γ.Stream) (toPrf D)) ≤ E.Pr (aside (fun _ => unif Γ.Stream) D) +
    collision E (fun v => pure (Γ.digest v)) (toCollision D v₀)
/-- The open game on random streams is the program around the parties' code. -/
def GlueReal : Prop := E.law (aside (fun _ => unif Γ.Stream) (openGame M C win A)) True =
  chance E (realCore (· ∈ C)) .init (around M C win A)
/-- The game over the board, with the simulator, is the same program around the ideal host. -/
def GlueIdeal : Prop := ∀ b, (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) → chance E (idealCore (· ∈ C)) .init (around M C win A) ≤
  E.law (M.game C win.onBoard (simulator b A)) True
def GlueBudget : Prop := ∀ n q b, Budget P Γ A n q b →
  (around M C win A).Spent weight (q + n * (b + ρ.N)) ∧ (around M C win A).Calls isHear n
/-- The core of the proof. -/
def CoreBound (E : Env O RO) (Γ : Suite ρ) : Prop := ∀ (bad : τ.Id → Prop) (Z : Around O RO Γ Prop) (t n : ℕ),
  Z.Spent weight t → Z.Calls isHear n → chance E (realCore bad) .init Z ≤ chance E (idealCore bad) .init Z +
    (n * ρ.N / Fintype.card Γ.Tag + 2 * t ^ 2 / Fintype.card Γ.Rnd + 2 * t ^ 2 / Fintype.card Γ.Fp)
end Common.Channels
