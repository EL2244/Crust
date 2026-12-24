import Gyre.Engine.Statement.Game
import Common.Threshold
/-! # Gyre's engine in the common game for threshold signatures

The engine of `Statement/Game` as a scheme of `Common.Threshold`. A run of a party starts a process, and the approval of a message
is a command to sign, which names the batch. Corruption is static, so it does not matter where a state is kept: the coins, the
processes, the stored shares and the pads lie in one ideal resource, which makes the moves of `Game.answer`. It shows everyone
all of its state but the coins, the pads and the values of stored shares, so the adversary sees more here than there. The hash `H`
of FIPS 204 and the engine's hash `G` are oracles, and ExpandA is a fixed function. The notion is level 2, counted at approval: a
signature is a forgery unless `T` parties, the corrupt ones among them, approved one request for its message. Only the ideal
resource reads the corrupt set `p.C`, for its channels, tags and pads. The mean over `ρ` in the bound is an assumption on a fixed
ExpandA. -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset MeasureTheory Function
open scoped BigOperators
variable (p : Setup) (E : Rho → Mat)

/-- A command names a signing task, or the members of a batch. -/
abbrev types : Types :=
  { Id := Party p, Card := Party p, Pub := Unit, Key := PK, Msg := Bytes, Sig := Sig, Label := Unit,
    Aux := Name p × ℕ × ℕ ⊕ Members p }
def committee : Committee (types p) := ⟨p.T, univ, ()⟩
abbrev Oracle := Bytes ⊕ HashIn p
abbrev Oracle.Ans : Oracle p → Type := Two (fun _ => Out) fun _ => Ext Fq
def Oracle.law : (x : Oracle p) → PMF (Oracle.Ans p x) | .inl _ => unif Out | .inr _ => unif (Ext Fq)
variable {p}
def keyOf (name : Name p) : PK := .of (name.rho, E name.rho) name.t

/-! ## The ideal resource -/
/-- A reply, and the state with the values of stored shares removed. -/
abbrev Seen (p : Setup) := List Fq × State p
def blank (s : State p) : State p := { s with disk := s.disk.map fun x => (x.1, x.2.1, 0) }
/-- A move of the game, or `none` for a look at the state. -/
def watch {Q σ : Type} {R : Q → Type} (H : Bytes → Out) (hook : Hook p Q R σ) (ω : Coins p) :
    Option (Move p) → State p × σ → Act p Q R (Seen p × State p × σ)
  | none, z => pure (([], blank z.1), z)
  | some mv, z => (fun y => ((y.1, blank y.2.1), y.2)) <$> answer gyre H E hook ω mv z
/-- The most attempts that one batch prepares. -/
def most (p : Setup) : ℕ := p.rows * p.N / 137077
/-- A program that reads `H` at the few points on which `F` depends, and returns a function that serves as well. -/
def reading {γ : Type 1} (F : (Bytes → Out) → γ) : Prog Bytes (fun _ => Out) (Bytes → Out) :=
  @epsilon _ ⟨pure fun _ => 0⟩ fun c => c.Calls (fun _ => true) (4 * most p) ∧ ∀ H, ∃ H', fixed H c = .pure H' ∧ F H' = F H
/-- `G` is an oracle of the game, and pads are drawn as they are read. -/
def pads : (x : Empty ⊕ Ask p) → (PadIn p → Option Fq) →
    Prog (Oracle p) (Oracle.Ans p) (Two (fun _ => Unit) Ask.Reply x × (PadIn p → Option Fq))
  | .inl e, _ => e.elim
  | .inr (.inl x), T => (·, T) <$> call (R := Oracle.Ans p) (.inr x)
  | .inr (.inr x), T => match T x with
    | some y => pure (y, T)
    | none => (fun y => (y, update T x (some y))) <$> sample (unif Fq)
abbrev Shared (p : Setup) := Coins p × State p × (PadIn p → Option Fq)
def perform (x : Option (Move p)) (z : Shared p) : Prog (Oracle p) (Oracle.Ans p) (Seen p × Shared p) := do
  let F (H : Bytes → Out) := watch (R := fun _ : Empty => Unit) E H (fun _ _ _ _ _ v u => pure (v, u)) z.1 x (z.2.1, ())
  let H ← (reading (p := p) F).via fun y => call (R := Oracle.Ans p) (.inl y)
  (fun y => (y.1.1, z.1, y.1.2.1, y.2)) <$> (F H).serve pads z.2.2
/-- The adversary itself may look and read pads. -/
def guard : Option (Move p) → Option (Move p) | some (.pad x) => some (.pad x) | _ => none

/-! ## The parties -/
/-- The move that party `i` makes on an input, where `n` is the process of the run. A request must name the key of the batch's task,
the committee and the listed members. -/
def move (i : Party p) (n : Option ℕ) (s : State p) : Command (types p) ⊕ Move p → Option (Move p)
  | .inl (.keygen c _) => if c = committee p then some (.start i .keygen) else none
  | .inl (.other (.inl (name, w, B))) => some (.start i (.sign name w B))
  | .inl (.sign ⟨h, signers, m, .inr M⟩) => (M i).bind fun k => if ∃ x ∈ s.procs[k]?, ∃ name w B, x.party = i ∧
      x.task = .sign name w B ∧ x.members = some M ∧ h = ⟨keyOf E name, committee p⟩ ∧ signers = {j | (M j).isSome}
      then some (.message k m) else none
  | .inl _ | .inr (.hash _) | .inr (.pad _) | .inr (.start ..) | .inr (.message ..) => none
  | .inr mv => if n = some mv.proc then some mv else none
/-- One step. A party keeps the process that each run started, and notes each key that it stores. -/
def act (i : Party p) (run : ℕ) (x : Command (types p) ⊕ Move p) (mine : ℕ → Option ℕ) :
    Prog (Option (Move p)) (fun _ => Seen p) ((List Fq × List (Threshold.Note (types p))) × (ℕ → Option ℕ)) := do
  let s := (← call none).2
  let y ← call (move E i (mine run) s x)
  pure ((y.1, (y.2.disk.drop s.disk.length).map fun e => .key (keyOf E e.2.1)),
    if s.procs.length < y.2.procs.length then update mine run (some s.procs.length) else mine)
variable (p)
abbrev scheme : Scheme (types p) (Oracle p) (Oracle.Ans p) where
  In := Move p
  Out := List Fq
  State := ℕ → Option ℕ
  Shared := Shared p
  Ask := Option (Move p)
  Ans _ := Seen p
  setup := (fun ω => ((), fun _ _ => none, ω, ⟨[], [], [], [], []⟩, fun _ => none)) <$> sample (unif (Coins p))
  card _ i := i
  coins := pure ()
  step i run x _ mine := (act E i run x mine).via fun y => call (R := Two (Oracle.Ans p) fun _ => Seen p) (.inr y)
  ideal bad c x := perform E (if ∃ i ∈ c, ¬ bad i then x else guard x)
  verify _ pk m σ := accepts (fun y => call (R := Oracle.Ans p) (.inl y)) 55 pk m σ
abbrev model : Model (scheme p E) := .static fun _ => p.f
abbrev Forger := Threshold.Adversary (scheme p E) (Forgery (types p))
variable {p}
/-- The game at level 2, in runs with at most `NG` key generations that opened `ρ` and at most `N` attempts that were opened. -/
def capped (NG N : ℕ) (A : Forger p E) : Prog (Oracle p) (Oracle.Ans p) Prop := (model p E).game p.C (fun f g => do
  pure ((← (model p E).unapproved 2 f g) ∧ g.shared.2.1.born.length ≤ NG ∧ (g.shared.2.1.first.map (·.2.2)).sum ≤ N)) A
/-- The chance of a win when `H` is a fixed function and `G` a random oracle. -/
def chanceAt (H : Bytes → Out) (c : Prog (Oracle p) (Oracle.Ans p) Prop) : ℝ := (Env.fixed H).Pr (aside (fun _ => unif (Ext Fq)) c)

/-! ## The reduction -/
/-- The common game's host, with `H` computed and all else passed to the resource. -/
def relay (H : Bytes → Out) : (x : Threshold.Move (scheme p E)) → Log (scheme p E) × (Party p → ℕ → Option ℕ) →
    Prog (Option (Move p)) (fun _ => Seen p) (x.Reply × Log (scheme p E) × (Party p → ℕ → Option ℕ))
  | .oracle (.inl y), g => pure (H y, g)
  | .oracle (.inr y), g => (fun r => (Ext.read (r.1.getD · 0) 0, g)) <$> call (some (.hash y))
  | .step i run x, g => if ¬ g.1.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun y => (some y.1, g.1.add (.step i run x y.1.1 y.1.2), update g.2 i y.2)) <$> act E i run x (g.2 i)
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, g.1.Corrupt i then (some ·, g) <$> call (guard x) else pure (none, g)
def relayed (H : Bytes → Out) (A : Forger p E) : Prog (Option (Move p)) (fun _ => Seen p) (Forgery (types p)) :=
  Prod.fst <$> (A ((), fun i => if i ∈ p.C then some (fun _ => none) else none)).serve (relay E H)
    (⟨(), p.C.toList.map .corrupt⟩, fun _ _ => none)
/-- The forger of the online game: `Engine.toOnline`, around the common game's host. -/
def toOnline (H : Bytes → Out) (g N : ℕ) (A : Forger p E) : Online.Forger (.plain H E) := fun pk => do
  let ω ← sample (unif (Coins p))
  (fun y => (y.1.msg, y.1.sig)) <$> aside Ask.law ((relayed E H A).serve (watch E H (planted gyre H E g N pk.1.1 pk.2 (fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) ω) ω) (⟨[], [], [], [], []⟩, [], 0))

/-! ## The claims -/
/-- The adversary calls `G` at most `qG` times and drives at most `a` steps. -/
def Bounded (A : Forger p E) (qG a : ℕ) : Prop :=
  ∀ i, (A i).Calls (· matches .oracle (.inr _)) qG ∧ (A i).Calls (· matches .step ..) a
/-- The bound of `Engine.Unforgeable`, at this reduction. -/
def bound (H : Bytes → Out) (A : Forger p E) (NG N qG a L : ℕ) : ℝ :=
  let W := World.plain H E
  ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline E H g N A)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline E H g N A) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.N * a) * luck p
/-- For every function in place of `H`, with any caps. -/
def AtEachHash : Prop := ∀ (p : Setup) E H (A : Forger p E) (NG N qG a L : ℕ), p.Ok → Bounded E A qG a → 6 ≤ L →
  chanceAt H (capped E NG N A) ≤ bound E H A NG N qG a L ∧ ∀ g, Online.Starts _ (toOnline E H g N A) N
/-- With `H` a random oracle, the advantage in the common game is at most the mean of that bound over all tables of `H`. Here the caps
are those that the number of processes sets. -/
def AtRandomHash : Prop := ∀ (p : Setup) E (A : Forger p E) (qG a L : ℕ), p.Ok → Bounded E A qG a → 6 ≤ L →
  ENNReal.ofReal ((model p E).adv (.random (Oracle.law p)) p.C ((model p E).unapproved 2) A) ≤
    letI : MeasurableSpace Out := ⊤
    ∫⁻ H, .ofReal (bound E H A p.procs (p.procs * most p) qG a L) ∂Measure.infinitePi fun _ : Bytes => (unif Out).toMeasure
/-- The reader of each move is faithful: it stays within its count, and the move under what it returns is the move under `H`. -/
def Faithful : Prop := ∀ (p : Setup) E (ω : Coins p) x (s : State p),
  let F (H : Bytes → Out) := watch (R := fun _ : Empty => Unit) E H (fun _ _ _ _ _ v u => pure (v, u)) ω x (s, ())
  (reading (p := p) F).Calls (fun _ => true) (4 * most p) ∧ ∀ H, ∃ H', fixed H (reading (p := p) F) = .pure H' ∧ F H' = F H
/-- A move of the resource reads `H` at most `4 · most p` times. -/
def FewReads : Prop := ∀ (p : Setup) E x (z : Shared p), (perform E x z).Calls Sum.isLeft (4 * most p)
end Gyre.Engine.Scheme
