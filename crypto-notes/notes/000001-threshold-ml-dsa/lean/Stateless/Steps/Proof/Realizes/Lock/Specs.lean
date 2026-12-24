import Stateless.Steps.Proof.Realizes.Lock.Inv
/-! # Two runs in step: what each operation does

Each claim runs one operation, or one short part of a reply, in both games from twin states. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64 FinalPair)
open Stateless.Sessions (Index Item Book label)

variable {P : Setup} (X : Fix P)
/-- The operations that make no record. -/
structure PlainSpec (a : St P) (b : St P × Book) : Prop where
  ro : ∀ x, X.Sync Calm a b (core (.ro x)) (core (.ro x)) fun v v' a' _ => v = v' ∧ a'.T (.pub x) = some v
  check : ∀ x t, X.SyncO Calm a b (checkMac x t) (checkMac x t) fun _ _ _ _ => x.key.HeldBy X.J ∨ x ∈ a.log.issued
  unsealHeld : ∀ i l V c, (KeyName.pair s(i, l)).HeldBy X.J → X.Sync Calm a b (core (.unseal i l V c)) (core (.unseal i l V c))
    fun v v' _ _ => v = c - X.held (.pad i l V) ∧ v' = v
  unsealHidden : ∀ i l V c b₀ b₀' u, ¬ (KeyName.pair s(i, l)).HeldBy X.J → a.kept.chan (i, l, V) = some b₀ →
    b.1.kept.chan (i, l, V) = some b₀' → a.T (.u i l V) = some u →
    X.Sync Calm a b (core (.unseal i l V c)) (core (.unseal i l V c)) fun v v' _ _ => v = c - (u - b₀) ∧ v' = c - (u - b₀')
  etaHeld : ∀ j V η η', j ≠ X.J → X.Sync Calm a b (core (.etaMac j V η)) (core (.etaMac j V η'))
    fun v v' _ _ => v = P.mac (X.held (.etaKey j V)) η ∧ v' = P.mac (X.held (.etaKey j V)) η'
  etaHidden : ∀ i V η, a.log.etas V = none → X.Sync (Moves (some (i, 0, V)) ∅) a b (core (.etaMac X.J V η)) (core (.etaMac X.J V η))
    fun v v' a' b' => v = v' ∧ a'.log.etas V = some η ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan
  etaCheck : ∀ j V η t, (j = X.J → a.log.etas V ≠ none) →
    X.SyncO Calm a b (do need (← OptionT.lift (core (.etaCheck j V η t)))) (do need (← OptionT.lift (core (.etaCheck j V η t))))
      fun _ _ _ _ => j = X.J → a.log.etas V = some η
  tags : ∀ l p W i, X.Sync Calm a b (ext (.tags l p W i)) (ext (.tags l p W i))
    fun v v' _ _ => v = X.one.tagsOf l p W i ∧ v' = X.two.tagsOf l p W i
  issue : ∀ x, X.Sync (Moves none {x}) a b (core (.issue x)) (core (.issue x)) fun v v' _ _ => v = v'
/-- The messages of a reply of steps 1 to 5 that runs for the first time. -/
def SealSpec (a : St P) (b : St P × Book) : Prop := ∀ (s : Sess) y n V (out out' : Place → Option (Payload P)), s.S.Distinct →
  out y = none → (∀ x, (out x = none ∧ out' x = none) ∨ ∃ m m', out x = some (.sealed m) ∧ out' x = some (.sealed m') ∧
    if X.Holds s y x then shape s n y x m = shape s n y x m'
    else a.kept.chan (s.party y, s.party x, V) = none ∧ b.1.kept.chan (s.party y, s.party x, V) = none) →
  X.Sync (Moves (some (s.party y, y, V)) Set.univ) a b (sendAll s y n V out) (sendAll s y n V out') fun w w' a' b' => w = w' ∧
    (∀ x ∈ a'.log.issued, x ∈ a.log.issued ∨ ∃ x' c t, w x' = some (.sealed c, t) ∧ x = .link (s.party y) (s.party x') V (.sealed c)) ∧
    ∀ x, (out x = none → w x = none) ∧ ∀ m m', out x = some (.sealed m) → out' x = some (.sealed m') →
      X.Sent a' s V n y x m (w x) ∧ X.Sent b' s V n y x m' (w x)
/-- The messages of steps 6 to 8. -/
def ClearSpec (a : St P) (b : St P × Book) : Prop := ∀ (s : Sess) y n V (out : Place → Option (Payload P)),
  (∀ x c, out x ≠ some (.sealed c)) →
  X.Sync (Moves none {x | ∃ x' m, out x' = some m ∧ x = .link (s.party y) (s.party x') V m}) a b
    (sendAll s y n V out) (sendAll s y n V out) fun w w' _ _ => w = w'
/-- The steps of the proofs. -/
structure ProofSpec (a : St P) (b : St P × Book) : Prop where
  firstHeld : ∀ k VP c T, k.HeldBy X.J → X.SyncO Calm a b (firstOf k VP c T) (firstOf k VP c T)
    fun p p' a' _ => p = p' ∧ X.Firsted a'.T k VP c T p
  firstKept : ∀ VP ρ ρ', ¬ ρ.k₁.HeldBy X.J → ρ'.k₁ = ρ.k₁ → a.kept.prf VP = some ρ → b.1.kept.prf VP = some ρ' →
    X.SyncO Calm a b (firstOf ρ.k₁ VP ρ.c ρ.T₁) (firstOf ρ.k₁ VP ρ.c ρ'.T₁) fun p p' _ _ => p = p'
  secondHeld : ∀ k V₀ VP ms T, k.HeldBy X.J → X.Sync Calm a b (core (.secondD k V₀ VP ms T)) (core (.secondD k V₀ VP ms T))
    fun v v' a' _ => v = v' ∧ X.Seconded a'.T k V₀ VP ms T v.1 v.2
  secondKept : ∀ VP ρ ρ', ¬ ρ.k₂.HeldBy X.J → ρ'.k₂ = ρ.k₂ → ρ'.V₀ = ρ.V₀ → a.kept.prf VP = some ρ → b.1.kept.prf VP = some ρ' →
    X.Sync Calm a b (core (.secondD ρ.k₂ ρ.V₀ VP ρ.ms ρ.T₂)) (core (.secondD ρ.k₂ ρ.V₀ VP ρ'.ms ρ'.T₂)) fun v v' _ _ => v = v'
  otherHeld : ∀ y V V₀ k sh ms T, k.HeldBy X.J →
    X.Sync Calm a b (core (.secondE y V V₀ k sh ms T)) (core (.secondE y V V₀ k sh ms T))
      fun v v' a' b' => v = v' ∧ X.Viewed a' y V V₀ k sh v.1 ∧ X.Viewed b' y V V₀ k sh v.1 ∧ X.Seconded a'.T k V₀ v.1 ms T v.2.1 v.2.2
  otherKept : ∀ y V sh sh' VP ρ ρ', ¬ ρ.k₂.HeldBy X.J → ρ'.k₂ = ρ.k₂ → ρ'.V₀ = ρ.V₀ → a.kept.prf VP = some ρ →
    b.1.kept.prf VP = some ρ' → X.Viewed a y V ρ.V₀ ρ.k₂ sh VP → X.Viewed b.1 y V ρ.V₀ ρ.k₂ sh' VP →
    X.Sync Calm a b (core (.secondE y V ρ.V₀ ρ.k₂ sh ρ.ms ρ.T₂)) (core (.secondE y V ρ.V₀ ρ.k₂ sh' ρ'.ms ρ'.T₂)) fun v v' _ _ => v = v'
  proveD : ∀ i V k₁ k₂ V₀ VP T₁ T₂ T₁' T₂', Free a i 0 V → Free b.1 i 0 V → a.T (.pub (.prover 0 V none)) = some VP →
    k₁.HeldBy X.J ∨ k₂.HeldBy X.J → Fine T₁ T₂ → Fine T₁' T₂' → Ops.Holds T₁ T₂ → Ops.Holds T₁' T₂' →
    (k₁.HeldBy X.J → T₁ = T₁') → (k₂.HeldBy X.J → T₂ = T₂') →
    X.Sync (Moves (some (i, 0, V)) ∅) a b (core (.proveD k₁ k₂ V₀ VP T₁ T₂)) (core (.proveD k₁ k₂ V₀ VP T₁' T₂'))
      fun v v' a' b' => v.2 = v'.2 ∧ (k₂.HeldBy X.J → v.1 = v'.1) ∧ a'.log.etas = a.log.etas ∧
        X.Proved a' k₁ k₂ V₀ VP T₁ T₂ v.1 v.2 ∧ X.Proved b' k₁ k₂ V₀ VP T₁' T₂' v'.1 v'.2 ∧
        a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan
  proveE : ∀ i y V V₀ k₁ k₂ sh sh' T₁ T₂ T₁' T₂', Free a i y V → Free b.1 i y V →
    k₁.HeldBy X.J ∨ k₂.HeldBy X.J → Fine T₁ T₂ → Fine T₁' T₂' → Ops.Holds T₁ T₂ → Ops.Holds T₁' T₂' →
    (k₁.HeldBy X.J → T₁ = T₁') → (k₂.HeldBy X.J → T₂ = T₂' ∧ sh = sh') →
    X.Sync (Moves (some (i, y, V)) ∅) a b (core (.proveE y V V₀ k₁ k₂ sh T₁ T₂)) (core (.proveE y V V₀ k₁ k₂ sh' T₁' T₂'))
      fun v v' a' b' => v.1 = v'.1 ∧ v.2.2 = v'.2.2 ∧ (k₂.HeldBy X.J → v.2.1 = v'.2.1) ∧
        X.Viewed a' y V V₀ k₂ sh v.1 ∧ X.Viewed b' y V V₀ k₂ sh' v.1 ∧
        X.Proved a' k₁ k₂ V₀ v.1 T₁ T₂ v.2.1 v.2.2 ∧ X.Proved b' k₁ k₂ V₀ v.1 T₁' T₂' v'.2.1 v'.2.2 ∧
        a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.1.kept.chan
/-- All of these hold from twin states. -/
def OpSpecs : Prop := ∀ a b, X.Twins a b.1 → X.PlainSpec a b ∧ X.SealSpec a b ∧ X.ClearSpec a b
def ProofSpecs : Prop := ∀ a b, X.Twins a b.1 → X.ProofSpec a b

/-- A part that draws streams alone. -/
structure Streamed (σ σ' : St P) : Prop where
  later : Later σ σ'
  ghost : σ'.1 = σ.1
  T : σ'.T = σ.T
/-- The streams of a round keep the match. The party drew those of the rounds before. -/
def StreamSpec : Prop := X.Ok → ∀ (a : St P) (b : St P × Book) (s : Sess) mu y n slots V (z : Run P Unit) (z' : Run P Shown),
  X.Twins a b.1 → X.Match a.T a.2.S b.1.2.S → s.Valid → s.blank = s → s.party y ≠ X.J → z'.views = z.views →
  Hist a.T s (label mu) (update z.views n V) slots n →
  (if n = 0 then z.stA = 0 ∧ z.stB = 0 ∧ z'.stA = 0 ∧ z'.stB = 0
    else X.Drew a s mu y (n - 1) slots z ∧ X.Drew b.1 s mu y (n - 1) slots z') →
  X.Sync Streamed a b (streams s y n V z) (streams s y n V z') fun w w' a' b' => X.Match a'.T a'.2.S b'.2.S ∧
    X.Drew a' s mu y n slots w ∧ X.Drew b' s mu y n slots w' ∧
    w = { z with views := update z.views n V, stA := w.stA, stB := w.stB } ∧
    w' = { z' with views := update z.views n V, stA := w'.stA, stB := w'.stB }
/-- The match stays as the main table grows. -/
def MatchGrows : Prop := ∀ T T' S S', Inj T' → Grow T T' → X.Match T S S' → X.Match T' S S'

/-- How the invariant is kept. -/
structure InvSpec : Prop where
  /-- Under parts that give only MACs on messages and facts that the game of sessions allows. -/
  moves : ∀ D z a b a' b' N, X.Inv D z a b → X.Went (Moves none N) a b a' b' →
    (∀ x ∈ N, match x with
      | .link _ _ V m => (∀ c, m ≠ .sealed c) ∧ V ∈ Names a'.T ∧ (¬ x.key.HeldBy X.J → X.Clear a'.T V m)
      | .cookie i l f | .directed i _ l f => X.FactOK b.2 i l f) → X.Inv D z a' b'
  streamed : ∀ D z a b a' b', X.Inv D z a b → X.Went Streamed a b a' b' → X.Match a'.T a'.2.S b'.1.2.S → X.Inv D z a' b'
  /-- When the book or the notes grow. -/
  book : ∀ D z z' a b b', X.Inv D z a b → Fuller b.2 b' → z.took ⊆ z'.took → X.End z' b' → X.Inv D z' a (b.1, b')
  free : ∀ D z a b (s : Sess) l views slots n y, X.Inv D z a b → s.Valid → s.blank = s → Hist a.T s l views slots n →
    D (s.party y, views n) = none → Free a (s.party y) y (views n) ∧ Free b.1 (s.party y) y (views n)
  /-- With a new record. -/
  add : ∀ D z a b a' b' (ρ : Rec P) V, X.Inv D z a b → D (ρ.s.party ρ.y, V) = none →
    X.Went (Moves (some (ρ.s.party ρ.y, ρ.y, V)) Set.univ) a b a' b' →
    (∀ x ∈ a'.log.issued, x ∈ a.log.issued ∨ ∃ x' c t, ρ.one.z.sent x' = some (.sealed c, t) ∧
      x = .link (ρ.s.party ρ.y) (ρ.s.party x') V (.sealed c)) →
    X.RecOK D z a' b' (ρ.s.party ρ.y, V) ρ → X.Inv (update D (ρ.s.party ρ.y, V) (some ρ)) z a' b'
/-- A delivery. -/
def OpenSpec : Prop := ∀ D z a b (s : Sess) mu y n slots d (w : Run P Unit) (w' : Run P Shown), X.Inv D z a b → s.Valid → s.blank = s →
  mu.length = 64 → s.party y ≠ X.J → Hist a.T s (label mu) w.views slots n → w'.views = w.views → w'.sent = w.sent →
  X.SyncO Calm a b (openDelivery s y n d w) (openDelivery s y n d w') fun v v' a' _ => v.2 = v'.2 ∧
    a'.T (.pub (.next (w.views n) d.slots)) = some v.2 ∧ X.Heard D a' s mu y n (w.views n) w.sent d v.1 v'.1
end Stateless.Steps.Ops.Fix
