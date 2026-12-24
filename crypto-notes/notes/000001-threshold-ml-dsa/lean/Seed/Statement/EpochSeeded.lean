import Seed.Statement.EpochReal
/-! # An epoch over the real layers, with the phase's secrets hashed from the process's seed

The game of Seed.Statement.EpochReal, with the phase's secrets hashed and not drawn. A random oracle gives a process's
phase seed from its process seed, under its attempt and point. A second one gives the seed of its phase key and, for
each batch's name, its batch seed. The process that the named run lists at its own point gives that point's batch
seeds, and other points keep fresh draws. The adversary may call both oracles, and sees a phase seed once its process
is exposed for tails.

A written-out simulator turns each adversary into one of that game, and each event keeps its chance up to a term for
guesses: a call holds a hidden seed at its address, or two processes at one address have one. So the bounds of that file
carry over, at two costs. The term is below 2^-180 for seeds of 32 bytes, long-term secrets of 64, 2^64 calls, 2^39
processes, 2^20 parties and L = 2^10 processes of a party in one attempt. The larger cost is that the simulator makes up
to L + 1 calls for one, so the bounds are read at (L + 1) q calls. At the sizes of that file and L = 2^10, the terms
beside the advantages grow from 2^-116.7 to 2^-110.3 for the message and from 2^-115.7 to 2^-109.3 for seeds, and
guesses lead. The message pays 2^58 IND-CCA terms there, as on drawn seeds. With no restarts the terms grow by 0.1 bit,
to 2^-125.6 and 2^-124.6. Rounds and calls for signatures pass one for one.

Limits. The second oracle refuses calls for batch seeds before the phase's start, also on a phase seed that was shown,
so an adversary that hashes earlier is not covered. An address holds the attempt and the batch's name itself, where the
protocol hashes a batch seed under a digest that also holds the table's root. The code draws session key and phase key
at one address from different seeds, where the oracles here are independent, and it draws the coins of signatures from
the phase seed too, with no oracle here. No clause here covers these two. Theorem 1 of proofs/varve-padding.md covers both, beside its other terms at (2q + 3
N_p) L / 2^256 together for N_p processes in all, twice for seeds. No theorem
joins hashed seeds with the leaf or the late name of Seed.Statement.EpochLate. The simulator draws its tables whole, and
Seed.Statement.LazyEpochReal shows that its answers read few cells. The other limits of the first file stay, and
adversaries are classical. -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (ownerAt)
variable (w : World) (Φ : Type)

abbrev Name := Phase.Name Zp w.f
/-- The two oracles, with phase seeds in Φ. -/
abbrev Oracles := (w.S × Zp × w.Gs → Φ) × (w.S × Zp × Φ → w.Ss × (w.Name → w.Bs))
/-- The adversary's calls: those of that game, the first oracle, the second for a key's seed or a batch seed, and the
phase seed of a process. -/
inductive Seeded
  | play (x : w.Call) | phase (s : w.S) (i : Zp) (u : w.Gs) | key (s : w.S) (i : Zp) (v : Φ)
  | batch (s : w.S) (i : Zp) (v : Φ) (n : w.Name) | seedOf (π : w.Pr)
variable {w Φ} in
abbrev Seeded.Reply : w.Seeded Φ → Type
  | .play x => x.Reply | .phase .. => Φ | .key .. => w.Ss | .batch .. => Option w.Bs | .seedOf _ => Option Φ
/-- The calls behind the outer layer. A call of Seed.Statement.EpochReal comes with the run named so far. -/
inductive Deep
  | inner (r : Option w.Run) (u : w.Inner) | phase (s : w.S) (i : Zp) (u : w.Gs) | grow (s : w.S) (i : Zp) (v : Φ)
  | seed (π : w.Pr)
variable {w Φ} in
abbrev Deep.Reply : w.Deep Φ → Type
  | .inner _ u => u.Reply | .phase .. => Φ | .grow .. => w.Ss × (w.Name → w.Bs) | .seed _ => Φ
variable {w Φ}
def deep (x : w.Deep Φ) : Prog (w.Deep Φ) Deep.Reply x.Reply := call x
/-- The outer layer of that game, beside the oracles. -/
def outerS : (x : w.Seeded Φ) → Option w.Run × Bool → Prog (w.Deep Φ) Deep.Reply (x.Reply × Option w.Run × Bool)
  | .play x, s => (front x s).via fun u => deep (.inner s.1 u)
  | .phase a i u, s => (·, s) <$> deep (.phase a i u)
  | .key a i v, s => (fun o : w.Ss × _ => (o.1, s)) <$> deep (.grow a i v)
  | .batch a i v n, s => if s.1 = none then pure (none, s) else
      (fun o : _ × (w.Name → w.Bs) => (some (o.2 n), s)) <$> deep (.grow a i v)
  | .seedOf π, s => do
      let o : Option Bool ← deep (.inner s.1 (.seed (onGame (.bared π))))
      if o = some true then (fun v : Φ => (some v, s)) <$> deep (.seed π) else pure (none, s)
/-- The process that the run lists at its own point j. -/
def ownAt (r : w.Run) (j : Zp) : Option w.Pr :=
  (ownerAt r j).filter fun π => w.seed.attempt π = r.1 ∧ w.seed.point π = j
/-- The phase's draws with the batch seeds sd. -/
def reseed (e : w.KeysDraws) (sd : w.Name → Zp → w.Bs) : w.KeysDraws := (((sd, e.1.1.2), e.1.2), e.2)
/-- The batch seeds in the run r, if X gives those of each process. -/
def batchSeeds (e : w.KeysDraws) (X : w.Pr → w.Name → w.Bs) (r : Option w.Run) (n : w.Name) (j : Zp) : w.Bs :=
  ((r.bind (ownAt · j)).map (X · n)).getD (e.1.1.1 n j)
variable (d : w.SeedDraws) (T : w.Oracles Φ)
def phaseSeeds (π : w.Pr) : Φ := T.1 (w.seed.attempt π, w.seed.point π, d.2.1 π)
/-- What the phase seed of π gives: the seed of its phase key and its batch seeds. -/
def fruit (π : w.Pr) : w.Ss × (w.Name → w.Bs) := T.2 (w.seed.attempt π, w.seed.point π, phaseSeeds d T π)
/-- The host of that game on the hashed seeds, and the oracles. -/
def deepHost (seeds : Bool) (e : w.KeysDraws) : (x : w.Deep Φ) → w.State → x.Reply × w.State
  | .inner r u, σ => host seeds (phaseKeys fun π => (fruit d T π).1) (fun π => (fruit d T π).1) d
      (reseed e (batchSeeds e (fun π => (fruit d T π).2) r)) u σ
  | .phase a i u, σ => (T.1 (a, i, u), σ)
  | .grow a i v, σ => (T.2 (a, i, v), σ)
  | .seed π, σ => (phaseSeeds d T π, σ)

variable [Fintype Φ] [Nonempty Φ]
instance : Finite (w.Oracles Φ) :=
  have : Finite (w.Ss × (w.Name → w.Bs)) := inferInstance
  inferInstance
instance : Nonempty (w.Oracles Φ) := ⟨(fun _ => choice ‹_›, fun _ => choice inferInstance)⟩
instance : Nonempty (w.Seeds × w.KeysDraws) := inferInstance
instance : Fintype ((w.Seeds × w.KeysDraws) × w.Oracles Φ) := .ofFinite _
abbrev SAdversary (w : World) (Φ : Type) := Prog (w.Seeded Φ) Seeded.Reply Bool
/-- The chance of an event on the guess, the phase's and the sender's draws and their last state. The drawn seeds of
phase keys are not read. The event gets the drawn batch seeds, which the game reads at points with no process alone. -/
def sPlay (seeds : Bool) (𝒜 : w.SAdversary Φ) (E : Bool → w.KeysDraws → KeysOpen.State w.Lb w.keys w.Dg → Prop) : ℝ :=
  chance (fun y : (w.Seeds × w.KeysDraws) × w.Oracles Φ => deepHost y.1.1.2 y.2 seeds y.1.2) ([], {})
    (Prod.fst <$> 𝒜.serve outerS (none, false)) fun a y σ => E a y.1.2 σ.2

/-! ## The simulator -/
/-- The processes of the party at the point i in the attempt a. -/
def atPoint (a : w.S) (i : Zp) : List w.Pr :=
  (univ.filter fun π => w.seed.attempt π = a ∧ w.seed.point π = i).toList
def outside (x : w.Call) : Prog w.Call Call.Reply x.Reply := call x
/-- If v is the phase seed of a process at this address that is exposed for tails, the process and its key's seed. The
call phaseSeed of that game gives the key's seed, and serves as the test of exposure. -/
def known (φ : w.Pr → Φ) (a : w.S) (i : Zp) (v : Φ) : Prog w.Call Call.Reply (Option (w.Pr × w.Ss)) :=
  List.findSome? id <$> ((atPoint a i).filter (φ · = v)).mapM fun π =>
    (fun o : Option w.Ss => o.map (π, ·)) <$> outside (.phaseSeed π)
/-- How the simulator with the phase seeds φ and the batch seeds X answers. It keeps the named run. -/
def drawnHost (φ : w.Pr → Φ) (X : w.Pr → w.Name → w.Bs) :
    (x : w.Seeded Φ) → Option w.Run → Prog w.Call Call.Reply (x.Reply × Option w.Run)
  | .play (.start r u), s => (fun b : Bool => (b, if b then some r else s)) <$> outside (.start r u)
  | .play x, s => (·, s) <$> outside x
  | .phase a i u, s => (fun l : List (Option Φ) => ((l.findSome? id).getD (T.1 (a, i, u)), s)) <$>
      (atPoint a i).mapM fun π => (fun o : Option (Option w.Gs) =>
        if o = some (some u) then some (φ π) else none) <$> outside (.seed (.processSeed π))
  | .key a i v, s => (fun o => ((o.map (·.2)).getD (T.2 (a, i, v)).1, s)) <$> known φ a i v
  | .batch .., none => pure (none, none)
  | .batch a i v n, some r => known φ a i v >>= fun
      | none => pure (some ((T.2 (a, i, v)).2 n), some r)
      | some o => if ownAt r i = some o.1 then
          (fun b : Option (Option w.Bs) => (b.join, some r)) <$> outside (.look (.peek (.seed n i))) else
          pure (some (X o.1 n), some r)
  | .seedOf π, s => (fun o : Option w.Ss => (o.map fun _ => φ π, s)) <$> outside (.phaseSeed π)
instance : Fintype ((w.Pr → Φ) × (w.Pr → w.Name → w.Bs) × w.Oracles Φ) := .ofFinite _
/-- The simulator draws phase seeds, batch seeds for processes that the run does not list, and tables for other
inputs. -/
def toDrawn (𝒜 : w.SAdversary Φ) : w.Adversary := do
  let t ← sample (unif ((w.Pr → Φ) × (w.Pr → w.Name → w.Bs) × w.Oracles Φ))
  Prod.fst <$> 𝒜.serve (drawnHost t.2.2 t.1 t.2.1) none

/-! ## The claims -/
variable (w Φ)
/-- The term for guesses in q calls, where a party has L processes in one attempt at most. Its part for long-term
secrets is slack, since this step reads none. -/
def guesses (L q : ℕ) : ℝ :=
  Session.Real.guess w.P w.Pr w.Gs w.Lg L q + (q + Fintype.card w.Pr) * L / Fintype.card Φ
/-- Each event that does not read the batch seeds keeps its chance up to this term, and a false root is such an event.
The simulator makes L + 1 calls at most for one, and passes on the calls that o marks one for one. Both premises are
parts of Ok. -/
def SeededClaim : Prop :=
  (∀ e sd (σ : KeysOpen.State w.Lb w.keys w.Dg),
    KeysOpen.FalseKeys w.kem (reseed e sd).1 σ ↔ KeysOpen.FalseKeys w.kem e.1 σ) ∧
  ∀ L, Session.Real.Restarts w.seed L → w.keys.keys.limit = w.f → ∀ 𝒜 : w.SAdversary Φ,
  (∀ q, 𝒜.Calls (fun _ => true) q → (toDrawn 𝒜).Calls (fun _ => true) ((L + 1) * q) ∧
    ∀ seeds E, (∀ b e sd σ, E b (reseed e sd) σ ↔ E b e σ) →
      |sPlay seeds 𝒜 E - play seeds (toDrawn 𝒜) fun b e σ => E b e σ.2| ≤ guesses w Φ L q) ∧
  ∀ (o : w.Call → Bool) n, (∀ π, o (.phaseSeed π) = false ∧ o (.seed (.processSeed π)) = false) →
    (∀ n i, o (.look (.peek (.seed n i))) = false) → 𝒜.Calls (fun | .play x => o x | _ => false) n →
      (toDrawn 𝒜).Calls o n
/-- The bounds of Seed.EpochReal.World.Claim for the hashed game, read at (L + 1) q calls. -/
def SeededBounds : Prop := ∀ N B B' L ε η η' γ c, w.Ok N B B' L ε η η' γ → ∀ (𝒜 : w.SAdversary Φ) k,
  Tallied (fun | .play x => some x | _ => none) 𝒜 k →
    let k' := { k with q := (L + 1) * k.q }; let t := bounds c N γ (toDrawn 𝒜) B B' L η η' k'
    let g := guesses w Φ L k.q
    Tallied some (toDrawn 𝒜) k' ∧ |sPlay true 𝒜 (fun b e _ => b = e.2.2.1) - 1 / 2| ≤ t.message + g ∧
    |sPlay true 𝒜 (fun b _ _ => b) - sPlay false 𝒜 fun b _ _ => b| ≤ t.seeds + 2 * g ∧
    sPlay true 𝒜 (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ) ≤ t.root + g
end Seed.EpochReal.World
