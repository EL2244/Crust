import Adaptive.Records.Statement.Seeds
/-! # Seeds and coins read from one random oracle

Here each party reads the seeds of its keys and its coins from a random oracle at its link seed, as a specification has
it. If no other code reads that oracle, this game has the chance of the game of Statement/Seeds, whose oracle is written
in two parts. The second part lies at spare points (none) that a specification's oracle lacks. So the machine is given
these further queries, and the reductions and the simulator of later claims hold that oracle privately. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Quantum Tables Net
variable {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T}
namespace Link.Seeds
variable {D : L.Seeds}
/-- Code of the machine, outside the box. -/
def apart {β : Type} (p : Prog G RG β) : Under L β := p.via fun y => call (Sum.inl (Sum.inl y))
/-- The oracle at the string n. -/
def readAt (σ : N.St) (n : D.Λ) (x : L.Label) : Under L x.Val := D.value _ _ <$> apart (N.oracle (D.query (some n) x) σ)
def directHost : (x : D.Call) → D.State → Under L (x.Reply D × D.State)
  | .derive n x, s => (·, s) <$> readAt s.2.2.1.1 n x
  | .foreign e ek, s => (·, s) <$> if ek = s.2.2.2.pub.1 e then pure none else some <$> readAt s.2.2.1.1 (s.1 (L.hi e)) (.coin e ek)
  | x, s => host True x s
variable (D) in
def directGame (r : ℕ) : Layer L.Input (Call.Reply D) α Unit (Side.Reply L) Prop := { D.game True r with
  first := fun _ => do
    let y ← apart N.start; let vk ← call (Sum.inl (Sum.inr Scheme.Call.keys)); let seed ← sample (unif (Fin L.n → D.Λ))
    let sd ← all fun e => readAt y.2 (seed (L.lo e)) (.key e)
    let cn ← all fun e => readAt y.2 (seed (L.hi e)) (.coin e (L.gen (sd e)).1)
    let m := L.box.deal (fun e => (L.gen (sd e)).1) (sd, cn)
    pure ((y.1, m.pub, vk), seed, ∅, (y.2, fun _ => [], 0), m)
  host := directHost }
/-- **The game on real links, with seeds and coins from the oracle.** -/
def direct (E : Env G RG) (r : ℕ) (A : D.Foe) : ℝ := (L.Γ.beside L.n False E).Pr ((D.directGame r).run A.shadow ())
end Link.Seeds
open Link
/-- The machine's calls are those of G₀, under any environment, and those of a random oracle on W. The queries of the seeds
read the oracle at unequal points, with uniform values, and no other code reads it. -/
def Direct : Prop := ∀ (G₀ W I α K S T : Type) (R₀ : G₀ → Type) (V : W → Type) (N : Net (G₀ ⊕ W) (Two R₀ V) I α) [Fintype T] [Nonempty T]
  (L : Link N K S T) (D : L.Seeds) (E₀ : Env G₀ R₀) (ν : (w : W) → PMF (V w)) (pt : Option D.Λ → L.Label → W)
  (val : ∀ n x, V (pt n x) → x.Val) (r : ℕ) (A : D.Foe),
  Injective2 pt → (∀ n e, (ν _).map (val n (.key e)) = unif L.Sd) → (∀ n e ek, (ν _).map (val n (.coin e ek)) = unif L.Cn) →
  (∀ n x s, D.value n x <$> N.oracle (D.query n x) s = val n x <$> call (Sum.inr (pt n x))) →
  N.start.Calls Sum.isRight 0 → (∀ a s, (N.act a s).Calls Sum.isRight 0) → (∀ p q m s, (N.take p q m s).Calls Sum.isRight 0) →
  (∀ a s, (N.win a s).Calls Sum.isRight 0) → (∀ y s, (∀ n x, y ≠ D.query n x) → (N.oracle y s).Calls Sum.isRight 0) →
  (∀ i, Law.Calls (fun | .old (.pub (.ask y)) => decide (∃ n x, y = D.query n x) | _ => false) (A.shadow i) 0) →
  Seeds.direct (hosted E₀ (keeps ν) fun _ => none) r A = Seeds.real (hosted E₀ (keeps ν) fun _ => none) r A
/-- Both games answer a query by one call at most, with no draw and no change of state. Over random oracles the
environment of Direct answers from tables, as Seeded asks. The wrapper keeps the count of classical queries. -/
def Posed : Prop := (∀ (X W : Type) (Y : X → Type) (V : W → Type) (κ : (x : X) → PMF (Y x)) (ν : (w : W) → PMF (V w)) o,
    Tabled (hosted (Env.random κ) (keeps ν) fun _ => none) o) ∧
  ∀ (G I α K S T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] (L : Link N K S T) (D : L.Seeds),
    (∀ a : G → Bool, (∀ y s, Law.Plain a (N.oracle y s) 1) → ∀ h ∈ [Seeds.directHost (D := D), Seeds.host True, Seeds.host False],
      Law.Pointwise Seeds.queried (Sum.elim (Sum.elim a fun _ => false) fun _ => true) 1 h) ∧
    ∀ (A : D.Foe) q d m, A.Meets (· matches .old (.pub (.ask _)) | .derive .. | .foreign ..) (Law.Plain Seeds.queried · 1) q d m →
      (Seeds.wrap A).Meets (· matches .pub (.ask _)) (Law.Plain Link.queried · 1) q d m
end Adaptive.Records
