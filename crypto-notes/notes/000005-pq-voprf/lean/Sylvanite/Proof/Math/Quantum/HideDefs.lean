import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Proof.Math.Oracle.Hidden
/-!
Games with a hidden table `ω` on which some points of the oracle depend. In the real game the
oracle holds these points from the start; in the ideal game a point appears once the revealed part
of `ω` determines it.
-/
open ENNReal
namespace Sylvanite.Quantum
open Hidden (fill show_ Cons)

/-- The hidden table has entries `N j`. Inputs of the oracle that may be hidden carry a key, and
each key has at most one hidden point. `Ok` holds of the revealed part at all times. -/
structure Hide {Q : Type} (R : Q → Type) {J : Type} (N : J → Type) where
  (K D : Type)
  [finK : Fintype K] [decK : DecidableEq K] [finD : Fintype D] [neD : Nonempty D]
  key : Q → Option K
  Ok : Hidden.Part N → Prop
  /-- The probability of guessing a hidden point, and of winning a bet. -/
  (p β : ℝ≥0∞)
attribute [instance] Hide.finK Hide.decK Hide.finD Hide.neD

namespace Hide
variable {Q : Type} {R : Q → Type} {J : Type} {N : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)] (G : Hide R N)

/-- `ρ` determines `e`. -/
def Known {γ : Type} (ρ : Hidden.Part N) (e : (∀ j, N j) → γ) : Prop :=
  ∀ ω ω', e (fill ρ ω) = e (fill ρ ω')

/-- Given `ρ`, the point takes no value with probability above `p`. -/
def Spread (ρ : Hidden.Part N) (pt : (∀ j, N j) → Q) : Prop :=
  ∀ q, Hidden.Valid ρ (fun ω => pt ω = q) G.p

/-- An entry of the oracle for key `k`, as a function of the hidden table. -/
structure Ent (k : G.K) where
  e : (∀ j, N j) → Σ q, R q
  key : ∀ ω, G.key (e ω).1 = some k
  dich : ∀ ρ, G.Ok ρ → Known ρ e ∨ G.Spread ρ fun ω => (e ω).1

/-- A point for key `k` whose answers are read in `D`. -/
structure Pt (k : G.K) where
  pt : (∀ j, N j) → Q
  eq : ∀ ω, R (pt ω) ≃ G.D
  key : ∀ ω, G.key (pt ω) = some k
  dich : ∀ ρ, G.Ok ρ → (∀ d, Known ρ fun ω => (⟨pt ω, (eq ω).symm d⟩ : Σ q, R q)) ∨ G.Spread ρ pt

def Pt.ent {G : Hide R N} {k : G.K} (x : G.Pt k) (d : G.D) : G.Ent k :=
  ⟨fun ω => ⟨x.pt ω, (x.eq ω).symm d⟩, x.key, fun ρ h => (x.dich ρ h).imp_left (· d)⟩

/-- The classical calls: read the oracle, reveal part of the table, read the oracle at a hidden
point of a new key, bet on the table. -/
inductive X
  | ask (q : Q)
  | reveal (A : Set J) (h : ∀ ρ ω, G.Ok ρ → G.Ok (show_ ρ ω A))
  | hide (k : G.K) (x : G.Pt k)
  | bet (φ : (∀ j, N j) → Prop)

abbrev XR : G.X → Type
  | .ask q => R q
  | .reveal .. => Hidden.Part N
  | .hide .. => G.D
  | .bet _ => Unit

structure St where
  ρ : Hidden.Part N
  ent : ∀ k, Option (G.Ent k)
  bets : List ((∀ j, N j) → Prop)

variable {G}
def ask (q : Q) : Comp G.X G.XR (R q) := Comp.ask (Q := G.X) (R := G.XR) (.ask q)

def St.put (s : G.St) {k : G.K} (e : G.Ent k) : G.St :=
  { s with ent := Function.update s.ent k (some e) }

open Classical in
/-- A bet counts if it is won with probability at most `β`. -/
noncomputable def St.bet (s : G.St) (φ : (∀ j, N j) → Prop) : G.St :=
  if Hidden.Valid s.ρ φ G.β then { s with bets := φ :: s.bets } else s

def St.won (s : G.St) (ω : ∀ j, N j) : Prop := ∃ φ ∈ s.bets, φ ω

/-- All the entries. -/
noncomputable def St.all (s : G.St) (ω : ∀ j, N j) : Log Q R :=
  Finset.univ.toList.filterMap fun k => (s.ent k).map (·.e ω)

open Classical in
/-- The entries that the revealed part determines. -/
noncomputable def St.shown (s : G.St) : Log Q R :=
  Finset.univ.toList.filterMap fun k => (s.ent k).bind fun e =>
    if Known s.ρ e.e then some (e.e (fill s.ρ (Classical.arbitrary _))) else none

/-- `q` is the point of an entry that is not yet determined. -/
def St.Pending (s : G.St) (ω : ∀ j, N j) (q : Q) : Prop :=
  ∃ k e, s.ent k = some e ∧ ¬ Known s.ρ e.e ∧ (e.e ω).1 = q

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- The real game: all reads, those at hidden points included, go to the one oracle. -/
noncomputable def real (ω : ∀ j, N j) : ∀ x : G.X, G.St → Comp (AP R) APR (G.XR x × G.St)
  | .ask q, s => (·, s) <$> askP q
  | .reveal A _, s => pure (show_ s.ρ ω A, { s with ρ := show_ s.ρ ω A })
  | .hide k x, s => if (s.ent k).isSome then pure (Classical.arbitrary _, s) else
      (fun r => (x.eq ω r, s.put (x.ent (x.eq ω r)))) <$> askP (x.pt ω)
  | .bet φ, s => pure ((), s.bet φ)

/-- The law of the real game on the table `ω`. -/
noncomputable def play {α : Type} (c : Prog R M G.X G.XR α) (s : G.St) (L : Log Q R)
    (ω : ∀ j, N j) : PMF (α × G.St) :=
  (((den ask c).sim (real ω) s).run roP (s.all ω ++ L)).map Prod.fst

/-- A read with the table `T` in front. -/
noncomputable def readT (T : Log Q R) (q : Q) (L : Log Q R) : KProg (Bas R M) (R q × Log Q R) :=
  match T.get q with
  | some r => pure (r, L)
  | none => cread q L

/-- The real game on the compressed oracle. The log holds what the entries do not. -/
noncomputable def realK (ω : ∀ j, N j) : ∀ x : Op R M ⊕ G.X, G.St × Log Q R →
    KProg (Bas R M) (SumR OpR G.XR x × (G.St × Log Q R))
  | .inl (.act I), s => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, s)
  | .inl (.query q), s => (·, s) <$> apply (cquery (s.1.all ω ++ s.2) q)
  | .inr (.ask q), s => (fun o => (o.1, s.1, o.2)) <$> readT (s.1.all ω) q s.2
  | .inr (.reveal A _), s => pure (show_ s.1.ρ ω A, { s.1 with ρ := show_ s.1.ρ ω A }, s.2)
  | .inr (.hide k x), s => if (s.1.ent k).isSome then pure (Classical.arbitrary _, s) else
      (fun o => (x.eq ω o.1, s.1.put (x.ent (x.eq ω o.1)), s.2)) <$> cread (x.pt ω) s.2
  | .inr (.bet φ), s => pure ((), s.1.bet φ, s.2)

open Classical in
/-- The ideal game, which learns the table only through `rev`. -/
noncomputable def idealK (rev : Hidden.Part N → Set J → PMF (Hidden.Part N)) :
    ∀ x : Op R M ⊕ G.X, G.St × Log Q R → KProg (Bas R M) (SumR OpR G.XR x × (G.St × Log Q R))
  | .inl (.act I), s => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, s)
  | .inl (.query q), s => (·, s) <$> apply (cquery (s.1.shown ++ s.2) q)
  | .inr (.ask q), s => (fun o => (o.1, s.1, o.2)) <$> readT s.1.shown q s.2
  | .inr (.reveal A _), s => (fun ρ => (ρ, { s.1 with ρ := ρ }, s.2)) <$> Comp.coin (rev s.1.ρ A)
  | .inr (.hide k x), s => if (s.1.ent k).isSome then pure (Classical.arbitrary _, s) else
      (fun d => (d, s.1.put (x.ent d), s.2)) <$>
        if G.Spread s.1.ρ x.pt then Comp.coin (PMF.uniformOfFintype G.D) else
        let ω := fill s.1.ρ (Classical.arbitrary _)
        (fun o => x.eq ω o.1) <$> cread (x.pt ω) s.2
  | .inr (.bet φ), s => pure ((), s.1.bet φ, s.2)

/-- Revealing from a table drawn in advance. -/
noncomputable def eager (ω : ∀ j, N j) (ρ : Hidden.Part N) (A : Set J) : PMF (Hidden.Part N) :=
  PMF.pure (show_ ρ ω A)
/-- Drawing entries when they are revealed. -/
noncomputable def lazy (ρ : Hidden.Part N) (A : Set J) : PMF (Hidden.Part N) :=
  (PMF.uniformOfFintype (∀ j, N j)).map fun ω => show_ ρ (fill ρ ω) A

variable (G)
/-- Reads of the oracle at an input with a key. -/
def wAsk : G.X → ℕ | .ask q => if (G.key q).isSome then 1 else 0 | _ => 0
def wHide : G.X → ℕ | .hide .. => 1 | _ => 0
def wBet : G.X → ℕ | .bet _ => 1 | _ => 0

variable {G} in
open Classical in
/-- The weight of a call on the pending points. -/
noncomputable def pend (ω : ∀ j, N j) : Op R M ⊕ G.X → G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞
  | .inl (.query q), s, ψ => nsq (proj (fun b => ∃ c, q.at' b.1 = some c ∧ s.1.Pending ω c) ψ)
  | .inr (.ask q), s, ψ => if s.1.Pending ω q then nsq ψ else 0
  | _, _, _ => 0

variable {G} in
open Classical in
/-- The weight on databases that hold the point about to be hidden. -/
noncomputable def hit (ω : ∀ j, N j) : Op R M ⊕ G.X → G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞
  | .inr (.hide k x), s, ψ => if s.1.ent k = none ∧ G.Spread s.1.ρ x.pt then
      nsq (proj (fun b => view s.2 b.2 (x.pt ω) ≠ none) ψ) else 0
  | _, _, _ => 0

end Hide
end Sylvanite.Quantum
