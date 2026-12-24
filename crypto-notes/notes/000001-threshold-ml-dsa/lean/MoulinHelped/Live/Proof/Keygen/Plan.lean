import MoulinHelped.Live.Proof.Done
/-! # Liveness of helped Moulin: how often key generation fails

A run of key generation beside corrupt parties that follow the protocol can end by chance before its commit, or commit
with a key that fails the public tests, or with a wide mask that wraps. The proved chance that a key passes is 1/13 a
run, from second moments; the computed chance is 0.96. -/
open MoulinMajority
open Moulin.Proof
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def KeyFine (g : Oracles) (tot : OutputShares) : Prop := let A := g (.a (rhoOf fun l => (tot .seedCoin l).1))
  (tot .testBits 0).1 = 1 ∧ (tot .testBits 1).1 = 1 ∧ (∀ c < 1536, (publicVectorShares A tot c).1.val < 2 ^ 20 * q) ∧
    ∀ k < 1280, |(tot .key k).1.valMinAbs| ≤ 4
def Spoilt (g : Oracles) (ρ no : ℕ) (s : State G) : Prop := ∃ o : Party G → OutputShares,
  (∀ j ∈ G.members ρ \ G.corrupt, ∃ a ∈ s.runs, a.party = j ∧ a.own = (no, o j) ∧ a.transcript.task = .keygen ρ) ∧ ¬ KeyFine g (secretOf (G.members ρ) (G.f ρ) o)
def ManySpoilt (g : Oracles) (ρ n : ℕ) (s : State G) : Prop := ∃ N : Finset ℕ, n ≤ #N ∧ ∀ no ∈ N, Spoilt g ρ no s
def WideOk (v : Vals) : Prop := ∃ W : ℕ → ℤ, ∀ k < 1301, |W k| ≤ 8 * 10 ^ 12 ∧ v k = (W k : Twin)
def Wraps (ρ no : ℕ) (s : State G) : Prop := ∃ o : Party G → OutputShares,
  (∀ j ∈ G.members ρ \ G.corrupt, ∃ a ∈ s.runs, a.party = j ∧ a.own = (no, o j) ∧ a.transcript.task = .keygen ρ) ∧ ¬ WideOk (∑ j ∈ G.members ρ \ G.corrupt, o j .wideMask)
def ManyWrap (ρ n : ℕ) (s : State G) : Prop := ∃ N : Finset ℕ, n ≤ #N ∧ ∀ no ∈ N, Wraps ρ no s
def opensKey : Move G → Bool | .start j t => decide (t.IsLeader j ∧ t.cap.1 = 0) | _ => false
def WrapRare (ε : ℝ≥0∞) : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Move G) Move.Reply α) ρ (n v r : ℕ), G.Ok → 1 ≤ v → Law.Calls opensKey A r →
  worth Task.plan (strict G g) (fun _ s => if s.2 = false ∧ ManyWrap ρ n s.1 then 1 else 0) A (GameState.init.2, false) ≤
    (1 + (v - 1 : ℕ) * ε) ^ r / v ^ n
def KeyLaw : Prop := ∀ (cls : Moulin.Proof.Class) (A : Mat),
  (mean keyLaw fun s => mean (unif Moulin.Proof.Quotient) fun qm => if Lives (bits cls.row s) (opened A s qm) then 0 else 1) ≤ 12 / 13
def SpoiltRare : Prop := ∀ (G : Setup) (α : Type) g (A : Prog (Move G) Move.Reply α) ρ (n l r : ℕ), G.Ok → (G.members ρ).Nonempty → 1 ≤ l →
  Law.Calls opensKey A r →
  worth Task.plan (midMode g) (fun _ s => if s.2 = false ∧ ManySpoilt g ρ n s.1 then 1 else 0) A (GameState.init.2, false) ≤
    ((1 + 12 * l) / 13) ^ r / l ^ n
def served (D : Driver G) : (x : Move G ⊕ CoordRuns G × View G) → FaithfulState G → Prog (Move G) Move.Reply (Two Move.Reply (fun _ => CorruptReply G) x × FaithfulState G)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => s.answer D x.2
def EarlyEnds (ε : ℝ≥0∞) : Prop := ∀ (G : Setup) g (D : Driver G) i z (s₀ : FaithfulState G), G.Ok → i ∈ G.members D.committee →
  MoulinHelped.Reached g z → s₀.phase = .early i → s₀.t = .keygen D.committee → s₀.views = none →
  let t : Task G := .keygen D.committee
  Hop.val (step Task.plan (strict G g)) (fun y _ => if y.1.1.isLeft ∧ y.1.2.missed ⊆ G.corrupt then 1 else 0)
    ((coordBeforeCommit t ⟨0, 0, 0, 0, 0⟩ (t.plan.party t i) {} {} 0 {}).serve (served D) s₀) z ≤ ε
/-- The chance that all runs fail, for each count k of early ends and k' of wraps, and all weights l, u and v. -/
def KeyBound (ε ε' : ℝ) : Prop := ∀ (G : Setup) (D : Driver G) (n k k' l u v : ℕ), G.Ok → Room G D.committee D.runs n → (G.members D.committee).Nonempty →
  1 ≤ l → 1 ≤ u → 1 ≤ v → KeyEnds D n (checkError G + (1 + (u - 1) * ε) ^ D.runs / u ^ (k + 1) + (1 + (v - 1) * ε') ^ D.runs / v ^ (k' + 1) +
    samplerFactor G * (((1 + 12 * l) / 13) ^ D.runs / l ^ (D.runs - k - k')))
/-- With 2,048 runs, all fail with chance at most the error of the check plus (2 + the samplers' factor) 2^-90. -/
def KeyFigure : Prop := ∀ (G : Setup) (D : Driver G) n, G.Ok → Room G D.committee D.runs n → (G.members D.committee).Nonempty → D.runs = 2048 →
  KeyEnds D n (checkError G + (2 + samplerFactor G) / 2 ^ 90)
end MoulinHelped.Live
