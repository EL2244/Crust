import Common.Dist
/-! # Rényi divergence of concurrent sessions

An adversary may interleave many sessions, each with coins of its own. If each real session is within a Rényi
divergence of its simulation against every strategy, then the divergences multiply over all interleavings. A chain of
hybrids would pay the power `1 - 1/a` once for each session, and this claim pays it once in all. It is the concurrent
composition theorem of differential privacy (Lyu, NeurIPS 2022), with replies that may be marked as lost. The hosts share no
state, so a proof first detaches the sessions from a common random oracle. The premise is on strategies of any length,
so each host caps its own calls. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

/-- The program with its calls and their answers listed, newest first. -/
def logged {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Prog Q R (α × List (Σ x, R x)) :=
  p.serve (fun x l => (fun r => (r, ⟨x, r⟩ :: l)) <$> call x) []
/-- The sum of `renyi` over the values in `S` alone. -/
def renyiOn {β : Type} (S : Set β) (a : ℝ) (p p' : PMF β) : ℝ≥0∞ := ∑' x, if x ∈ S then p x ^ a / p' x ^ (a - 1) else 0
/-- Independent hosts side by side. A call names its host, and moves that host's state alone. -/
def joint {ι : Type} {Q σ : ι → Type} {R : (i : ι) → Q i → Type} (h : (i : ι) → (x : Q i) → σ i → PMF (R i x × σ i))
    (x : Σ i, Q i) (s : (i : ι) → σ i) : PMF (R x.1 x.2 × ((i : ι) → σ i)) :=
  (fun r => (r.1, update s x.1 r.2)) <$> h x.1 x.2 (s x.1)
/-- The distribution of the transcript of `p` under one host. -/
def transcript {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (p : Prog Q R Unit) :
    PMF (List (Σ x, R x)) := (lawWith h (logged p) s).map (·.1.2)
/-- **Interleaving.** The first clause counts only runs whose replies are all good, so that a real session may be cut at
a rare event that its simulation never shows. The second clause is the case with no cut. -/
def Interleaved : Prop := ∀ (ι : Type) [Fintype ι] (Q σ σ' : ι → Type) (R : (i : ι) → Q i → Type)
  (h : (i : ι) → (x : Q i) → σ i → PMF (R i x × σ i)) (h' : (i : ι) → (x : Q i) → σ' i → PMF (R i x × σ' i))
  (s : (i : ι) → σ i) (s' : (i : ι) → σ' i) (a : ℝ) (r : ι → ℝ≥0∞) (α : Type)
  (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (X : Set α), 1 < a → (∀ i, r i ≠ ⊤) →
  (∀ good : (i : ι) → (x : Q i) → R i x → Prop,
    (∀ i u, NoDraw u → renyiOn {t | ∀ e ∈ t, good i e.1 e.2} a (transcript (h i) (s i) u) (transcript (h' i) (s' i) u) ≤ r i) →
    (lawWith (joint h) (logged p) s).toOuterMeasure {y | y.1.1 ∈ X ∧ ∀ e ∈ y.1.2, good e.1.1 e.1.2 e.2} ^ a ≤
      (∏ i, r i) * (lawWith (joint h') p s').toOuterMeasure {y | y.1 ∈ X} ^ (a - 1)) ∧
  ((∀ i u, NoDraw u → renyi a (transcript (h i) (s i) u) (transcript (h' i) (s' i) u) ≤ r i) →
    (lawWith (joint h) p s).toOuterMeasure {y | y.1 ∈ X} ^ a ≤
      (∏ i, r i) * (lawWith (joint h') p s').toOuterMeasure {y | y.1 ∈ X} ^ (a - 1))
end Common.Ladder
