import Common.Dist
/-! # Forced draws: refusals that are not reviewed

Proposition U3 of `proofs/rime-forced.md`. A session has `T` members and `K` due attempts (`K'` there). On each attempt
each member has a *true* flag and a *sent* flag. A *pass* is an attempt on which all true flags are 1, and it is *blocked* if
some member sends 0. A member that sent 0 has a proof of its refusal exactly if its true flag is 0.

* `KnownCheaters` is part (a), and `HiddenCheaters` is part (b). Each names the cheaters' strategy, which does not read the judge.
* `OneRefuserEach` is part (c), and `Figures` holds the figures for row A beside eight cheaters.

**Model.** One ideal session: proofs are ideal, and true flags are independent coins of bias `p`. The cheaters see the honest
flags before they send theirs, and the judge does not see the order of arrival. Blind cheaters cannot block each pass and lie
at passes only. If eight of them block each pass on row A, they lie whenever their own true flags are all 1, so given one pass among 73 attempts a review of all
refusers in one attempt names with over 0.10, against the bound 0.014 of part (b).
The judge reads all sent flags. All else that it reads is independent of the flags, and in part (b) of the set of cheaters,
so it counts among its coins. It asks for proofs one after another, and each question may read the earlier answers. It names
nobody before a proof fails, so the first failure counts as a name.

**Scales.** Part (a) counts all sessions, also those with no pass, where nobody lies. On row A a session holds a pass with
chance 0.41, so `n p^f` says nothing there for `f ≤ 3`, or for `n ≥ 5` at `f = 8`. The claim also gives this cap and a finer bound.
The finer bound lies over the cap as well for `n ≥ 2` at `f ≤ 3` and for `n ≥ 5` at `f = 8`. Given a pass, divide by 0.41: one
review names with 0.24 beside eight. Part (b) is given exactly one pass.

**Left out.** In part (b), sessions with more passes and judges with records of earlier sessions, and the count of `W/α` blocked passes, which section 4 of that
file proves from part (b). Real flags, and real proofs with their tolerances. False flags 1, judges that count flags, and names
for other reasons. -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset Common
open scoped ENNReal

variable {T K : ℕ} {α : Type}

/-- The flags of one attempt. -/
abbrev Flags (T : ℕ) : Type := Fin T → Bool

/-- The members whose flag is 0. -/
def refusers (v : Flags T) : Finset (Fin T) := {l | v l = false}

/-- One attempt: the true flags and the sent flags. -/
structure Attempt (T : ℕ) where
  truth : Flags T
  sent : Flags T

/-- All true flags are 1. -/
def Attempt.Pass (a : Attempt T) : Prop := refusers a.truth = ∅

/-- The cheaters `C` lie at passes only, and they block each pass. Honest members send their true flags. -/
def Attempt.Blocked (C : Finset (Fin T)) (a : Attempt T) : Prop :=
  if a.Pass then (refusers a.sent).Nonempty ∧ refusers a.sent ⊆ C else a.sent = a.truth

/-- A coin that gives 1 with chance `p`, for `p ≤ 1`. -/
def coin (p : ℝ≥0∞) : PMF Bool := .ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by simp)

/-- Independent coins of bias `p`. -/
def flags (T : ℕ) (p : ℝ≥0∞) : PMF (Flags T) := each T fun _ => coin p

/-- An attempt on which the cheaters send true flags, but at a pass, where the sent flags are drawn from `lie`. -/
def attempt (p : ℝ≥0∞) (lie : PMF (Flags T)) : PMF (Attempt T) := do
  let v ← flags T p
  if refusers v = ∅ then (⟨v, ·⟩) <$> lie else pure ⟨v, v⟩

/-- The judge asks member `l` for the proof of its refusal in attempt `j`, and learns whether it holds. A question
on a member that sent 1 gets the answer yes. -/
abbrev Judge (K T : ℕ) (α : Type) : Type 1 := Prog (Fin K × Fin T) (fun _ => Bool) α

/-- The questions of the judge touch at most `n` attempts on each path, with those in `s`. -/
def Within (n : ℕ) : Judge K T α → Finset (Fin K) → Prop
  | .ret _, s => #s ≤ n
  | .draw _ k, s => ∀ b, Within n (k b) s
  | .ask x k, s => ∀ r, Within n (k r) (insert x.1 s)

/-- The refusal of `l` in this attempt is false, so its proof fails. -/
def Attempt.Lies (a : Attempt T) (l : Fin T) : Prop := a.sent l = false ∧ a.truth l = true

/-- The chance that the judge asks for a proof that fails. -/
def caught (s : Fin K → Attempt T) : Judge K T α → ℝ≥0∞
  | .ret _ => 0
  | .draw p k => mean p fun b => caught s (k b)
  | .ask x k => if (s x.1).Lies x.2 then 1 else caught s (k true)

/-- The same for a judge that first reads all sent flags. -/
def named (judge : (Fin K → Flags T) → Judge K T α) (s : Fin K → Attempt T) : ℝ≥0∞ := caught s (judge fun j => (s j).sent)

/-- The lie of part (a): coins of the cheaters given that not all are 1, beside the honest flags 1. -/
def lieKnown (p : ℝ≥0∞) (C : Finset (Fin T)) : PMF (Flags T) :=
  given (flags T p) fun v => (refusers v).Nonempty ∧ refusers v ⊆ C

/-- **Part (a).** The set `C` of `f` cheaters is fixed first, so the judge may know it. The bound of proofs/rime-forced.md is `n p^f`. The finer one
takes the mean of `min n m` for `n`, where `m` counts the attempts on which all honest members flag. The cap is the chance of a pass. -/
def KnownCheaters : Prop := ∀ (T K n f : ℕ) (p : ℝ≥0∞), 0 < p → p < 1 → 1 ≤ f → ∀ C : Finset (Fin T), #C = f →
  (∀ a ∈ (attempt p (lieKnown p C)).support, a.Blocked C) ∧
  ∀ (α : Type) (judge : (Fin K → Flags T) → Judge K T α), (∀ v, Within n (judge v) ∅) →
    let session := each K fun _ => attempt p (lieKnown p C)
    mean session (named judge) ≤ n * p ^ f ∧
    mean session (named judge) ≤ mean session (fun s => (min n #{j | refusers (s j).sent ⊆ C} : ℕ)) * p ^ f ∧
    mean session (named judge) ≤ 1 - (1 - p ^ T) ^ K

/-- A uniform subset of `A` with `k` members. -/
def subset (A : Finset (Fin T)) (k : ℕ) : PMF (Finset (Fin T)) := given (unif _) fun R => R ⊆ A ∧ #R = k

/-- The lie of part (b): a size from the honest sizes cut at `f`, and a uniform subset of the cheaters of this size refuses. -/
def lieHidden (p : ℝ≥0∞) (f : ℕ) (C : Finset (Fin T)) : PMF (Flags T) := do
  let v ← given (flags T p) fun v => #(refusers v) ∈ Icc 1 f
  let R ← subset C #(refusers v)
  pure fun l => decide (l ∉ R)

/-- A session beside a uniform set of `f` cheaters, given that exactly one attempt is a pass. -/
def onePass (T K f : ℕ) (p : ℝ≥0∞) : PMF (Finset (Fin T) × (Fin K → Attempt T)) :=
  given (do
    let C ← subset univ f
    let s ← each K fun _ => attempt p (lieHidden p f C)
    pure (C, s)) fun x => ∃! j, (x.2 j).Pass

/-- The chance that an honest attempt with a refuser has at most `f` of them. -/
def W (T f : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (given (flags T p) fun v => (refusers v).Nonempty).toOuterMeasure {v | #(refusers v) ≤ f}

/-- **Part (b).** The judge reads the sent flags and not the set of cheaters. -/
def HiddenCheaters : Prop := ∀ (T K n f : ℕ) (p : ℝ≥0∞), 0 < p → p < 1 → 1 ≤ f → f ≤ T → 1 ≤ K →
  (∀ x ∈ (onePass T K f p).support, #x.1 = f ∧ (∃! j, (x.2 j).Pass) ∧ ∀ j, (x.2 j).Blocked x.1) ∧
  ∀ (α : Type) (judge : (Fin K → Flags T) → Judge K T α), (∀ v, Within n (judge v) ∅) →
    mean (onePass T K f p) (fun x => named judge x.2) ≤ n / (K * W T f p)

/-- The judge that asks the listed questions in turn. -/
def asks : List (Fin K × Fin T) → Judge K T Unit
  | [] => .ret ()
  | x :: xs => .ask x fun _ => asks xs

/-- **Part (c).** Honest members send their true flags, and at most `f` cheaters send what they like. Only cheaters have a proof
that fails. Let a list hold one refuser of each attempt with at most `f` refusers. If some pass is blocked, a proof on this
list fails. Here the ideal proof serves the judge: a real proof also passes for a false refusal inside its tolerance. -/
def OneRefuserEach : Prop := ∀ (T K f : ℕ) (C : Finset (Fin T)), #C ≤ f → ∀ s : Fin K → Attempt T,
  (∀ j, ∀ l ∉ C, (s j).sent l = (s j).truth l) → (∀ j l, (s j).Lies l → l ∈ C) ∧
  ∀ xs : List (Fin K × Fin T), (∀ j, #(refusers (s j).sent) ∈ Icc 1 f → ∃ l ∈ refusers (s j).sent, (j, l) ∈ xs) →
    (∃ j, (s j).Pass ∧ (refusers (s j).sent).Nonempty) → caught s (asks xs) = 1

/-- The bias `1/M` of row A, a row for 17 of 25 on the verifier of ML-DSA-87. -/
def pA : ℝ≥0∞ := 1024 / 1370

/-- **Figures** for row A beside eight cheaters. The value `K' = 73.5` of proofs/rime-forced.md is a mean and no value of `K`: it is 78 attempts times the
share 0.94237 of live and admitted ones, which is an input from the model of prices. First `W`, so that `K W` is 72.0 at `K = 73`,
and `K' W = 72.5`. Then the mean 5.4 of the count `m` of part (a), and its cap at `K = 73`. -/
def Figures : Prop := (W 17 8 pA).toReal ∈ Set.Icc 0.9866 0.9867 ∧ 78 * 0.94237 * (W 17 8 pA).toReal ∈ Set.Icc 72.5 72.55 ∧
  (∀ C : Finset (Fin 17), #C = 8 →
    78 * 0.94237 * ((attempt pA (lieKnown pA C)).toOuterMeasure {a | refusers a.sent ⊆ C}).toReal ∈ Set.Icc 5.35 5.4) ∧
  (1 - (1 - pA ^ 17) ^ 73).toReal ∈ Set.Icc 0.4 0.41

end RimeForced.Bounds
