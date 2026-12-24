import Nunatak.Engine.Statement.Bound
import Nunatak.Engine.Proof.Bound.Run
/-! # The games of slips as means over one run of the engine

In a plain world each game of `Statement.Bound` is a mean over the public matrix, the key, the forger's first stage, and one
run of its second stage under the engine with random seeds and the engine's oracles drawn as read. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal

section Game
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M)

/-- The plain world. -/
abbrev Wp : World := .plain H expandA
/-- The state of one run: the engine's state, the hook's state, and the table of the engine's oracles. -/
abbrev RunSt (F : Field₂) (M : EtaMac) := (RState F M × RandState F M) × Tab (Call.Reply F M)
/-- The host of the plain world beside the engine's oracles. -/
def rhW : (y : (Wp H expandA).Q ⊕ Call F M) → Tab (Call.Reply F M) →
    PMF (Two (Wp H expandA).R (Call.Reply F M) y × Tab (Call.Reply F M)) := rh (ν F M)
theorem mean_plain_aside {α : Type} (q : Prog ((Wp H expandA).Q ⊕ Call F M) (Two (Wp H expandA).R (Call.Reply F M)) α)
    (φ : α → ℝ≥0∞) :
    mean ((Wp H expandA).env.law (aside (ν F M) q)) φ = mean (lawWith (rhW H expandA) q fun _ => none) fun r => φ r.1 :=
  mean_closed_aside (ν F M) q φ
theorem lawWith_via_plain {α Q' σ : Type} {R' : Q' → Type} (h : (x : Q') → σ → PMF (R' x × σ))
    (k : (y : (Wp H expandA).Q) → Prog Q' R' ((Wp H expandA).R y)) (p : (Wp H expandA).Prog α) (s : σ) :
    lawWith h (p.via k) s = (fixed (fun e => Empty.elim e) p).map (·, s) :=
  lawWith_via_empty h _ k p s
/-- The host of one run of the forger's second stage: the engine over the real hook with random seeds, with the engine's
oracles drawn as read. -/
def engHost (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) :
    (x : FAsk F M (Wp H expandA)) → RunSt F M → PMF (Two (Two (Wp H expandA).R (Call.Reply F M)) (RAsk.Reply F M) x × RunSt F M) :=
  under (rhW H expandA) (engine (Hook.random (Wp H expandA) c a s piece Fpr keys) a.2 c piece)
/-- The start of a run. -/
def runStart : RunSt F M := ((RState.init F M, RandState.init), fun _ => none)
/-- The pieces of the key in the real game, from the named ones. -/
def pieceOfNamed (s : Pair) (named : Party → ModPair) : Party → ModPair :=
  update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
/-- The mean of an event of the engine's last state over one run. -/
def inner (E : RState F M → Prop) (B : Forger F M (Wp H expandA)) (a : Rho × Mat) (s : Pair)
    (y : (Party → ModPair) × (Party → PairKey) × B.σ) : ℝ≥0∞ :=
  mean (lawWith (engHost H expandA c Fpr a s (pieceOfNamed c s y.1) y.2.1) (B.rest y.2.2) runStart)
    (fun r => ind (E r.2.1.1))
/-- The mean of an event of the engine's last state over the whole game. -/
def outer (E : RState F M → Prop) (B : Forger F M (Wp H expandA)) : ℝ≥0∞ :=
  mean (fixed (fun e => Empty.elim e) (Wp H expandA).matrix) fun a => mean Stock.key fun s =>
    mean (fixed (fun e => Empty.elim e) (B.first (a, image a.2 s))) fun y => inner H expandA c Fpr E B a s y

theorem pr_slipGame (B : Forger F M (Wp H expandA)) (k : SlipKind) :
    (Wp H expandA).Pr (slipGame (Wp H expandA) c Fpr B k) =
      (outer H expandA c Fpr (fun z => z.slips.head? = some k) B).toReal := by
  unfold World.Pr Env.Pr
  congr 1
  rw [← mean_ind_true]
  refine (mean_plain_aside H expandA _ ind).trans ?_
  rw [mean_lawWith_seq, lawWith_via_plain, mean_map]
  unfold outer
  congr 1; funext a
  rw [mean_lawWith_sample_seq]
  congr 1; funext s
  rw [mean_lawWith_seq, lawWith_via_plain, mean_map]
  congr 1; funext y
  obtain ⟨named, keys, x⟩ := y
  show mean (lawWith _ (Prog.serve _ _ _ >>= _) _) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve]
  unfold inner
  congr 1
  funext r
  rcases r with ⟨_, ⟨z, _⟩, _⟩
  simp [mean_lawWith_pure]

theorem pr_badGame (B : Forger F M (Wp H expandA)) (strong : Bool) :
    (Wp H expandA).Pr (badGame (Wp H expandA) c Fpr strong B) = (outer H expandA c Fpr Bad B).toReal := by
  unfold World.Pr Env.Pr
  congr 1
  rw [← mean_ind_true]
  refine (mean_plain_aside H expandA _ ind).trans ?_
  rw [mean_lawWith_seq, lawWith_via_plain, mean_map]
  unfold outer
  congr 1; funext a
  rw [mean_lawWith_sample_seq]
  congr 1; funext s
  rw [mean_lawWith_seq, lawWith_via_plain, mean_map]
  congr 1; funext y
  obtain ⟨named, keys, x⟩ := y
  show mean (lawWith _ (Prog.serve _ _ _ >>= _) _) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve]
  unfold inner
  congr 1
  funext r
  rcases r with ⟨_, ⟨z, _⟩, _⟩
  simp [mean_lawWith_pure]
end Game
end Nunatak.Engine.Bound
