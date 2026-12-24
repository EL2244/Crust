import Freshet.Proof.Views.Touch
import Freshet.Statement.Claims
/-! # Two locks: the game as a host with a flag for the bad event

The game with the early reads (`step1`), run under random oracles, is one host on the views' state and the table of both
oracles (`hostJ1`). The host also keeps a flag, which it raises when the run does something that the reduction cannot
follow:
* a digest becomes full while its salt point is already in the table (someone called `G` there first);
* an honest notarize vote gets the digest that another honest notarize vote in its view gave to another block or
  under another table;
* the adversary calls `G` at the pad point of an honest finalize vote whose view has not opened;
* an honest party finalizes in a view that has not opened while its pad point is already in the table, or in any view
  while its pad point is the pending pad point of another vote;
* an honest party finalizes on a block whose digest another honest notarize vote in that view gave to another block;
* an honest party finalizes on a notarization whose polynomial is not the first lock's key of its digest.
The flag changes nothing in the run. The chance of a win is the same as in the game (`chance_eq`), and the chance of the
flag (`badMass`) is what the lock's hiding must bound. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The table of both oracles. -/
abbrev PTab (St : Setting) := Tab (Point.Ans (St := St))

/-- The digest of a block under party `i`'s table of the view's key, if the table of the oracle holds it. -/
def digOf (s : State St) (T : PTab St) (i : Fin St.N) (v : ℕ) (M : Bytes) : Option Dig :=
  match s.tabs i (v / St.L) with
  | some (tab, _) => T (.g (.digest (List.ofFn tab ++ M)))
  | none => none
/-- A view has opened on a block once `D` honest parties sent a finalize vote on it. -/
def Opened (s : State St) (v : ℕ) (M : Bytes) : Prop := St.D ≤ (finalizers s v M).card
/-- The pad point of party `i`'s finalize vote in view `v`. -/
def padPoint (s : State St) (T : PTab St) (i : Fin St.N) (v : ℕ) : Option (GIn St) :=
  match s.v3 i v, s.locks v with
  | some M, some P => (digOf s T i v M).map fun dig => .pad dig i (P 3 0 (St.x i))
  | _, _ => none
/-- A point of `G` is the pad point of an honest finalize vote whose view has not opened. -/
def Pending (s : State St) (T : PTab St) (z : GIn St) : Prop :=
  ∃ i v M, i ∉ St.C ∧ s.v3 i v = some M ∧ ¬ Opened s v M ∧ padPoint s T i v = some z
/-- The salt point of a digest in view `v`: the digest with the coefficients of the first lock's key. -/
def saltPoint (s : State St) (T : PTab St) (v : ℕ) (dig : Dig) : Option (GIn St) :=
  match s.locks v, T (.g (.mult dig)) with
  | some P, some α => some (.salt dig (keyPoly (firstLock P α)))
  | _, _ => none

/-- The bad event of one move, from the state and table before it and after it. -/
def badStep : (x : Move St) → State St → PTab St → State St → PTab St → Prop
  | .oracle z, s, T, _, _ => Pending s T z
  | .notarize i v M, s, T, s', T' => s.v1 i v = none ∧ ∃ dig c, s'.v1 i v = some (M, dig, c) ∧
      (((notarizers s' v dig).card = St.D ∧ ∃ z, saltPoint s' T' v dig = some z ∧ T (.g z) ≠ none) ∨
       (∃ j M' c', j ∉ St.C ∧ s.v1 j v = some (M', dig, c') ∧ (M' ≠ M ∨ s.tabs j (v / St.L) ≠ s.tabs i (v / St.L))))
  | .finalize i v M φ _ _, s, T, s', T' => s.v3 i v = none ∧ s'.v3 i v = some M ∧
      ((¬ Opened s v M ∧ ∃ z, padPoint s' T' i v = some z ∧ T (.g z) ≠ none) ∨
       (∃ z, padPoint s' T' i v = some z ∧ Pending s T z) ∨
       (∃ j M' dig c, j ∉ St.C ∧ s.v1 j v = some (M', dig, c) ∧ digOf s' T' i v M = some dig ∧
         (M' ≠ M ∨ s.tabs j (v / St.L) ≠ s.tabs i (v / St.L))) ∨
       (∃ dig z, digOf s' T' i v M = some dig ∧ saltPoint s' T' v dig = some z ∧ z ≠ .salt dig φ))
  | _, _, _, _, _ => False

/-- The state of the flagged host: the views' state, the table and the flag. -/
abbrev J1 (St : Setting) := State St × PTab St × Prop
variable (St)
/-- **The flagged host**: a move of `step1` under random oracles, and the flag raised by `badStep`. -/
def hostJ1 (a : Rho × Mat) (x : Move St) (j : J1 St) : PMF (x.Reply × J1 St) :=
  (lawWith (ro Point.law) (step1 St a x j.1) j.2.1).map fun r => (r.1.1, r.1.2, r.2, j.2.2 ∨ badStep x j.1 j.2.1 r.1.2 r.2)
/-- The first state: nothing dealt, an empty table, no flag. -/
def j1Start : J1 St := (.empty, fun _ => none, False)
variable {St}
/-- The chance that the last test passes from the end of a run: the finalization is valid, and the rule of consent
holds. -/
def finalMass (few : State St → Bytes → Prop) (a : Rho × Mat) (f : Forgery) (s : State St) (T : PTab St) : ℝ≥0∞ :=
  mean (lawWith (ro Point.law) (valid a s f) T) fun r => ind (r.1 ∧ few s f.M)
variable (St)
/-- The mass of the flag at the end of a run. -/
def badMass (𝒜 : Adversary St) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St)) fun r => ind r.2.2.2
variable {St}

theorem hostJ1_abs (a : Rho × Mat) (x : Move St) (j : J1 St) :
    (hostJ1 St a x j).map (fun r => (r.1, r.2.1, r.2.2.1)) = under (ro Point.law) (step1 St a) x (j.1, j.2.1) := by
  simp only [hostJ1, under, PMF.map_comp]; rfl

/-- **The flagged run gives the game's chance.** -/
theorem chance_eq (few : State St → Bytes → Prop) (𝒜 : Adversary St) :
    lazy Point.law (game St few 𝒜) (fun _ => none) True =
      mean (unif (Rho × Mat)) fun a => mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St)) fun r =>
        finalMass few a r.1 r.2.1 r.2.2.1 := by
  rw [← game1_eq, ← mean_ind_true, lazy_eq_lawWith, mean_map]
  show mean (lawWith (ro Point.law) (game1 St few 𝒜) (fun _ => none : PTab St)) (fun r => ind r.1) = _
  rw [game1, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_lawWith_seq, mean_lawWith_serve]
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  have e := lawWith_abs (h := hostJ1 St a) (h' := under (ro Point.law) (step1 St a)) (fun j => (j.1, j.2.1))
    (fun x j => hostJ1_abs a x j) (𝒜 a) (j1Start St)
  rw [show ((.empty : State St), (fun _ => none : PTab St)) = (fun j : J1 St => (j.1, j.2.1)) (j1Start St) from rfl, ← e,
    mean_map]
  rfl

/-- **The bound that the lock's hiding must give**: the flag is raised at most as often as the loss of the locks allows, for
the calls of `G` of the adversary, of honest votes and of the early reads. -/
def BadBound : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qG qV : ℕ), St.Valid →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  badMass St 𝒜 ≤ ENNReal.ofReal (lockLoss St (gCalls St qG qV))
end Freshet.Views
