import Freshet.Dealing.Statement.Lazy
import Freshet.Dealing.Statement.Claims
/-! # Runs of the lazy game with their traces, and the bad events

The adversary's moves with their replies, in order, and the bad events read at the end of a run of the lazy game:
`badR`, where the real run parts from the lazy one (`RealToLazy`), and `badL`, where the reduction `toViews` parts from the
lazy run (`LazyToViews`). -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The adversary's moves with their replies, in order. -/
abbrev Trace (G : Setting) := List ((x : Move G) × x.Reply)
/-- The card carries a vouch of its string by an honest party that made it. -/
def Ending.Vouched (e : Ending G) : Prop :=
  ∃ n, e.F.who n ∉ G.C ∧ (e.F.who n, G.str e.F.pk e.F.terms) ∈ e.s.vouched

/-! ## The bad event -/
/-- The index of the first move in the trace that meets `P`, or the trace's length. -/
def firstAt (tr : Trace G) (P : (x : Move G) → x.Reply → Prop) : ℕ :=
  (tr.findIdx? fun m => decide (P m.1 m.2)).getD tr.length
/-- The adversary called the oracle at `z` at move `j` of the trace. -/
def calledAt (tr : Trace G) (j : ℕ) (z : Point G) : Prop := ∃ m ∈ tr[j]?, m.1 = Move.call z
/-- The index of the submission of corrupt dealer `i` in session `κ`. -/
def submittedAt (tr : Trace G) (κ : Fin G.U) (i : Party G) : ℕ :=
  firstAt tr fun x y => match x with | .submit κ' i' _ => κ' = κ ∧ i' = i ∧ y = true | _ => False

/-! ## The lazy game with its trace, and its bad event -/
/-- The lazy game's host, with the trace. -/
def lHostT (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G × Trace G) :
    O G (x.Reply × LState G × Trace G) :=
  (fun r => (r.1, r.2, st.2 ++ [⟨x, r.1⟩])) <$> lHost a sk x st.1
/-- The end of a run of the lazy game: the ending, the trace and the last state with its own table. -/
structure LEndingT (G : Setting) extends Ending G where (trace : Trace G) (last : LState G)
def lPlayT (a : Rho × Mat) (𝒜 : Adversary G) : O G (LEndingT G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (lHostT a fun i => (k i).2) (.empty, [])
  pure ⟨⟨a, pub, r.1, ← passes a pub r.1, r.2.1.s⟩, r.2.2, r.2.1⟩
def lazyChanceT (𝒜 : Adversary G) (E : LEndingT G → Prop) : ℝ :=
  (lazy Point.law (E <$> (do lPlayT (← sample (unif (Rho × Mat))) 𝒜)) (fun _ => none) True).toReal
/-- False rows of a corrupt base dealer: a base dealer in `C` of a held deal whose row points at its honest echoers lie on
no polynomial of degree `f`. Honest dealers' rows are the lazy run's own draws, so only these can be false. -/
def Ending.FalseRowsC (e : Ending G) : Prop := ∃ κ l d, e.s.HoldsDeal κ l d ∧ ∃ b ∈ d.base, b ∈ G.C ∧ ∃ v k,
  ¬ ∃ p : Row G, ∀ j ∈ e.s.echoers κ d, (e.s.proc κ j).pt b v k = Locks.evalRow p (G.x j)
/-- **The bad event of the lazy game**, where the reduction `toViews` departs from it: false rows of a corrupt base dealer under a held deal; two
openings at one label whose commitments give one digest; and a late hit of the own table (`LState.lateHit`: a fresh
commitment value at a corrupt dealer's label that gives the digest which an honest party has already taken from that dealer for the lot). -/
def badL (e : LEndingT G) : Prop :=
  e.toEnding.FalseRowsC ∨
  -- two openings at one label with one digest
  (∃ (a : Label G) (op op' : Op) (d : Dig), op ≠ op' ∧ (e.last.own (.commit a op)).map Prod.fst = some d ∧
    (e.last.own (.commit a op')).map Prod.fst = some d) ∨
  e.last.lateHit = true

/-! ## The bad event of the real run, read in the lazy game -/
/-- The chance of a program on the end of a run of the lazy game, which may read the oracles and draw once more. -/
def lazyChanceTO (𝒜 : Adversary G) (E : LEndingT G → O G Prop) : ℝ :=
  (lazy Point.law ((do lPlayT (← sample (unif (Rho × Mat))) 𝒜) >>= E) (fun _ => none) True).toReal
/-- The values at the end of the run that `badR` reads: the hid points of every honest lot, seed and master, and the salt
of every link. -/
abbrev EndVals (G : Setting) :=
  (Fin G.U → Party G → Lot G → G.Bits × Op) × (Fin G.U → Party G → Lot G → Op) × (Fin G.U → Party G → Op) ×
    (Fin G.U → Party G → Party G → Fin 32 → Fin 256)
/-- `badR`'s reads at the end. -/
def endReads : O G (EndVals G) := do
  let ys ← each G.U fun κ => each G.N fun i => each G.Λ fun a => read (.draw (κ, i, a) 0)
  let σs ← each G.U fun κ => each G.N fun i => each G.Λ fun a => read (.list κ i 0 a)
  let ms ← each G.U fun κ => each G.N fun i =>
    if h : 0 < G.Λ then read (.list κ i 1 ⟨0, h⟩) else pure 0
  let sl ← each G.U fun κ => each G.N fun i => each G.N fun l => read (.salt κ i l)
  pure (ys, σs, ms, sl)
/-- The clauses of hidden values: a clash, or a read of a point named by a value that the lazy run never drew. -/
def hidBad (e : LEndingT G) (r : EndVals G) : Prop :=
  let st := e.last
  st.clash = true ∨
    (∃ κ i a, i ∉ G.C ∧ st.s.dealt κ i ∧ st.lots κ i a = none ∧ st.own (.commit (κ, i, a) (r.1 κ i a).2) ≠ none) ∨
    (∃ κ i a, i ∉ G.C ∧ st.s.dealt κ i ∧ st.seeds κ i a = none ∧ st.own (.draw (κ, i, a) (r.2.1 κ i a)) ≠ none) ∨
    (∃ κ i a, i ∉ G.C ∧ st.s.dealt κ i ∧ st.masters κ i = none ∧ st.own (.list κ i (r.2.2.1 κ i) a) ≠ none)
/-- The clause of links' salts. -/
def saltBad (e : LEndingT G) (r : EndVals G) : Prop :=
  ∃ κ i l j h m, i ∉ G.C ∧ l ∉ G.C ∧ e.last.s.dealt κ i ∧ calledAt e.trace j (.root κ i l (r.2.2.2 κ i l) h m)
/-- **The bad event of the real run, read in the lazy run** (`RealToLazy`). The real game reads every honest value at the
deal, and the lazy game reads each hidden value at its first use, from a point of the base oracle that nothing else reads
(`Lazy.hid`); the two runs part only where the adversary, or an honest step, read a point of the own table whose value
holds a hidden value before the lazy run drew it. At the end the values that the lazy run never drew are read from their
points as it would have read them, and the clauses ask:
* `clash`: a write of the lazy game met a point of the own table that was already read (a lot's commitment, a spare's
  `G_draw`, `G(master, a)`);
* the own table holds a commitment at an honest lot's opening, a `G_draw` at an honest seed, or a `G(master, a)` at an
  honest master, for a value that the lazy run never drew;
* a call of the root of a link between two honest parties at the link's salt, which the lazy run never reads. -/
def badR (e : LEndingT G) : O G Prop := (fun r => hidBad e r ∨ saltBad e r) <$> endReads

end Freshet.Dealing
