import Sylvanite.Spec.Lemmas.Math.Nizk.RomSoundDet
import Sylvanite.Spec.Lemmas.Math.Nizk.Decs
import Sylvanite.Spec.Math.Nizk.Natural
import Sylvanite.Spec.Math.Nizk.RomZkDefs
/-!
The straight-line extractor of the compiled proof in the random-oracle model, and what it reads from the log: the hash
values, the challenge streams, the committed leaves and the challenges of a proof.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]

abbrev NLog (St Msg Leaf D X : Type) := Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

/-- The hash values in a log. -/
def hashes (L : NLog St Msg Leaf D X) : HTab St Msg Leaf D := fun q => L.get (.inl q)
/-- The challenge streams in a log. -/
def streams (L : NLog St Msg Leaf D X) : XQ D → Option X := fun q => L.get (.inr q)

/-- The leaves under `rt` for which the log holds a preimage and a path. -/
noncomputable def committed (L : NLog St Msg Leaf D X) (logN : ℕ) (rt : D) : ℕ → Option Leaf :=
  committedIn (hashes L) logN rt

/-- The challenges of a proof, read from the log. -/
def loggedChallenges (L : NLog St Msg Leaf D X) (st : St) (π : Proof Msg Part D) : List X :=
  ((do
    let h₀ ← hashes L (.init st)
    let h₁ ← hashes L (.root h₀ π.rt)
    Iop.replay (m := Option) ⟨hashes L, streams L⟩ h₁ [] π.msgs).map Prod.snd).getD []

omit [DecidableEq (Q St Msg Leaf D)] in
theorem length_refs (q : HQ St Msg Leaf D) : q.refs.length ≤ 2 := by
  cases q <;> simp [HQ.refs]

theorem hashes_cons_self (L : NLog St Msg Leaf D X) (q) (d : D) :
    hashes (⟨.inl q, d⟩ :: L) q = some d := List.dlookup_cons_eq ..
theorem hashes_cons_ne (L : NLog St Msg Leaf D X) {q q'} (d : D) (h : q' ≠ q) :
    hashes (⟨.inl q, d⟩ :: L) q' = hashes L q' :=
  get_cons_ne L (q := .inl q) (q' := .inl q') d (by simpa using h)
theorem hashes_cons_inr (L : NLog St Msg Leaf D X) (q) (x : X) :
    hashes (⟨.inr q, x⟩ :: L) = hashes L :=
  funext fun q' => get_cons_ne L (q := .inr q) (q' := .inl q') x (by simp)
theorem streams_cons_self (L : NLog St Msg Leaf D X) (q) (x : X) :
    streams (⟨.inr q, x⟩ :: L) q = some x := List.dlookup_cons_eq ..
theorem streams_cons_ne (L : NLog St Msg Leaf D X) {q q'} (x : X) (h : q' ≠ q) :
    streams (⟨.inr q, x⟩ :: L) q' = streams L q' :=
  get_cons_ne L (q := .inr q) (q' := .inr q') x (by simpa using h)
theorem streams_cons_inl (L : NLog St Msg Leaf D X) (q) (d : D) :
    streams (⟨.inl q, d⟩ :: L) = streams L :=
  funext fun q' => get_cons_ne L (q := .inl q) (q' := .inr q') d (by simp)

/-! ### The extractor -/

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [DecidableEq D]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}

/-- The straight-line extractor: it reads the log, the statement and the proof. -/
noncomputable def extract (r : Rbr P Rel ε a) (L : NLog St Msg Leaf D X) (st : St)
    (π : Proof Msg Part D) : Wit :=
  r.ext st (committed L P.logN π.rt) π.msgs (loggedChallenges L st π)

end Sylvanite.Nizk
