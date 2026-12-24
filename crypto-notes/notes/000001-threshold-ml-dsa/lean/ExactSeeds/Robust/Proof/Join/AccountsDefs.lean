import ExactSeeds.Robust.Proof.Join.Plan
import ExactSeeds.Robust.Proof.AccountsLog
/-! Hands and points of accounts in the joined game, the host below the parties, and the parts of the hop on accounts. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting Veiling Lies veil)
open Shares (Rg)
open Engine (cells)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (H : Bytes → Out) (a : Rho × Mat) (s : Pair)
/-- The data of the game on points that the code of runs reads. -/
abbrev runs (fits : G.Fits) : Robust.Proof.Setup := ⟨H, Γ, G, noRule, 0, a, s, fits⟩

/-! ## The host below the parties -/

/-- The parties of batches with their oracles, and the table of the oracles of runs and accounts. -/
abbrev Low := ((J.extra.Mem × J.extra.Held) × (J.extra.beside J.E.oracle).σ) × Tab (Two (Engine.Hash.Ans (G := G)) (Setup.Hash.Ans (J := J)))
/-- The order of acts of batches on the honest parties. -/
abbrev batchFront := Extra.front (E := J.extra) J.X
  (fun z => call (R := Two (SeedEngine.Setting.Hash.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl z))
  (fun z => call (R := Two (SeedEngine.Setting.Hash.Ans J.E) fun _ => J.E.Dg) (.inr z))
  (Extra.parties J.X fun z => call (R := Two (SeedEngine.Setting.Hash.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl z)) False
def low : (x : J.Inner) → Low J → PMF (J.Told x × Low J)
  | .inl (.inl c), w => (under (J.extra.beside J.E.oracle).answer (batchFront J) c w.1).map fun r => (r.1, r.2, w.2)
  | .inl (.inr _), w => .pure ((w.1.1.2.table, w.1.1.2.marks), w)
  | .inr z, w => (ro J.laws z w.2).map fun r => (r.1, w.1, r.2)
def lowStart (t : J.E.Table × J.extra.Marks) : Low J :=
  (((.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩), fun _ => none, fun _ => none), fun _ => none)
variable {J}
/-- The streams of batches that honest parties read. -/
def Low.tables (w : Low J) : J.Tables := (w.1.1.2.table, w.1.1.2.marks)

/-! ## Hands and points -/

/-- The streams with the masks of accounts and the veils replaced. -/
def tab (μ : G.Streams) (w : G.accounts.Masks) (ω : G.accounts.veils.Table) : G.Streams := { μ with acct := w, veil := ω }
variable (μ : G.Streams) (st : J.State) (z : J.Tables)
/-- The streams of runs and accounts that honest parties read. -/
def mixed : G.Streams := μ.mix (st.known.elim μ (·.1))
/-- What holder l computes from descriptions, with the hidden masks of accounts w. -/
def holds (w : G.accounts.Masks) (l : G.H) : J.Hold := hold (st.key a s l) (z.1, z.2, mixed (tab μ w 0) st) l
/-- A statement, read through the books of its prover. -/
def pulled (books : List J.Book) (S : G.accounts.Statement) : J.accounts.Statement := fun c => pullClaim (unfold books) (S c)
/-- The hand of l for an account of j, with the known parts of the masks. -/
def hands (j : G.H) (g : G.Dg) (S : G.accounts.Statement) (l : G.H) : J.accounts.Hand :=
  fun c => (holds a s μ st z 0 l, Engine.masks j g S c (cells (mixed (tab μ 0 0) st) l c))
/-- The point of l on the known part of the veil. -/
def veiled (j : G.H) (sm : G.Dg) (l : G.H) : J.accounts.veils.Vals :=
  fun c => veil (G.ptsK c) ((G.slotsK c).a 0) j ((mixed (tab μ 0 0) st).veil j sm c) l
/-- The points of the form plus the known part of the veil, from the hidden masks. -/
def marks (y : J.Summary) (sm : G.Dg) : G.accounts.Masks → G.H → J.accounts.veils.Vals :=
  fun w l c => y.Δ c (holds a s μ st z w l, cells (mixed (tab μ w 0) st) l c) + veiled μ st y.j sm l c

/-- An account or an answer. -/
def Special : J.Calls → Prop
  | .inr (.account ..) | .inr (.answer ..) => True
  | _ => False
/-- A party has joined a batch only after the known streams were named. -/
def Fixed : Prop := ∀ i, (st.party i).books ≠ [] → st.known ≠ none
/-- The state with other notes on accounts. -/
def noted (j : G.H) (p : G.Dg → Option (Option G.accounts.Talk)) (d : G.Dg → Prop) : J.State :=
  st.put j { st.party j with notes := { (st.party j).notes with proved := p, signed := d } }

variable (J) in
/-- **Books.** An invariant of the parties beside the batches, under which memory equals description. -/
def Books : Prop := ∃ I : J.State → Low J → Prop, (∀ t, I (Setup.State.start J) (lowStart J t)) ∧
  (∀ hid x st w, I st w → ∀ r ∈ (lawWith (low J) (Setup.host H a s hid (reads μ) x st) w).support, I r.1.2 r.2 ∧
    (st.known ≠ none → r.1.2.known = st.known ∧ r.2.tables = w.tables ∧ r.2.1.1.2.known = w.1.1.2.known) ∧
    ((∀ t m k y, x ≠ .inr (.fix t m k y)) → r.2.1.1.2.known = w.1.1.2.known)) ∧
  (∀ st w j p d T, I st w → I (noted st j p d) (w.1, T)) ∧
  ∀ st w, I st w → Fixed st ∧ (st.known = none ↔ w.1.1.2.known = none) ∧ ∀ j ∉ G.corrupt, st.known ≠ none →
    st.store a s (reads μ) j = unfold (st.party j).books (hold (st.key a s j) (w.tables.1, w.tables.2, mixed μ st) j)
variable (J) in
/-- **Trails.** An invariant of the parties, under which each round in a trail holds the message and entry of its view on the present store. -/
def Trails (fits : G.Fits) : Prop := ∃ K : J.State → Prop, K (Setup.State.start J) ∧
  (∀ hid x st, ¬ Special x → K st → Fixed st → Leaves (fun r => K r.2 ∧ (Twice st → Twice r.2) ∧
    ∀ i, (r.2.party i).notes.proved = (st.party i).notes.proved ∧ (r.2.party i).notes.signed = (st.party i).notes.signed)
    (Setup.host H a s hid (reads μ) x st)) ∧
  (∀ st j p d, (K st → K (noted st j p d)) ∧ (Twice (noted st j p d) ↔ Twice st)) ∧
  ∀ st, K st → ¬ Twice st → ∀ i, ∀ y ∈ (st.party i).notes.trail, i ∉ G.corrupt ∧ st.known ≠ none ∧ (runs H a s fits).Grown y.u ∧
    Robust.Proof.Acc.Carries (X := runs H a s fits) i (st.store a s (reads μ) i) y
end ExactSeeds.Robust.Join.Proof.Acc
