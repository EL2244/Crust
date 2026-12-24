import ExactSeeds.Robust.Proof.Sums
import RobustTools.Proof.FormsBase
/-! Stores, hands and points of the game on points, and what stays fixed as the game goes on. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)

variable (X : Setup)
abbrev Masks := X.G.accounts.Masks
abbrev Veils := X.G.accounts.veils.Table
variable {X} (μ : X.G.Streams) (m : X.Mem) (st : X.St)
/-- The streams `μ` with the masks of accounts `w` and the veils `ω`. -/
def tab (w : Masks X) (ω : Veils X) : X.G.Streams := { μ with acct := w, veil := ω }
/-- The store of holder `l`. -/
def held (l : X.G.H) : X.G.Store := store (wires (Shares.Wire.value X.A X.s st.values) m.named l) (μ.mix m.streams) l
/-- The points of `l` on the masks of accounts, with the hidden parts of `w`. -/
def cellsOf (w : Masks X) (l : X.G.H) (c : Rg) : X.G.Cell → X.G.K c := cells ((tab μ w 0).mix m.streams) l c
/-- The hand of `l` for an account of `j`, with the known parts of the masks. -/
def hands (j : X.G.H) (g : X.G.Dg) (S : X.G.accounts.Statement) (l : X.G.H) : X.G.accounts.Hand :=
  fun c => (held μ m st l, Engine.masks j g S c (cellsOf μ m 0 l c))
/-- The point of `l` on the known part of the veil. -/
def veiled (j : X.G.H) (sm : X.G.Dg) (l : X.G.H) : X.G.accounts.veils.Vals :=
  fun c => veil (X.G.ptsK c) ((X.G.slotsK c).a 0) j (((tab μ 0 0).mix m.streams).veil j sm c) l
/-- The points of `Δ` plus the known part of the veil, from the hidden masks. -/
def points (y : X.G.Summary) (sm : X.G.Dg) : Masks X → X.G.H → X.G.accounts.veils.Vals :=
  fun w l c => y.Δ c (held μ m st l, cellsOf μ m w l c) + veiled μ m y.j sm l c

/-- Two stores agree on all addresses that the memory has fixed. -/
def Match (h h' : X.G.Store) : Prop := (∀ c w, m.Out c w → h.wire c w = h'.wire c w) ∧
  (∀ x : X.G.Tag, m.shown x.1 → h.mask x = h'.mask x ∧ ∀ i, h.blind (x, i) = h'.blind (x, i)) ∧ h.word = h'.word ∧ h.tally = h'.tally
/-- The summary reads fixed addresses only. -/
def Firm (y : X.G.Summary) : Prop := ∀ h h', Match m h h' → ∀ c v, y.Δ c (h, v) = y.Δ c (h', v)
/-- The view reads fixed addresses only. -/
def Pinned (u : X.G.Sight) : Prop := ∀ a < u.count, (∀ c w, Setup.Reads u a c w → m.Out c w) ∧ m.shown (u.seen a).tag.1
/-- What is fixed in `m` and `st` is the same in `m'` and `st'`. -/
structure Stays (m' : X.Mem) (st' : X.St) : Prop where
  known : m'.known ≠ none
  out : ∀ c w, m.Out c w → m'.Out c w ∧ Shares.Wire.value X.A X.s st'.values c w = Shares.Wire.value X.A X.s st.values c w ∧
    ∀ l, m'.named l c w = m.named l c w
  shown : ∀ x : X.G.Tag, m.shown x.1 → m'.shown x.1 ∧ m'.streams.mask x = m.streams.mask x ∧
    ∀ i, m'.streams.blind (x, i) = m.streams.blind (x, i)
  word : m'.streams.word = m.streams.word
  tally : m'.streams.tally = m.streams.tally
  acct : m'.streams.acct = m.streams.acct
  veil : m'.streams.veil = m.streams.veil
/-- The same, once the known streams are named. -/
def Kept (m' : X.Mem) (st' : X.St) : Prop := m.known ≠ none → Stays m st m' st'
/-- Two memories agree on streams, points and batches. -/
def Level (m' : X.Mem) : Prop := m'.known = m.known ∧ m'.named = m.named ∧ m'.reqs = m.reqs ∧ m'.offers = m.offers ∧
  m'.shown = m.shown ∧ m'.digest = m.digest ∧ m'.passed = m.passed
/-- The round holds the message and the entry that its view gives on the store `h` of `j`. -/
def Carries (j : X.G.H) (h : X.G.Store) (z : X.G.Said) : Prop := z.msg = z.u.message X.A X.t j h ∧
  ∀ e, z.entry = some e → ∀ x, z.u.check X.t = some x → e = z.u.entry X.A x j h
/-- An account or an answer. -/
def Special {Q₀ : Type} : (Q₀ ⊕ X.G.Hash) ⊕ X.G.Ask X.ρ → Prop
  | .inr (.account ..) | .inr (.answer ..) => True
  | _ => False
/-- The honest holders over an oracle, under the fixed hash. -/
abbrev holders {Q : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans) :=
  parties X.ρ X.cap oracle (fun y => pure (X.H y)) X.a X.s μ
/-- The rules on items and runs, under the fixed hash. -/
abbrev rulesOf (X : Setup) (Q : Type) (R : Q → Type) := memory (G := X.G) (Q := Q) (R := R) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s
end ExactSeeds.Robust.Proof.Acc
