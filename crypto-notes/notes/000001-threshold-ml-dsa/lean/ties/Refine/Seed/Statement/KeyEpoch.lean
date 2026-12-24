import Refine.Seed.Statement.BatchTop
import Seed.Statement.KeyLayout
import Seed.Statement.KeysSim

/-!
# The code's list of keys meets the premise of the epoch's theorems

The epoch's theorems (Seed.epoch_claim, Seed.epoch_real and those built on it) take a keys phase whose values, digits
and tails are indexed by view and place, and they ask that it is Keyish and meets Seed.KeysSim.Frame.Ok.
Seed.epoch_printed also asks that it is Laid on Seed.Phase.printed. The code numbers its values, digits and tails. This
file writes the numbering out and renumbers a game on the code's types: each map of its plan stays, and reads its
arguments under the other names. The claims say that the renumbered game is Laid on this layout, so its list is the
specification's and the solver and the cover of Refine.Seed.KeyForms are those of Seed.Statement.KeyLayout. They say
that the code reads keys from any list as this layout does, and that for each well-formed setup with a keyed view the
game of Refine.Seed.BatchTop gives a frame that meets these premises on the keys phase, with the code's checks, orders,
places of extraction and decoders. Refine.Seed.Witness.KeyWorld puts this frame into a world of the epoch.

What is not claimed. That a renumbered game plays as the game on the code's types is not proved, and no claim carries
the epoch's bounds to the code's rounds. The claims are on the forms that give the list, and not on what members decode.
The code's root of keys is a hash, so it has no map to leaves as Seed.epoch_late asks, and no claim binds a leaf to it.
The matrix is that of any function H.matrix, as in Refine.Seed.KeyForms.
-/

noncomputable section
namespace Refine.Seed.KeyEpoch

open Classical varve Refine.Seed.Batch
open _root_.Seed.Keys (rho)
open _root_.Seed.Phase (Kinds Core KeyV KeyCore KeyPoints KeyCols Keyed Keyish Laid keyForms printed printedSquares)
open _root_.Seed.Timelock (Kem)
open KeyForms (On Coded matrixOf)

/-- The numbers of the values of n views: first the 8,224 values of each view in turn, then the 44 digits of each. -/
def valueAt (n : ℕ) : KeyV (Fin n) ≃ Fin (n * 8268) := (Equiv.prodSumDistrib _ _ _).trans <|
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans <| finSumFinEquiv.trans (finCongr (by ring))
/-- A vector that is indexed by view and place, as one that is numbered view by view. -/
def flat {n k : ℕ} : (Fin n × Fin k → F) ≃ₗ[F] (Fin (n * k) → F) := LinearEquiv.funCongrLeft F F finProdFinEquiv.symm
def values {n : ℕ} : (KeyV (Fin n) → F) ≃ₗ[F] (Fin (n * 8268) → F) := LinearEquiv.funCongrLeft F F (valueAt n).symm
/-- Values and tails under the code's numbers. -/
def points {n : ℕ} : KeyPoints (Fin n) ≃ₗ[F] (Fin (n * 8268) → F) × (Fin (n * 205) → F) := values.prodCongr flat

variable {st : setup.Setup} {A : Kinds} {K Root C : Type}
/-- The game w with values, digits and tails indexed by view and place. -/
def renumber (w : On st A K Root) : KeyCore A K (Fin (keys st * 8268 + 36) → F) (KeyCols (keys st) st.f.val)
    (Batch.Places st) Root (Fin (keys st)) 36 st.f.val where
  base := { w.base with
    root := fun y ω => w.base.root y (flat ω)
    place := fun M v => w.base.place M (valueAt _ v)
    square := fun s => (w.base.square s).map (valueAt _).symm
    digit := fun l => (valueAt _).symm (w.base.digit (finProdFinEquiv l))
    lin := fun y ω => w.base.lin y (flat ω) ∘ₗ points.toLinearMap
    const := fun y ω => w.base.const y (flat ω)
    decDigits := fun x => (w.base.decDigits fun j => (x j).map flat).map fun W j => flat.symm (W j) }
  seed := w.seed
  kemSeed := w.kemSeed
  coins := w.coins
  limit := w.limit
  solve y ω o := points.symm (w.solve y (flat ω) o)
  cover y ω := values.symm.toLinearMap ∘ₗ w.cover y (flat ω) ∘ₗ flat.toLinearMap
/-- The keys phase of the epoch's games, with the parts m of ML-KEM. -/
abbrev frame (w : On st A K Root) (m : Kem C) : _root_.Seed.KeysSim.Frame A K (Fin (keys st * 8268 + 36) → F)
    (KeyCols (keys st) st.f.val) (Batch.Places st) Root (Fin (keys st)) 36 st.f.val C :=
  ⟨renumber w, printedSquares (keys st) st.f.val, m⟩

/-! ## The claims -/

/-- The numbers are those of the code. -/
def Numbers : Prop := ∀ n (u : Fin n), (∀ x, (valueAt n (u, .inl x)).val = 8224 * u.val + x.val) ∧
  (∀ l, (valueAt n (u, .inr l)).val = n * 8224 + (44 * u.val + l.val)) ∧
  ∀ k (g : Fin n × Fin k → F) x, KeyForms.chunk k (List.ofFn (flat g)) u.val x = g (u, x)
/-- A game on the code's layout, renumbered, is Laid on the layout of the specification and Keyish. On any values,
tails and squares, its list is that of the specification. -/
def Listed : Prop := ∀ H st (A : Kinds) (K Root C : Type) (w : On st A K Root) (m : Kem C), Coded H w →
  m.Ex = matrixOf H → Laid (printed (keys st) st.f.val) m (renumber w) ∧
    Keyish (printedSquares (keys st) st.f.val) m (renumber w) ∧ ∀ y ω t,
      (renumber w).base.lin y ω t + (renumber w).base.const y ω = keyForms (printed (keys st) st.f.val) m y ω t
/-- From any list o, the code reads a key exactly for the views that get one: FIPS 203's bytes of the vector that the
layout reads, and its offset. -/
def Read : Prop := ∀ (st : setup.Setup) y ω o (u : Fin (keys st)),
  let z := (printed (keys st) st.f.val).get y o u
  Batch.keyAt (st := st) y (flat ω) o u.val = if Keyed (printedSquares (keys st) st.f.val) y u then
    some (LockTop.ekBytes (rho fun l => ω (u, l), z.1), List.ofFn z.2) else none
/-- The premise of the phase's game carries over. -/
def Carried : Prop := ∀ H st (A : Kinds) (K Root C : Type) [Fintype K] (w : On st A K Root) (m : Kem C) N B η,
  Coded H w → m.Ex = matrixOf H → w.Ok N B η → w.limit = st.f.val → (frame w m).Ok N B η
/-- The premises Laid and Ok on the keys phase. -/
def Fits [Fintype K] (w : On st A K Root) (m : Kem C) : Prop := Laid (printed (keys st) st.f.val) m (frame w m).keys ∧
  (frame w m).Ok st.n.val (BatchTop.sets st) (1 / 3329 ^ 36)
open _root_.Seed.Phase.Real (Code fixedGame) in
/-- For each well-formed setup, the game that the code's rounds are tied to meets these premises, if it may expose f
parties, and so does this game on any fixed secrets. With a keyed view, the places and labels for the translation of
digests exist. -/
def Met : Prop := ∀ st (G : BatchTop.Given st) (C : Type) (m : Kem C), SetupOk st → G.limit = st.f.val →
  m.Ex = matrixOf G.base → Fits (BatchTop.frame G) m ∧
    (∀ x, Fits (fixedGame (BatchTop.kem G) x (BatchTop.frame G)) m) ∧
    (keys st ≠ 0 → Nonempty (Code (frame (BatchTop.frame G) m).keys Dig))

def Claim : Prop := Numbers ∧ Listed ∧ Read ∧ Carried ∧ Met

end Refine.Seed.KeyEpoch
