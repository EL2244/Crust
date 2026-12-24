import Refine.Nunatak.Statement.JoinedSigned
import Refine.Nunatak.Proof.Game.Sim
/-! # The claim on one table -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Keygen.Signed (Scheme)
open Refine.Nunatak.Keygen (read64)
open Refine.Nunatak.Keygen.Bound (hashed)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (odds)

variable {B : Keygen.Hashes} {Γ : Scheme}
/-- Bytes hashed abroad and other bytes that an instance hashed have one digest. -/
def Clash (keys : Identity) (s : State B Γ) : Prop := ∃ x ∈ s.abroad, ∃ t ∈ s.w.runs, ∃ i, (t.note.digest i).isSome ∧
  x ≠ hashed B keys t.note i ∧ read64 (B.sha x) = read64 (B.sha (hashed B keys t.note i))
/-- On each table with no node as a point, the claim Carried holds with chances on that table. -/
def Tabled : Prop := Words64 → ∀ (_ : Keygen.Game.Coded) (B : Keygen.Hashes) (Γ : Scheme) [Nonempty Γ.Sig] (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (F : Prf B) (c : Party) (enc : Γ.PK → alloc.vec.Vec U8) (J : Set ℕ) (strong : Bool) (A : Adversary B Γ)
  (T : Keygen.Game.Tables B × Whole.Tables),
  Keygen.Game.Takes B → Keygen.Game.Expands B F → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → Keygen.Game.Points B T.1 →
  odds ((fun r => r.1 ∨ r.2.2.forged.isSome) <$> game C D T c enc J strong A) ≤
    (mean (world.env.law (pairsOf Γ c)) fun ks =>
      let pk (i : Party) := (ks i).1
      let keys := identity c pk enc (A pk).1
      if Keyed keys then odds (Bound.game C D T c keys J strong (stripped c keys ks (A pk).2)) else 0) +
    .ofReal (Γ.euf .closed (toEuf C D T c enc J strong (c + 1) A)) + .ofReal (Γ.euf .closed (toEuf C D T c enc J strong (c + 2) A)) +
    odds ((fun r => Clash r.2.1 r.2.2) <$> game C D T c enc J strong A)

end Refine.Nunatak.Joined.Signed
