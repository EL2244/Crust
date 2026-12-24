import Wrapped.Proof.Gyre
import Nunatak.Proof.WrappedMask
import Nunatak.Proof.OneLaw.Count
import Nunatak.Proof.Hides
import Nunatak.Witness.Accept
/-! # An instance that signs

The preprocessing of Nunatak, the two-of-three signer (`Nunatak.prep`), meets the four premises at the real parameters. Its parts
are the programs of that signer's statement, its attempts can be accepted, and each accepted attempt gives a signature that
the stock verifier accepts. The draw of a hidden nonce piece with a given rounding is written as one conditioning; it splits
by coefficient, where it takes eight uniform draws on average. The lemma gives the bound on the signer's detached game. So the lemma has an instance that is not
degenerate. Gyre's preprocessing is a second one (`Wrapped.gyre_claim`). -/
noncomputable section
namespace Wrapped.Witness
open Classical Function Common
open LowerBounds.Exact (fixedHash law)

/-- The two-of-three signer's preprocessing meets the four premises. -/
theorem nunatak_meets : Nunatak.prep.Masks ∧ Nunatak.prep.Uniform ∧ Nunatak.prep.Fit ∧ Nunatak.prep.Rare :=
  ⟨Nunatak.prep_masks, Nunatak.prep_uniform Nunatak.uniformView,
    Nunatak.prep_fit (Nunatak.oneLaw_of_covers Nunatak.covers), Nunatak.prep_rare⟩

/-- Under every hash, matrix, short key, named values and message, its true attempt can give a signature, and every
signature that it gives is accepted by the stock verifier. -/
theorem nunatak_signs (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (k : Nunatak.prep.Kn) (g : Nunatak.prep.Pub)
    (x : Nunatak.prep.Arg) (m : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    let att := Nunatak.prep.real H a.2 s k g x (Gyre.Online.muOf H (.of a (image a.2 s)) m)
    (∃ y σ, (y, some σ) ∈ att.support) ∧
      ∀ y σ, (y, some σ) ∈ att.support → accepts (fixedHash H) 55 (.of a (image a.2 s)) m σ = pure True := by
  refine ⟨Nunatak.Witness.accepted H a.2 s k.1 k.2 g x _ h1 h2, fun y σ h => ?_⟩
  change (y, some σ) ∈ (law (Nunatak.attempt (fixedHash H) a.2 s k.1 k.2 g x _)).support at h
  rw [Nunatak.Witness.law_attempt, PMF.mem_support_bind_iff] at h
  obtain ⟨z, -, h⟩ := h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨p, -, h⟩ := h
  rw [PMF.mem_support_pure_iff] at h
  exact Gyre.Online.passOut_valid ⟨h1, h2⟩ (Nunatak.passOut_of_settle ⟨h1, h2⟩ (congrArg Prod.snd h).symm)

/-- The lemma at this instance: the bound on the two-of-three signer's detached game. -/
theorem nunatak_detached : Nunatak.MaskPhase :=
  Nunatak.maskPhase' (Nunatak.oneLaw_of_covers Nunatak.covers) Nunatak.uniformView

/-- In the preprocessing that shows all, what an accepted attempt opens holds its signature. -/
theorem full_shows (P : Prep) (H : Bytes → Out) (A : Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (x : P.Arg) (mu : Bytes)
    (y : P.full.View × Option P.full.Rel) (σ : Sig) (h : (y, some σ) ∈ (P.full.real H A s k g x mu).support) :
    ∃ r, y.2 = some (r, σ) := by
  obtain ⟨⟨⟨v, r⟩, o⟩, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨r, rfl⟩
end Wrapped.Witness
