import Refine.Nunatak.Proof.Joined.Count
import Refine.Nunatak.Proof.Keygen.Game.Mean
import Nunatak.Whole.Bytes.Proof.Top
/-! # The bound from key generation on -/
noncomputable section
namespace Refine.Nunatak.Joined
open Common _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Whole.Bytes (joint started_all)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)

theorem secure_of (a : Carried) (U : Nunatak.Whole.Bytes.Unforgeable) : Secure := by
  intro W h g B C D e e' K kg c A n d r m b o P R short makes hP
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := counted B c D.O.mac A n d r m b o makes
  have f : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have u := @U EarlyRule.specified H expandA field (kem B) gfField etaMac e e' padLen padLength (crateCode h) (Keygen.Game.code g)
    (padName B) (linkMac B) D.Fw (joint padLen K kg) c (toJoined c D.O.mac A) (Finset.range n) d r (2 * b) o (64 * m) P
    (Whole.budget m b o) Keygen.Game.field_large n₂ n₃ n₄ n₅ hP
  have s (strong) := @started_all EarlyRule.specified H expandA field (kem B) gfField etaMac e e' padLen padLength (crateCode h)
    (Keygen.Game.code g) (padName B) (linkMac B) D.Fw (joint padLen K kg) c strong (toJoined c D.O.mac A) n n₁
  have x₁ := a W h g B C D e e' K kg c false A R short
  have x₂ := a W h g B C D e e' K kg c true A R short
  rw [f] at u
  exact ⟨x₁.trans (add_le_add_left ((s false).trans u.1) _), x₂.trans (add_le_add_left ((s true).trans u.2) _)⟩

end Refine.Nunatak.Joined
