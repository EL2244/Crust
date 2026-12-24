import Nunatak.Whole.Standard.Statement
import Nunatak.Whole.Signed.Late.Proof
import Nunatak.Proof.Widens
import Common.Ladder.Main
import Common.LowBits.Main
/-! # The step to the standard's public key -/
noncomputable section
namespace Nunatak.Whole.Standard
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Whole.Signed Nunatak.Whole.Signed.Late
open Nunatak.Whole.Late (atRun)
open Nunatak.Engine.Keygen.Signed (flat)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem same : Same := fun W D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
theorem signing_of (pu : Protocol.Unforgeable) (ps : Protocol.StrongUnforgeable) : Signing := by
  intro _ H E M strong c pre S N P u B hN hP
  have h := Common.LowBits.Main.forTypicalKeys H E Stock.key P pre S u (toStock _ P (toOnline _ c B)) fun _ hs => Stock.key_short hs
  have one {x a a' s m m' t f l : ℝ} (h : x ≤ a + s + m + t + f) (i : a ≤ a' + l) (e : m = m') : x ≤ a' + s + m' + t + f + l := by
    linarith
  have two {x a a' s m m' t c p f l : ℝ} (h : x ≤ a + s + m + t + c + p + f) (i : a ≤ a' + l) (e : m = m') :
      x ≤ a' + s + c + p + m' + t + f + l := by linarith
  cases strong
  · exact one (pu H E M c N P B hN hP) h.1 (by congr!)
  · exact two (ps H E M c N P B hN hP) h.2 (by congr!)
theorem unforgeable_of (r : Signed.Late.Realizes) (s : Signing) : Unforgeable := by
  intro _ H expandA G κ Γ _ F M e e' L L' C D nm Mac K ι c code dg strong pre S B J n₁ n d q m r' N P u b pl one hn hB hc hw hN hP W Fw prf A B'
  have rq (j) : (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A))).Requests N :=
    sim_requests (Wire.toLink_requests fun y => Whole.Late.atRun_calls c D nm Mac prf expandA flat H A j (stripped_batch c code dg B hN) y)
  refine (r H expandA G κ Γ F M e e' L L' C D nm Mac K ι c code dg strong B J n₁ n d q m r' b pl one hn hB hc hw).trans ?_
  exact add_le_add_left (add_le_add_left (add_le_add_left (sum_le_sum fun j _ =>
    add_le_add_left (s H expandA M strong (corrupt c) pre S N P u _ (rq j) hP) _) _) _) _
end Nunatak.Whole.Standard
