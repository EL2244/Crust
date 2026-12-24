import Refine.MoulinMajorityFull.Proof.AbsTables
open Common
namespace Refine.MoulinMajorityFull
open Shared.Games
theorem label_ne_of_order {a b : Bytes} (h : orderNo a < orderNo b) : a ≠ b := fun e => by simp [e] at h
end Refine.MoulinMajorityFull
