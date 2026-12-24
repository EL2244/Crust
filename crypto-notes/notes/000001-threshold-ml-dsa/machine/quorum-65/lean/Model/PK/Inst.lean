import Model.PK.Tier
import Model.LF.Inst
namespace E2E.Fig
open Skel
theorem tier62 : Tier a1025 (2 ^ 62) (153 / 100) (1 / 2 ^ 195) :=
  ⟨by decide +kernel, fun _ _ hn hq => ⟨3 / 2 / 2 ^ 196, by decide +kernel, C_le hn, δ_le hn hq⟩⟩
end E2E.Fig
