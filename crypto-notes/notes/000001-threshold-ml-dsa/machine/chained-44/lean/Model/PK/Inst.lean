import Model.PK.Tier
import Model.LF.Inst
namespace E2E.Fig
open Skel
theorem tier62 : Tier a1025 (2 ^ 62) (27 / 20) (1 / 2 ^ 131) :=
  ⟨by decide +kernel, fun _ _ hn hq => ⟨3 / 2 / 2 ^ 132, by decide +kernel, C_le hn, δ_le hn hq⟩⟩
end E2E.Fig
