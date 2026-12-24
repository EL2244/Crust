import Glaze.Finer.Game.Refused.All.Proof
/-! # Glaze at ML-DSA-65 with cells of 11 bits on the engine and on real messages, when commands to reshare count for nothing: the theorem -/
namespace Glaze.Finer.Refused.All
theorem quiet : _root_.Glaze.Game.All.Refused.Quiet := _root_.Glaze.Game.All.Refused.Proof.quiet
theorem around : _root_.Glaze.Game.All.Refused.Around := _root_.Glaze.Game.All.Refused.Proof.around
theorem secure : _root_.Glaze.Game.All.Refused.Secure := _root_.Glaze.Game.All.Refused.Proof.secure
end Glaze.Finer.Refused.All
