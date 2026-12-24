import MoulinHelped.Proof.UniformRelay.Shape
import MoulinHelped.Proof.UniformRelay.Twin
namespace MoulinHelped.UniformRelay
open Shared.Games Moulin.Proof Common
theorem claims : Claims := ⟨twin, shapes_of twin, fun _ b o s => ⟨calls_verdict b o s, fun _ => Law.calls_map.2 (calls_verdict b o s)⟩⟩
end MoulinHelped.UniformRelay
