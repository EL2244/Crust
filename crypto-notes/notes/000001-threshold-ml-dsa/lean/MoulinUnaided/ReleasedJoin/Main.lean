import MoulinUnaided.Proof.Released.Figure
import MoulinUnaided.Witness.ReleasedWire
import MoulinUnaided.Proof.Released.Earlier
import MoulinUnaided.Released.Main
import MoulinUnaided.Joined.Main
/-! # The theorems on late approval on real messages and on the lattice engine -/
namespace MoulinUnaided.ReleasedJoin.Main

theorem on_wire : Released.OnWire := Released.onWire_of Common.Channels.forgeries
theorem wire_counts : Released.WireCounted := Released.wireCounted
theorem wire_secure : Released.WireSecure := Released.wireSecure_of on_wire Released.Main.secure
theorem wire_figure : Released.WireFigure :=
  Released.wireFigure_of on_wire Released.Main.secure Moulin.IdealSigner.Released.base_positive
theorem step_exact : Released.StepExact := Released.stepExact Released.Main.exact
theorem wire_exact : Released.WireExact := Released.wireExact
theorem wire_stronger : Released.WireStronger := Released.wireStronger
theorem wire_forges : Controls.Wire.Late.Forges := Controls.Wire.Late.forges
theorem wire_delivers : Controls.Wire.Late.Delivers := Controls.Wire.Late.delivers
theorem wire_separates : Controls.Wire.Late.Separates := Controls.Wire.Late.separates
theorem translates : Joined.Late.Translates := Joined.Late.translates engine_gives Joined.noName
theorem to_scheme : Joined.Late.ToScheme := Joined.Late.toScheme engine_gives translates
theorem joined_counts : Joined.Late.Counted := Joined.Late.counted
theorem joined_secure : Joined.Late.Secure := Joined.Late.secure to_scheme Released.Main.secure
theorem joined_figure : Joined.Late.Figure :=
  Joined.Late.figure to_scheme Released.Main.secure Moulin.IdealSigner.Released.base_positive
theorem joined_stronger : Joined.Late.Stronger := Joined.Late.stronger
theorem joined_forges : Joined.Late.Witness.Forges := Joined.Late.Witness.forges
theorem joined_delivers : Joined.Late.Witness.Delivers := Joined.Late.Witness.delivers
theorem joined_separates : Joined.Late.Witness.Separates := Joined.Late.Witness.separates
end MoulinUnaided.ReleasedJoin.Main
