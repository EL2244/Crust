import Block.Refused.Late.Proof
/-! # The top theorems under late approval, for the win that commands to reshare do not void -/
namespace Block.Refused.Late
theorem online : Block.Late.Refused.Online := Block.Late.Refused.online_holds
theorem secure : Block.Late.Refused.Lines := Block.Late.Refused.lines
theorem in_numbers : Block.Late.Refused.Figure := Block.Late.Refused.figure
theorem joined_to_scheme : Block.Late.Joined.Refused.ToScheme :=
  Block.Late.Joined.Refused.toScheme Block.Joined.engine_gives Block.Joined.layouts_fit
theorem joined_secure : Block.Late.Joined.Refused.Lines := Block.Late.Joined.Refused.lines joined_to_scheme
theorem joined_numbers : Block.Late.Joined.Refused.Figure := Block.Late.Joined.Refused.figure joined_to_scheme
theorem larger : LateLarger := lateLarger
end Block.Refused.Late
