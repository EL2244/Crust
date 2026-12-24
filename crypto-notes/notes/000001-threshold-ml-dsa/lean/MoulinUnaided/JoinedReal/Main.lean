import MoulinUnaided.Proof.EngineWire.JoinBoard
import MoulinUnaided.Proof.EngineWire.JoinParts
import MoulinUnaided.Proof.EngineWire.WholeBoard
import MoulinUnaided.EngineWire.Main
import MoulinUnaided.Joined.Main
/-! # The theorems on unaided Moulin on real messages in all rounds -/
namespace MoulinUnaided

theorem real_to_scheme : JoinedReal.ToScheme := JoinedReal.toScheme engine_wire_compiles engine_gives joined_translates
theorem real_to_scheme_by_parts : JoinedReal.ToSchemeByParts := JoinedReal.toSchemeByParts real_to_scheme
theorem real_counts : JoinedReal.Counted := JoinedReal.counted
theorem real_on_board : JoinedReal.OnBoard := JoinedReal.onBoard Joined.noName
theorem real_to_signer : JoinedReal.ToSigner := JoinedReal.toSigner Common.Channels.forgeries real_on_board real_to_scheme online
theorem real_secure : JoinedReal.Secure :=
  JoinedReal.secure Common.Channels.forgeries real_on_board real_to_scheme (composes Moulin.IdealSigner.secure_classical)
theorem real_numbers : JoinedReal.Small := JoinedReal.small
theorem real_added : JoinedReal.Added := JoinedReal.added
theorem whole_to_scheme : JoinedWhole.ToScheme := JoinedWhole.toScheme real_to_scheme_by_parts
theorem whole_counts : JoinedWhole.Counted := JoinedWhole.counted
theorem whole_on_board : JoinedWhole.OnBoard := JoinedWhole.onBoard Joined.noName
theorem whole_to_signer : JoinedWhole.ToSigner := JoinedWhole.toSigner Common.Channels.forgeries whole_on_board whole_to_scheme online
theorem whole_secure : JoinedWhole.Secure :=
  JoinedWhole.secure Common.Channels.forgeries whole_on_board whole_to_scheme (composes Moulin.IdealSigner.secure_classical)
end MoulinUnaided
