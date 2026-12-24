import Common.Threshold.Proof.Outsiders
/-! # Parties outside a committee decide nothing

An answer, a consent to a move, a note of the key or an approval counts only for a party of the committee, in its own run and on the line of the key. -/
namespace Common.Threshold.Witness
theorem stranger_excuses_nothing : Steps.StrangerAnswers := Steps.stranger_answers
theorem new_party_moves_no_key : Steps.StrangerConsents := Steps.stranger_consents
theorem stranger_takes_no_key : Steps.StrangerTakes := Steps.stranger_takes
theorem one_more_reads_own_party : Steps.StrangerCounts := Steps.stranger_counts
theorem line_keeps_its_key : Steps.LineKeepsKey := Steps.line_keeps_key
end Common.Threshold.Witness
