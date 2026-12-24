import Refine.Freshet.Proof.Raw.Claims
import Refine.Freshet.Proof.Carry.Labels
/-! # The crate freshet from Hello on, played on bytes: each claim proved -/
namespace Refine.Freshet.Whole.Raw.Main

theorem carried : Carried := Raw.carried
theorem secure : Secure := Raw.secure
theorem secureAtRows : SecureAtRows := Raw.secureAtRows
theorem same : Same := Raw.same
theorem plays : Plays := Raw.plays
theorem answers : Answers := Raw.answers
theorem real : Real := Raw.real
theorem random : Random := Raw.random
theorem noted : Noted := Raw.noted
theorem labels : Labels := Whole.labels
theorem meanApart : MeanApart := Raw.meanApart
theorem greets : Greets := Raw.greets

end Refine.Freshet.Whole.Raw.Main
