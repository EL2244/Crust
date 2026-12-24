import Common.Threshold.Proof.Rounds.FrostControls
/-! # A signer in the shape of FROST meets the goals of a session, and its weakened forms lose them

The claims are in `Statement/Rounds/Frost`. They hold at each fixed hash and for a random one. -/
namespace Common.Threshold.Rounds.Frost
theorem frost_blames : Blames := blames
theorem frost_blames_in_form : BlamesInForm := blamesInForm
theorem frost_two_rounds : TwoRounds := twoRounds
theorem frost_one_online_round : OneOnlineRound := oneOnlineRound
theorem frost_signing_takes_a_round : SigningTakesARound := signingTakesARound
theorem frost_serves : Serves := serves
theorem frost_serves_beside_twin : ServesBesideTwin := servesBesideTwin
theorem frost_proves : Proves := proves
theorem frost_slander : Slander := slander
theorem frost_guess_slanders : GuessSlanders := guessSlanders
theorem frost_loose_tokens_slander : LooseTokensSlander := looseTokensSlander
theorem frost_loose_tokens_frame : LooseTokensFrame := looseTokensFrame
theorem frost_trusting_loses : TrustingLoses := trustingLoses
theorem frost_one_silent_stalls : OneSilentStalls := oneSilentStalls
theorem frost_premises_met : PremisesMet := premisesMet
end Common.Threshold.Rounds.Frost
