import Challenge
import OneRound

/-! The statements of Challenge.lean, proved. -/

namespace OneRound.Solution

theorem lower_bound : Claim.lower_bound := @OneRound.lower_bound

theorem lower_bound_recoveries : Claim.lower_bound_recoveries := @OneRound.lower_bound_recoveries

theorem Tickets.correct : Claim.Tickets.correct := @OneRound.Tickets.correct

theorem Tickets.secure : Claim.Tickets.secure := @OneRound.Tickets.secure

theorem Tickets.secure_hashed : Claim.Tickets.secure_hashed := @OneRound.Tickets.secure_hashed

theorem Tickets.right_key : Claim.Tickets.right_key := @OneRound.Tickets.right_key

theorem Sharing.correct : Claim.Sharing.correct := @OneRound.Sharing.correct

theorem Sharing.right_key : Claim.Sharing.right_key := @OneRound.Sharing.right_key

theorem Sharing.secure : Claim.Sharing.secure := @OneRound.Sharing.secure

theorem Sharing.secure_hashed : Claim.Sharing.secure_hashed := @OneRound.Sharing.secure_hashed

end OneRound.Solution
