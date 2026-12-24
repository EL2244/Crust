import ExactSeeds.Robust.Proof.Join.AccountsTop
import ExactSeeds.Robust.Proof.Join.AccountsBooks
import ExactSeeds.Robust.Proof.Join.AccountsTrails
/-! # Accounts and answers first -/
namespace ExactSeeds.Robust.Join.Proof

theorem unfolds : Unfolds := fun _ _ _ _ c F h => Acc.forms_pull c F h
theorem described : Described := Acc.described
theorem hopAccounts : HopAccounts := Acc.hopAccounts_of Acc.books Acc.trails
end ExactSeeds.Robust.Join.Proof
