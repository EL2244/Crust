import HelpedWhiteout.Proof.Top
import HelpedWhiteout.Proof.BookCount
import HelpedWhiteout.Proof.BookShare
import HelpedWhiteout.Proof.BookCaught
import HelpedWhiteout.Proof.Sums
import HelpedWhiteout.Proof.Shares
import HelpedWhiteout.Proof.NonceHidden
import HelpedWhiteout.Proof.SealTop
import HelpedWhiteout.Proof.Tags
import HelpedWhiteout.Proof.Keys
import HelpedWhiteout.Proof.Split
import HelpedWhiteout.Proof.Clash
import HelpedWhiteout.Proof.Stale
import HelpedWhiteout.Proof.LastingReach
import HelpedWhiteout.Proof.Pass
import HelpedWhiteout.Proof.PassSim
import HelpedWhiteout.Proof.Hosts
import HelpedWhiteout.Proof.Veil
import HelpedWhiteout.Proof.Mask
import HelpedWhiteout.Proof.Total
import HelpedWhiteout.Proof.Law
import HelpedWhiteout.Proof.Store
import HelpedWhiteout.Proof.Set
import HelpedWhiteout.Proof.End
import HelpedWhiteout.Proof.Pool
import HelpedWhiteout.Proof.RowsFit
import HelpedWhiteout.Proof.NumbersCounted
import HelpedWhiteout.Proof.NumbersFigures
import HelpedWhiteout.Proof.NumbersQuantum
import HelpedWhiteout.Proof.Bridge
/-! # The steps, put together -/
namespace HelpedWhiteout
theorem Book.counts : Book.Counts Book.all := Book.counts_of Book.facts
theorem Book.shares : Book.Shares Book.all := Book.shares_of Book.facts
open Sessions.Plan in
theorem Sessions.core : Sessions.Plan.Core := core_of (veils_of sealing) (masks_of onlySums) (totals_of rebuilds hides) laws stores sets pools
open Sessions.Plan in
theorem Sessions.bound : Sessions.Bound := bound_of Sessions.core Nonces.hidden ends asks
open Plan in
theorem follows : Follows := follows_of clashes stales keys tags passing reaches sharp_false
open Plan in
theorem core : Plan.Core :=
  core_of clashes stales keys tags passing splits reaches (bridges_of Book.facts lasting) Book.counts Book.shares Sessions.core
theorem underGains : UnderGains := fun G eS _ _ _ h w qS 𝒜 v s g => core G eS h.1 w qS 𝒜 v s g _
  (Sessions.Plan.lattice_ge Nonces.hidden Sessions.Plan.ends Sessions.Plan.asks h _ (Plan.passing G w qS 𝒜 s).2.1)
theorem unforgeable : Unforgeable := unforgeable_of underGains fun G _ _ _ _ h w qS 𝒜 s =>
  le_trans ENNReal.toReal_nonneg
    (Sessions.Plan.lattice_ge Nonces.hidden Sessions.Plan.ends Sessions.Plan.asks h _ (Plan.passing G w qS 𝒜 s).2.1)
end HelpedWhiteout
