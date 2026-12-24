import LowerBounds.Votes.Proof.Each
import LowerBounds.Votes.Proof.Lasting
import LowerBounds.Votes.Proof.Cert.Bytes
import LowerBounds.Votes.Proof.Bits
import LowerBounds.Votes.Proof.Starved
import LowerBounds.Votes.Proof.Linear
import LowerBounds.Votes.Proof.Voters
/-! # Votes and certificates without a group key: the theorems -/
namespace LowerBounds.Votes

/-- A node that reads peers through new signatures alone needs them from `T - 2` peers to accept in one hop. -/
theorem one_hop_count : OneHop.ClaimCount := OneHop.count_holds
/-- If the node bears any `f` silent peers, it reads a new signature from every peer. -/
theorem one_hop_each : OneHop.ClaimEach := OneHop.each_holds
/-- A short code seldom gives many signatures back. -/
theorem one_hop_code : OneHop.ClaimCode := OneHop.code_holds
/-- The bytes at 25 and 100 validators. -/
theorem one_hop_bytes : OneHop.ClaimBytes := OneHop.bytes_holds
/-- The bytes for a signature from every peer. -/
theorem one_hop_bytes_each : OneHop.ClaimBytesEach := OneHop.bytesEach_holds
/-- A hash-checked certificate that `g` adaptively corrupted parties cannot make, on secrets that one party's state fixes each and with no secret, state or public value but
the pins drawn through the hash, has
nearly `(g + 1) λ` bits. -/
theorem certificate_size : Cert.Claim :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sc lam g h1 h2 h3 h4 h5 h6 => Cert.cert_bound Sc lam g h1 h2 h3 h4 h5 h6
/-- The bytes of such a certificate at 100 validators. -/
theorem certificate_bytes : Cert.ClaimBytes := ⟨Cert.Two.c735, Cert.Two.c1448⟩
/-- Seeds that outlast the loss of dealt data need long public data. -/
theorem lasting_data : Lasting.Claim := Lasting.claim_holds

end LowerBounds.Votes

namespace LowerBounds.Votes

/-- Few bits give few new signatures: with independent calls, new signatures of `r` peers, each read from that peer's own string and with at most `B` bits in all, have
chance at most `C(N - 2, r) s^r 2^(B+1) C(B + r, r) p^r`. -/
theorem one_hop_tuple : Tuple.Claim := Tuple.claim_holds
/-- In one hop the network can inform the node and a set `K` of peers alone, and the node sees the calm run less the other peers. -/
theorem network_runs : Network.ClaimRuns := Network.runs_holds
/-- On a calm network in which no second hop lands in time, a safe node that reads peers through new signatures alone
needs them from `T - 2` peers. -/
theorem network_count : Network.ClaimCount := Network.count_holds
/-- On a network, such a node that bears any `f` silent peers reads a new signature from every peer. -/
theorem network_each : Network.ClaimEach := Network.each_holds
/-- Such a node seldom accepts in one hop on fewer bits than `T - 2` signatures take. -/
theorem network_bits : Network.ClaimBits := Network.bits_holds
/-- If it bears silent peers, it seldom receives fewer bits than `N - 2` signatures take. -/
theorem network_bits_each : Network.ClaimBitsEach := Network.bitsEach_holds
/-- The bytes of the table, at 25, 37, 64 and 100 validators. -/
theorem network_table : Network.ClaimTable := Network.table_holds
/-- Holders of votes send the same in the window whether or not the corrupt parties starve the others. -/
theorem starved_same : Starved.ClaimSame := Starved.same_holds
/-- A starved node seldom holds the whole votes of a quorum on time if the holders send it fewer bits than `f - 1` votes
take. -/
theorem starved_bits : Starved.ClaimBits := Starved.bits_holds
/-- The bytes at 25 and 100 validators. -/
theorem starved_bytes : Starved.ClaimBytes := Starved.bytes_holds

end LowerBounds.Votes

namespace LowerBounds.Votes

/-- If nodes only vote and all values are linear in independent uniform keys and coins, lasting public data holds `n - T` field elements for each seed. -/
theorem lasting_votes : Linear.Claim := Linear.claim_holds
/-- For 4,000 seeds of 256 bits at 17 of 25 this is 1,024,000 bytes. -/
theorem lasting_votes_bytes : Linear.ClaimBytes := Linear.bytes_holds
/-- Keeping the old voters can halt the chain exactly when leavers and `f` together pass `f₀` and the cheaters. -/
theorem keep_halts : Voters.ClaimKeep := Voters.keep_holds
/-- A voter whose key nobody knew at the dealing, and that later neither gets nor deals a value, adds nothing to what fixes the seed. -/
theorem late_voter : Voters.ClaimLate := Voters.late_holds
/-- On one polynomial, each corrupt leaver saves one vote. -/
theorem leaver_saves : Voters.ClaimLeavers := Voters.leavers_holds
/-- A dealing that ends on the same masks after a restart opens all seeds on a forked log, on every two branches that
each miss at most `f` parties and share no process, with at most one disk copied, less a clash of coins. -/
theorem restart_opens : Voters.ClaimRestart := Voters.restart_holds

end LowerBounds.Votes
