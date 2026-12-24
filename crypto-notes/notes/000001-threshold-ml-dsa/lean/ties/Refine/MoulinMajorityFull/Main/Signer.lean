import Refine.MoulinMajorityFull.Proof.ClaimCombinedKeeps
import Refine.MoulinMajorityFull.Proof.ClaimCombinedVerdict
import Refine.MoulinMajorityFull.Proof.ClaimKeepsTop
import Refine.MoulinMajorityFull.Proof.ClaimPops
import Refine.MoulinMajorityFull.Proof.ClaimSame
import Refine.MoulinMajorityFull.Proof.ClaimStopsBesideInv
import Refine.MoulinMajorityFull.Proof.PartyRefines
import Refine.MoulinMajorityFull.Proof.PartySound
/-! # The translated Signer of majority Moulin meets the bound on bytes

An attacker who drives the translated Signer at each honest host wins with no more than the chance that the game on
bytes allows, plus the chance of a rare stop. The crate is the form of the protocol with no sealed layer and no
erasure. The attacker holds the coordinator, the corrupt parties and the operators. It registers committees, starts
and restarts processes, makes the calls of Signer that change its state, and chooses the faults of each source and
disk. Each such move is a message, and M counts them. It wins if a call does not return, or by one of these:
- a forgery against approvals: a valid signature on a message such that each session that started on it under the key
has an honest signer with no approved opening;
- a key, or the share of an honest party;
- a false certificate or key file, or inconsistent reports;
- a stored share with no approval, or a file other than a mark that no run wrote.

bound_signer bounds this chance by level 0 of MoulinMajority.OnBytes.combined. The bound is taken at the attacker's oracle
calls plus the 2^40 (M + 2) calls of a relay. The relay is part of the statement: a fixed program that turns the
attacker on code into an attacker on the game. The bound holds two numbers that no theorem bounds, Y for the game's
solvers of MLWE and SelfTargetMSIS at each key, and Z for its solver against ML-KEM. Y enters at about the power
511/512, times the number of keys. The bound is never below 2^-82. What it holds beside Y and Z is at most 2^-81 at
2^23 keys, 2^128 quantum and 2^128 classical calls, and 2^-39 at 2^180. These values take Y = Z = 0, so they are no
level of security. At 2^23 keys the bound passes 1 once Y is near 2^-23, which is computed and not proved.

The solvers run over the relay. Against a quantum attacker they run over its classical shadow, which may make far more
calls than any standard assumption allows. Solvers.Main reads this clause at named circuits, and that is the form to
cite. The circuits make four times the attacker's quantum calls in four times its depth. For h classical calls of the
attacker they make up to 2 h + 2^101 classical calls, or 2 h + 2^96 against ML-KEM, beside up to 2^86 calls in its
game. They read memory at superposed addresses, and their private oracles assume a quantum-secure PRF, for which no
bound has a term. RelayCost.Main counts the relay's calls and gives procedures for
most of its tests. Nothing counts the work of the relay or of the solvers. The solvers named here draw 2^32.3 bits for
each pair of parties of the game, at each first commit and each new session. Those of Solvers.Main draw for the pairs
of a run alone, and 2^33.3 bits for each other party at an abort that discloses keys. No premise caps the parties. Z
is the game with 2^20 keys and 2^39 ciphertexts, a factor of 2^59 from one key. Some steps of the relay and of the
solvers decide a test by choice (MoulinMajority.Algorithms.Statement lists those of the solvers). The problems have the
parameters of ML-DSA-65, with 256 bytes for SampleInBall and two calls of H in SelfTargetMSIS, as in Verify.
KeyOnly.Main states the bound from forgery of ML-DSA-65 instead, in its internal form on drawn keys.

*Premises.*
- Words have 64 bits. The class E of outside functions (MoulinMajority.Rust.Ext) has the game's tables, and its reductions
mod P meet HeldLaws. Main.Held meets both premises on E.
- The size n, threshold t, hosts and corrupt parties of each committee are fixed before the game, with 3 ≤ t ≤ n ≤ 128
and at most f = ⌊(t - 1)/2⌋ corrupt parties in each.
- The KEM has ciphertexts and host keys of 1,568 bytes. Decaps fails with chance at most 2^-174, and two ciphertexts
are equal with chance at most 2^-255.
- H (256 bytes of SHAKE256), ExpandA, the hash (SHA3-512), G (cSHAKE256) and the PRF (KMACXOF256) are independent
random oracles. ExpandA gives whole matrices, and ML-KEM calls none of them. The source of each call gives fresh
uniform bytes.
- The attacker makes at most 2^180 oracle calls in superposition, in depth at most 2^32, and at most 2^180 classical
calls with the relay's counted in.
- The game's caps hold at 8 M + 8 messages: 2^64 runs and batches, 2^60 attempts, 2^23 keys, 2^39 ciphertexts and 2^20
hosts. The play stays below the caps on runs, batches and attempts at which the game refuses and the code does not
(Reach).

*Reach.* These caps keep M below 2^52. A signature on a new message takes at least seven messages at each honest
signer: an approval, an opening and five steps. So with f corrupt signers the claim covers at most 2^48.2 such
signatures at t = 3, 2^46.0 at t = 17 and 2^44.1 at t = 67. Sessions that accept no attempt lower these counts, and so
do batches, at 20 messages or more for at most 32 attempts. With new hosts for each committee, 2^20 hosts allow at
most 2^18 keys and resharings at 3 of 5, and 15,650 at 67 of 100.

*Limits on the attacker.* Each committee is registered once, with the keys of honest hosts at their places and no
host's key at a corrupt party. Tasks name registered committees alone. So hosts serve no committee outside the game,
and no share, pair key or host key also serves another form of the protocol, such as the one with the sealed layer. A
new party joins a resharing only on a key that some host stores. No start or join runs under a failing source. A host
runs one process at a time, with at most 2^39 calls. Each start or join of a key generation or resharing is charged
256 ciphertexts, and is refused past the caps on ciphertexts, key generations and resharings, which the code does not
keep. Inputs have fewer than 2^60 bytes. Host seeds are uniform, and a host keeps one key. Ready, Missed,
errors and an empty message show alike, though operators see them apart, and the coordinator tells an empty message
from silence. No theorem covers this one bit, which the game on bytes hides too, or bounds what the name of an error
tells an attacker who holds an operator. The words that a draw rejects do not show.

*Stops.* Code and game part on 64 fresh zero bytes, a key of draws with a half of zeros, two hosts with one public
key, a collision of the hash among the inputs read, a draw that spends its stream, and an honest call of SampleInBall
that needs more than 256 bytes.

*Narrower than the game's event.* A second signature on a signed message does not win, here or in the game. An opening
counts as approved if the approval stood when it came, also if the code refused it, and a later withdrawal does not
take it back. The verdicts on forgery read the signers from the task and do not read t. That a session has t signers
follows from keeps_signer alone. A signature that FIPS 204 accepts only because SampleInBall reads past 256 bytes does
not win, a stream on which ExpandA needs more than 1,344 bytes does not occur, and no term pays for either. Stock.Main
bounds a forgery judged by FIPS 204 on bytes, which is wider on formatted messages. It reads the threshold, counts only
sessions that started under a standing approval, and pays for both cases. It leaves out pre-hashed messages,
certificates and signatures with more than 55 hints, which count here. The verdicts on approvals and on consistency read the stored shares that
runs wrote and the reports that hosts gave, and the one on approvals does not read t for the old parties of a
resharing. Main.Keys, Disks and Unsigned add names and pair keys, more of the disks, and forgeries on unsigned
messages, each in a claim of its own.

*Left out.*
- Levels 1 and 2, on blame (Main.Coordinator has them, with the game's parties), and that an honest run ends or signs.
A program that refuses each start meets the bound too, so its force lies in keeps_signer.
- The user's calls Reported::agreed, GroupKey::trust and GroupKey::reshared (the verdicts test certificates by the
game's verifier), the tests on values that an operator names (the program meets them by construction), the calls that
only read, the names of errors, and the kind of a party's next step. Main.Calls states what the code answers in these
cases, with no claim on chance.
- A source that repeats or sticks, against which the count and the purpose of a draw guard. The attacker names the
count at each call.
- That a key never moves to a lower order number, or to a committee that shares a host key with the old one. The relay
refuses where the code does, and no verdict reads these tests. So no resharing between two committees that one host
serves is approved, while a key can come back to a host in two steps. A member of both is two hosts, each with its own seed, process and disk, and counts twice toward the cap on
hosts. The test runs at the two approvals and not at a start or join, and that a run inherits it is read and not proved.
- The translators, and translate/prepare.py of the crate, which reads each run as straight code and puts stubs in
place of link/line.rs, participant/host.rs, coordinator/channel.rs and macros.rs. code/translate.sh --check compares
the translation with the source. The list Tidy of secret.rs, which wipes its blocks, is read as Vec, so its code is
not translated.
- Marks. The model's disk holds none, and the attacker names the answers on them, so the bound holds whatever they
are. No claim says where a mark stands or what it holds. That it holds public bytes, and that the calls which write
and read it return, is read from participant/host.rs. Main.Calls states only that a report and vouch each fail on this
answer, at which place among their tests, and with which error.
- Copied disks and processes, writes by other processes, failed or damaged reads, time and memory.

The headers of Proof.ClaimGame, ClaimEvents, ClaimSpec and ClaimCombined give the full lists, and those of
Rust.MoulinMajorityFull.Models say what is modelled by hand. -/
open Common MoulinMajority.OnBytes
open MoulinMajority moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Aeneas.Std (Usize UScalarTy)

/-- A model of the party's calls keeps step with the game that runs beside it. -/
theorem keeps_model (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) {G : Setup} (k : Kit G) (ok : k.Ok) (tk : k.Takes) (N : ℕ) (r : Rest) (M : ℕ)
    (hR : Reach k M) :
    Keeps k N (partyQ (qParts E)) r M (besideFedCombined k (relayPlain k N finEnd) outEnd) (fun g o w => Lost k g o w) :=
  keeps_lostCombined k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR
    fun d n hist w t a ht hs hl => win_combined k N (Tables.of k r d) (qParts E) n hist w t ht hs a hl

/-- The verdict reads alike on worlds that differ only in their processes. -/
theorem lost_same {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g} (k : Kit G) (o : Named G)
    (hs : World.Same w v) : Lost k g o w ↔ Lost k g o v := by
  unfold Lost Unwritten
  rcases o with o | c | x
  · simp only [won_same k o hs, broken_same k hs, granted_same k hs, World.ledger, hs.disk, hs.log]
  · simp only [certified_same k c hs, broken_same k hs, granted_same k hs, World.ledger, hs.disk, hs.log]
  · simp only [trusted_same k x hs, broken_same k hs, granted_same k hs, World.ledger, hs.disk, hs.log]
/-- The relay's last step makes no oracle call. -/
theorem finEnd_calls {G : Setup} : ∀ (a : Named G) (s : St G), Law.Calls (fun _ => true) (finEnd a s) 0 := by
  intro a s
  rcases a with a | a | a
  · cases a <;> exact trivial
  · exact trivial
  · exact trivial

/-- A host key of 1,568 bytes fits a word. -/
theorem keyFits (hw : System.Platform.numBits = 64) {G : Setup} (k : Kit G) (tk : k.Takes) (s : Dig) :
    (k.K.gen s).1.length ≤ Aeneas.Std.Usize.max := by
  rw [tk.2 s]; simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]

/-- At a message, the game beside the code reads G at "source" at most three times. -/
theorem three_pops {G : Setup} (k : Kit G) (ok : k.Ok) (N : ℕ) :
    ThreePops k N (finEnd (G := G)) outEnd (lost 0) (besideInv k N finEnd outEnd (lost 0)) :=
  threePops k ok N finEnd outEnd (lost 0) _
/-- The game beside the code reads at most 2^43 points at a message, and reads G at "source" only on the fresh values of
that message. -/
theorem beside_sourced {G : Setup} (k : Kit G) (ok : k.Ok) (N : ℕ) :
    (besideProg k (relayPlain k N (finEnd (G := G))) outEnd (lost 0)).SourcedCounted :=
  besideProg_sourcedCountedI k ok N finEnd finEnd_calls outEnd (lost 0) (three_pops k ok N)

/-- The translated Signer keeps step with the game beside it, at the relay, and each verdict on code implies the game's
event or a stop. -/
theorem keeps_signer (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) {G : Setup} (k : Kit G) (ok : k.Ok) (tk : k.Takes) (N : ℕ) (r : Rest) (M : ℕ)
    (hR : Reach k M) :
    Keeps k N (signerProgram (G := G) E) r M (besideFedCombined k (relayPlain k N finEnd) outEnd) (fun g o w => Lost k g o w) :=
  keeps_of_refines (signerProgram_refines hw E hE laws) (fun d s => keyFits hw k tk s)
    (fun g a w v hs h => (lost_same k a hs).1 h) (keeps_model hw E hE laws k ok tk N r M hR)
/-- The chance of the verdict on code is at most the chance of the game's event at level 0, under the layer of approvals
and for the relay's attacker, plus the stops. -/
theorem transfer_signer (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) {G : Setup} (k : Kit G) (ok : k.Ok) (tk : k.Takes) (N : ℕ) (r : Rest) :
    ∀ (A : Attacker G (Named G)) (v : Gains) M, Reach k M → v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
      chance k N (signerProgram (G := G) E) r (fun g o w => Lost k g o w) A ≤
        Game.chance ((Approvals.approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) +
          (stops v M + clashes k) :=
  transfer_besideCombined k N (signerProgram E) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _)
    (fun M hR => keeps_signer hw E hE laws k ok tk N r M hR) (besideProgCombined_sc k _ outEnd (beside_sourced k ok N))
/-- The bound at level 0 holds on the translated Signer, for classical attackers and for the shadows of quantum ones,
given bounds Y and Z on the solvers over the relay. -/
theorem bound_signer (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, ring.HeldLaws (E g)) (N : ℕ) : CombinedOnCode N (fun G => signerProgram (G := G) E) :=
  combinedOnCode_ofCombined fun G k ok tk r A v M hR hv hM => transfer_signer hw E hE laws k ok tk N r A v M hR hv hM
end Refine.MoulinMajorityFull
