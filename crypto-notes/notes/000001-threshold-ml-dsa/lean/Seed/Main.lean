import Seed.Proof.Unique
import Seed.Proof.Hidden
import Seed.Proof.Complete
import Seed.Proof.Hankel
import Seed.Proof.Keys.All
import Seed.Proof.Dealing.All
import Seed.Proof.Timelock
import Seed.Proof.LockBound
import Seed.Proof.LockAdaptive
import Seed.Proof.LockManyBound
import Seed.Proof.DealingGame
import Seed.Proof.Session
import Seed.Proof.SessionDigests
import Seed.Proof.SessionKem
import Seed.Proof.SessionSigned
import Seed.Proof.SessionSeeded
import Seed.Proof.SessionHashed
import Seed.Proof.Sig
import Seed.Proof.KeyLayout
import Seed.Proof.Epoch
import Seed.Proof.KeysSim
import Seed.Proof.EpochReal
import Seed.Proof.EpochPrinted
import Seed.Proof.EpochSeeded
import Seed.Proof.LazyEpochReal
import Seed.Proof.LazyEpochRealStages
import Seed.Proof.EpochJoined
import Seed.Proof.EpochLateReal
import Seed.Proof.EpochLateRealLeaf
import Seed.Proof.LazyRules
import Seed.Proof.LazyTimelock
import Seed.Proof.LazyMany
import Seed.Proof.LazyCapsules
import Seed.Proof.LazySession
import Seed.Proof.LazySigned
import Seed.Proof.LazySeeded
import Seed.Proof.LazyEpoch
import Seed.Proof.LazyPhaseKem
import Seed.Proof.LazyPhaseDigests
import Seed.Proof.PhaseRealAll
import Seed.Proof.Phase
import Seed.Proof.Capsules
import Seed.Proof.CapsulesLong
import Seed.Proof.BatchTop
import Seed.Proof.LockBatch
import Seed.Proof.DealingVec.Control
import Seed.Witness.Controls
/-! # Varve and Varve keys: the top theorems

The statements lie in Seed/Statement. A reader with little time takes Values and Game (the seed on an ideal dealing),
then Keys, Timelock and Lock (keys, one sealed message, and their join to the seed). The protocol itself is in Member
and Session (the ten steps of a session beside an adversarial log), PhaseMember and Phase (the keys phase), and Epoch,
which joins both to a sealed message. The files named Session and a further word replace the session's ideal parts one
at a time: digests, the KEM, signatures and the expansion of seeds. PhaseKem and PhaseDigests do so for the phase,
and EpochReal joins the top layers of both to the sealed message. EpochPrinted reads it on the specification's list of
keys. All adversaries are classical. -/
set_option linter.unusedSectionVars false
namespace Seed
variable {F S U V P K Y : Type} [Field F] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype Y] [Nonempty Y]

/-! ## The seed on an ideal dealing -/
/-- Uniqueness, secrecy against adaptive corruption with erasure, and completeness of the seed on an ideal dealing. -/
theorem game_claim (p : Setup F S U V P) : p.Claim K Y := fun _ _ hp => ⟨p.unique hp, p.hidden hp, p.complete⟩
/-- Hankel matrices are an exactly universal family. -/
theorem hankel_universal : HankelUniversal F := hankelUniversal F
/-- A finalization, T votes on one seed, names the honest seed while fewer than T keys are corrupt, if all uncorrupted
parties name that seed. -/
theorem signed_seed (P Y : Type) : Setup.SignedSeed P Y := Setup.signedSeed P Y
/-- The seed's claims with the helpers' capsules made by any KEM: uniqueness, secrecy up to a written-out reduction to
IND-CCA security for each pair of parties, and completeness unless a capsule fails to decapsulate. -/
theorem capsules_claim {Sd Cn EK DK C : Type} [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
    (p : Setup F S U V P) (kem : Kem Sd Cn EK DK C K) : p.RClaim K Y kem := Setup.rClaim kem
/-- Uniqueness and secrecy carry over when each party's KEM seed and own secret are hashed from one long-term secret. -/
theorem long_term {Sd Cn EK DK C : Type} [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] (L : Type) [Fintype L]
    [Nonempty L] (p : Setup F S U V P) (kem : Kem Sd Cn EK DK C K) : p.LClaim K Y L kem := Setup.lClaim kem L

/-! ## The session as it runs -/
/-- The seed's session as state machines beside an adversarial log: one record, true tables, uniqueness, completeness
and secrecy, with signatures, digests and hidden secrets ideal. -/
theorem session_claim {Pr G Col : Type} {A : Session.Kinds} {k : ℕ} [Fintype Pr] [Fintype G] [Nonempty G]
    {p : Setup F S U V P} (w : Session.Frame p Pr A K G Col k) : w.Claim Y := Session.Frame.claim w
/-- The session's claims with digests from a random oracle, and the term for collisions added. -/
theorem session_digests {Pr G Col : Type} {A : Session.Kinds} {k : ℕ} [Fintype Pr] [Fintype G] [Nonempty G]
    [Fintype Col] {p : Setup F S U V P} (w : Session.Frame p Pr A K G Col k) (Dg : Type) [Fintype Dg] [Nonempty Dg] :
    Session.Real.Claim w Dg Y := Session.Real.claim w
/-- The session's claims with a real KEM, drawn secrets and real digests, up to a written-out reduction to IND-CCA
security for each link from a process to a key. -/
theorem session_kem {Pr G Col L Sd Cn EK DK Ct : Type} {k : ℕ} [Fintype L] [Fintype EK] [Fintype Ct] [Fintype Pr]
    [Fintype G] [Nonempty G] [Fintype Col] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds L Sd Cn EK Ct) K G Col k) (Dg : Type) [Fintype Dg] [Nonempty Dg]
    (kem : Kem Sd Cn EK DK Ct K) : Session.Real.KClaim Y w Dg kem := Session.Real.kclaim w kem
/-- The session's claims with real signatures too, up to a written-out reduction to EUF-CMA security for each key. -/
theorem session_signed {Pr G Col Sd Cn EK DK Ct VK Ss SK O Rn Sg Dg : Type} {k : ℕ} [Fintype VK] [Fintype EK]
    [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
    [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k)
    (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Session.Real.Msg w Dg O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K) :
    Session.Real.SClaim Y sig kem := Session.Real.sclaim sig kem
/-- The same with each process's keys and coins expanded from one seed, and each party's from its long-term secret. -/
theorem session_seeded {Pr G Col Sd Cn EK DK Ct VK Ss SK O Rn Sg Dg : Type} {k : ℕ} [Fintype VK] [Fintype EK]
    [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
    [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] (Gs Lg : Type) [Fintype Gs] [Nonempty Gs]
    [Fintype Lg] [Nonempty Lg] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k)
    (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Session.Real.Msg w Dg O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K) :
    Session.Real.XClaim Y Gs Lg sig kem := Session.Real.xclaim sig kem
/-- The session's claims when posts are signed through a digest and votes whole, on drawn and on expanded secrets. -/
theorem session_hashed {Pr G Col Sd Cn EK DK Ct VK Ss SK O Rn Sg Dg Dp : Type} {k : ℕ} [Fintype VK] [Fintype EK]
    [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
    [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Dp] [Nonempty Dp] (X Gs Lg : Type)
    [Fintype X] [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k)
    (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K) :
    (∀ H : Session.Real.Signable w Dg ⊕ X → Dp, Session.Real.HClaim Y Gs Lg sig H kem) ∧
      Session.Real.Birthday Y w Dg X Gs Lg sig kem ∧ Session.Real.Joined Y w Dg X Gs Lg sig kem :=
  ⟨fun H => Session.Real.hclaim sig H kem, Session.Real.birthday sig kem, Session.Real.hjoined sig kem⟩
/-- A forgery on a message is one on its digest, or shows a collision. -/
theorem hashed_forgery {Sd VK SK M D Rn Sg : Type} [Fintype Sd] [Nonempty Sd] (sig : Sig Sd VK SK D Rn Sg) (H : M → D) :
    sig.Hashes H := Sig.hashes sig H
/-- A label in the verification key does no harm. -/
theorem labelled_keys {Sd VK SK M Rn Sg : Type} [Fintype Sd] [Nonempty Sd] (sig : Sig Sd VK SK M Rn Sg) (L : Type) :
    sig.Labels L := by apply Sig.labels
/-- Coins given by the caller do no harm to a scheme whose coins enter through a keyed hash alone. -/
theorem keyed_coins {Sd VK SK M Rn Sg Cs Kk : Type} [Fintype Sd] [Nonempty Sd] [Fintype VK] [Fintype M] [Fintype Rn]
    [Fintype Cs] [Nonempty Cs] [Fintype Kk] [Nonempty Kk] (core : Sig Sd VK SK M Cs Sg) (prf : Kk → VK × M × Rn → Cs) :
    core.KeyedCoins prf := Sig.keyedCoins core prf
/-- For a scheme of ML-DSA's shape this costs a PRF and a generator, for each key of the session. -/
theorem shaped_scheme {Sd VK SK M Rn Sg Cs Kk Ξ : Type} [Fintype Sd] [Nonempty Sd] [Fintype VK] [Fintype M]
    [Fintype Rn] [Fintype Cs] [Nonempty Cs] [Fintype Kk] [Nonempty Kk] [Fintype Ξ] [Nonempty Ξ]
    (core : Sig Sd VK SK M Cs Sg) (prf : Kk → VK × M × Rn → Cs) (g : Ξ → Kk × Sd) : core.Shaped prf g :=
  Sig.shaped core prf g
theorem session_shaped {Pr G Col Sd Cn EK DK Ct VK Ss SK X O Rn Sg Dg Dp Cs Kk Sc : Type} {k : ℕ} [Fintype VK]
    [Fintype EK] [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg]
    [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Dp] [Fintype O]
    [Fintype Rn] [Fintype Cs] [Nonempty Cs] [Fintype Kk] [Nonempty Kk] [Fintype Sc] [Nonempty Sc] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k) (H : Session.Real.Signable w Dg ⊕ X → Dp)
    (kem : Kem Sd Cn EK DK Ct K) (core : Option (Pr ⊕ P) → Sig Sc VK SK (Dp ⊕ O) Cs Sg)
    (prf : Option (Pr ⊕ P) → Kk → VK × (Dp ⊕ O) × Rn → Cs) (g : Option (Pr ⊕ P) → Ss → Kk × Sc) :
    Session.Real.HShaped H kem core prf g Y := Session.Real.hshaped H kem core prf g

/-! ## Keys and a sealed message on ideal draws -/
/-- Varve keys' maps: FIPS 203's distribution beside the squares, the chance of no key, rho, pack, one key. -/
theorem keys_claim : Keys.Claim := Keys.claim
/-- For any KEM of FIPS 203's shape, a sealed message to one key on ideal draws stays secret up to its IND-CCA security
(two written-out reductions), G and PRF, decryption failures and 2^-261 for rho; readers agree if one short pair alone fits the key. -/
theorem timelock_claim (Lb C : Type) [Fintype Lb] [Fintype C] : Timelock.Claim C Lb := Timelock.claim Lb C
/-- The timelock end to end, for one message and a row named before its squares, key and offset are seen: it stays secret while the row
is closed, up to the seed's game's bound and the bound of timelock_claim for a written-out adversary. -/
theorem lock_end_to_end {Zs U V P K Y Lb C : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] (p : Setup Keys.Zp Zs U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) (N : ℕ) (ε : ℝ) : p.LockEndToEnd K Y Lb k keyed N ε :=
  fun hp ht 𝒜 n m h r hn hm hh hr => Setup.lock_bound k keyed hp ht (Timelock.hidden k) 𝒜 n m h r hn hm hh hr
/-- An adversary that sees all keyed rows' offsets before it names its row has exactly R times the advantage of a
written-out adversary of the lock that guesses the row, where R counts the keyed rows of all sessions. -/
theorem lock_late {Zs U V P K Y Lb C : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] (p : Setup Keys.Zp Zs U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) [Nonempty (Setup.KeyedRow Zs keyed)] : p.LateClaim K Y Lb k keyed := Setup.Late.claim k keyed
/-- With the row picked late among at most R keyed rows, a sealed message stays secret up to R times the lock's
end-to-end bound. -/
theorem lock_late_end_to_end {Zs U V P K Y Lb C : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] (p : Setup Keys.Zp Zs U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) [Nonempty (Setup.KeyedRow Zs keyed)] (N R : ℕ) (ε : ℝ) : p.LateEndToEnd K Y Lb k keyed N R ε :=
  Setup.Late.endToEnd k keyed N R ε
/-- With Q messages under one bit and any number of named rows, the advantage is exactly Q R times that of a written-out
adversary of the lock. -/
theorem lock_many {Zs U V P K Y Lb C : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] (p : Setup Keys.Zp Zs U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) (Q : ℕ) [NeZero Q] [Nonempty (Setup.KeyedRow Zs keyed)] : p.ManyClaim K Y Lb k keyed Q :=
  Setup.Many.claim k keyed
/-- The bound for Q messages and at most R keyed rows, in the adversary's own counts of calls. -/
theorem lock_many_end_to_end {Zs U V P K Y Lb C : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] (p : Setup Keys.Zp Zs U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) (Q : ℕ) [NeZero Q] [Nonempty (Setup.KeyedRow Zs keyed)] (N R : ℕ) (ε : ℝ) :
    p.ManyEndToEnd K Y Lb k keyed Q N R ε := Setup.Many.endToEnd k keyed N R ε
/-- A batch of the keys phase against adaptive corruption of at most f parties is simulated from the squares and the
opened linear forms alone. -/
theorem batch_claim : Batch.Claim := Batch.claim
/-- The timelock whose keys are made in a batch, with adaptive corruption inside the keys phase, is played exactly by a
written-out adversary of the lock with ideal values. -/
theorem lock_batch {Zs U V P K Y Lb C R : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] [Fintype R] {p : Setup Keys.Zp Zs U V P}
    (k : Timelock.Kem C) (L : p.Layout R) (keyed : V → Prop) : Setup.BatchClaim K Y Lb k L keyed :=
  Setup.batchClaim k keyed
/-- So the lock's end-to-end bound holds for it, in the adversary's own counts of calls. -/
theorem lock_batch_end_to_end {Zs U V P K Y Lb C R : Type} [Fintype Zs] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
    [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb] [Fintype R] {p : Setup Keys.Zp Zs U V P}
    (k : Timelock.Kem C) (L : p.Layout R) (keyed : V → Prop) (N : ℕ) (ε : ℝ) :
    Setup.BatchEndToEnd K Y Lb k L keyed N ε := Setup.batch_bound k keyed (Timelock.hidden k) N ε

/-! ## The keys phase as it runs, and the epoch -/
/-- The keys phase as state machines beside an adversarial log: one use, blame, true squares and roots, and simulation
from the digits and the opened list, for any sharing of the tails, with signatures, digests and hidden secrets ideal,
dealings refused at a failed decapsulation, and classical adversaries. -/
theorem phase_claim {A : Phase.Kinds} {G Col I Dg Tl Root : Type} {k f : ℕ} [Fintype Col] [Fintype G] [Nonempty G]
    [Fintype I] [Fintype Tl] (w : Phase.Game F A K G Col I V Dg Tl Root k f) : w.Claim := Phase.Game.claim w
/-- The phase's claims with a real KEM and drawn seeds, and then with real digests too. -/
theorem phase_kem {G Col I Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
    [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd]
    [Fintype Cn] [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
    (w : Phase.Game F (Phase.Real.kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) : Phase.Real.KClaim kem w :=
  Phase.Real.kclaim kem w
theorem phase_digests {G Col I Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
    [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd]
    [Fintype Cn] [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
    (w : Phase.Game F (Phase.Real.kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) [Fintype Hs]
    [Nonempty Hs] : Phase.Real.DClaim kem w Hs := Phase.Real.dclaim kem w Hs
/-- The simulated phase beside a sealed message, on tails that the caller hands in. -/
theorem keys_sim {A : Phase.Kinds} {G Col I Root R C : Type} {k f : ℕ} (Lb : Type) [Fintype R] [Fintype Col]
    [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] (w : KeysSim.Frame A K G Col I Root R k f C) :
    w.Claim Lb := by apply KeysSim.Frame.claim
/-- The same with a real KEM and real digests, close to the simulated one. -/
theorem keys_open {G Col I Root R C Bs Sd Cn EK DK Ct : Type} {k f : ℕ} (Lb Hs : Type) [Fintype Bs] [Fintype EK]
    [Fintype Ct] [Fintype R] [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] [Nonempty Bs]
    [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
    (w : KeysSim.Frame (Phase.Real.kinds Keys.Zp Bs EK Ct f) K G Col I Root R k f C) (kem : Kem Sd Cn EK DK Ct K) :
    KeysOpen.Claim Lb w Hs kem := by apply KeysOpen.claim
/-- An epoch over real signatures, a real KEM, real digests and the session's expanded secrets. -/
theorem epoch_real (w : EpochReal.World) : w.Claim := w.claim
/-- The same on the list of the specification, with its maps, solver and cover written out. -/
theorem epoch_printed (v : EpochReal.World) (n : ℕ) (b : v.NumberedCore n) (row digest) :
    EpochReal.World.PrintedClaim b row digest := EpochReal.World.printedClaim b row digest
/-- The phase's secrets are hashed from the process's seed. -/
theorem epoch_seeded (w : EpochReal.World) (Φ : Type) [Fintype Φ] [Nonempty Φ] : w.SeededClaim Φ := w.seededClaim Φ
/-- So the bounds hold for hashed seeds, read at L + 1 times the calls. -/
theorem epoch_seeded_bounds (w : EpochReal.World) (Φ : Type) [Fintype Φ] [Nonempty Φ] : w.SeededBounds Φ :=
  w.seededBounds Φ
/-- The sender reads its key under a final root, and the view is named late. -/
theorem epoch_late (w : EpochReal.World) [Nonempty w.R] : w.LeafClaim ∧ w.LateClaim ∧ w.LateJoined :=
  ⟨w.leafClaim, w.lateClaim, w.lateJoined⟩
/-- One bound for both steps. -/
theorem epoch_late_bound (w : EpochReal.World) [Nonempty w.R] : w.LateBound := w.lateBound
/-- What Varve keys' maps give in the phase. -/
theorem phase_keys (A : Phase.Kinds) (G I Root : Type) (k : ℕ) {Col C : Type} {f : ℕ} [Fintype Col] [Fintype G]
    [Nonempty G] [Fintype I] (L : Phase.SquareSlots U Col f) (m : Timelock.Kem C) :
    Phase.KeysClaim A K G I Root k L m := Phase.keysClaim A K G I Root k L m
/-- Each layout that reads back is an instance of the phase's parameters. -/
theorem key_layout (A : Phase.Kinds) (K G I Root : Type) (k : ℕ) {U Col C : Type} {f : ℕ} (L : Phase.KeyLayout U Col f)
    (m : Timelock.Kem C) : Phase.LayoutClaim A K G I Root k L m := Phase.layoutClaim A K G I Root k L m
/-- Fixed slots are such a layout, and so is the list of the specification. -/
theorem key_layouts : Phase.Slotted ∧ Phase.Printed := ⟨Phase.slotted, Phase.printedClaim⟩
/-- An epoch from end to end: the session, the keys phase on its tails and a sealed message in one game, with
signatures, digests and hidden secrets ideal. While at most f parties are left out or exposed, where a listed party
that is corrupt at the phase's start counts as exposed, the message stays hidden, and so do tested seeds. -/
theorem epoch_claim {Pr G Col R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Phase.Kinds} {k k' f : ℕ}
    [Fintype Pr] [Fintype R] [Fintype Col'] [Fintype G] [Nonempty G] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I]
    [Fintype C] [Fintype Lb] {p : Setup Keys.Zp S U V P}
    (w : Epoch.Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) : w.Claim Y Lb := Epoch.Frame.claim Y Lb w

/-! ## The dealing alone -/
/-- The dealing: an opening that decodes gives the true polynomial, packed columns, the view of at most d members and the opening
of a square. -/
theorem dealing_decoding [DecidableEq F] : Dealing.Decoding (F := F) := Dealing.decoding
theorem dealing_packing [DecidableEq F] : Dealing.Packing (F := F) := Dealing.packing
theorem dealing_hiding [DecidableEq F] : Dealing.Hiding (F := F) := Dealing.hides
theorem dealing_squares [DecidableEq F] : Dealing.Squares (F := F) := Dealing.squares
/-- Binding of the Hankel check for one set of members and uniform weights, and extraction of uniform values. -/
theorem dealing_binding [DecidableEq F] : Dealing.Binding (F := F) := Dealing.binding
theorem dealing_extraction [DecidableEq F] : Dealing.Extraction (F := F) := Dealing.extraction
/-- Extracted vectors are uniform beside fixed corrupt vectors. Sharings extracted from one value and one zero of each dealer are uniform given the corrupt
members' points, beside rushing dealers, and the opened
squares of extracted values show nothing of their signs. -/
theorem dealing_vec [DecidableEq F] : Dealing.VecClaim (F := F) := Dealing.vecClaim
/-- One dealing on a log in the random-oracle model: a corrupt dealer's post leaves the accepting members' points off
every polynomial of degree d with chance at most n C(N, d + 2)/|F|^k, and an honest dealer's posts pass every check and
are simulated, within n/|K|, from the points of corrupted members alone. -/
theorem dealing_game (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype K] [Nonempty K] :
    DealingGame.Claim F K := DealingGame.claim F K

/-! ## What the reductions read -/
/-- A table drawn whole and one drawn as it is read give the same program, and a local reduction is a lazy one. -/
theorem lazy_rules : LazyRules := Lz.rules
/-- The reductions for one key, the lock, real capsules, the session and the epoch are local, and so lazy. -/
theorem lazy_timelock {Lb C : Type} [Fintype Lb] [Fintype C] (k : Timelock.Kem C) : TimelockLazy Lb k := Lz.timelock k
theorem lazy_lock {Lb C : Type} [Fintype Lb] [Fintype C] (p : Setup Keys.Zp S U V P) (k : Timelock.Kem C)
    (keyed : V → Prop) (N : ℕ) : LockLazy K Y Lb p k keyed N := Lz.lock k keyed N
theorem lazy_capsules {Sd Cn EK DK C : Type} [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] (L : Type)
    [Fintype L] [Nonempty L] (p : Setup F S U V P) (kem : Kem Sd Cn EK DK C K) (N : ℕ) : CapsulesLazy Y L p kem N :=
  Lz.capsules kem N
theorem lazy_session {Pr G Col L Sd Cn EK DK Ct : Type} {k : ℕ} [Fintype L] [Fintype EK] [Fintype Ct] [Fintype Pr]
    [Fintype G] [Nonempty G] [Fintype Col] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds L Sd Cn EK Ct) K G Col k) (Dg : Type) [Fintype Dg] [Nonempty Dg]
    (kem : Kem Sd Cn EK DK Ct K) : Session.Real.SessionLazy w Dg Y kem := Lz.session kem
theorem lazy_signed {Pr G Col Sd Cn EK DK Ct VK Ss SK O Rn Sg Dg : Type} {k : ℕ} [Fintype VK] [Fintype EK]
    [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
    [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {p : Setup F S U V P}
    (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k)
    (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Session.Real.Msg w Dg O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K) :
    Session.Real.SignedLazy Y sig kem := Lz.signed sig kem
theorem lazy_seeded {Pr G Col Sd Cn EK Ct VK : Type} (Ss O Rn Sg Dg Gs Lg : Type) {k : ℕ} [Fintype VK] [Fintype EK]
    [Fintype Ct] [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
    [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
    [Nonempty Lg] {p : Setup F S U V P} (w : Session.Frame p Pr (Session.Real.kinds VK Sd Cn EK Ct) K G Col k) :
    Session.Real.SeededLazy w Dg Y Ss O Rn Sg Gs Lg := Lz.seeded
theorem lazy_epoch {Pr G Col R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Phase.Kinds} {k k' f : ℕ}
    [Fintype Pr] [Fintype R] [Fintype Col'] [Fintype G] [Nonempty G] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I]
    [Fintype C] [Fintype Lb] {p : Setup Keys.Zp S U V P}
    (w : Epoch.Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) : EpochLazy Y Lb w := Lz.epoch
theorem lazy_phase {G Col I Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
    [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd]
    [Fintype Cn] [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
    (w : Phase.Game F (Phase.Real.kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) : Phase.Real.PhaseLazy w kem :=
  Lz.Ph.phaseKem kem
theorem lazy_phase_digests {G Col I Dg Tl Root Bs Sd Cn EK DK Ct Hs : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
    [Fintype Ct] [Fintype Col] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd]
    [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs] (kem : Kem Sd Cn EK DK Ct K)
    {w : Phase.Game F (Phase.Real.kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (c : Phase.Real.Code w.toCore Hs) :
    Phase.Real.DigestsLazy (w := w) kem c := Lz.Ph.phaseDigests c kem
theorem lazy_epoch_real (w : EpochReal.World) : w.RealLazy ∧ w.Stages := ⟨Lz.ER.real w, Lz.ER.stages w⟩
theorem lazy_epoch_seeded (w : EpochReal.World) (Φ : Type) [Fintype Φ] [Nonempty Φ] : w.DrawnLazy Φ :=
  Lz.ER.drawn w Φ
end Seed
