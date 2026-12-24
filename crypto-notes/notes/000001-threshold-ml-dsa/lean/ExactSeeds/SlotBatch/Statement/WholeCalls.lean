import ExactSeeds.SlotBatch.Statement.WholeClaims
/-! # The whole protocol on slots: own keys, the calls of the solvers, FIPS 204 as written, and the figure at the design

These are the claims of `Joined.Statement.WholeCalls` and `Joined.Statement.WholeDeployed`, but `WholeMet`, which stands in `Statement.WholeMet`. The terms for the KEM, for the set-up and for `F` are
advantages of written solvers and prices of reading, and they stay as named terms. Each key of the family for covers
that misses `C` has such a term, where proofs/exact-on-slots.md counts `M - κ` terms if `N = M`. At the instance among 25 this is
up to 3,146 terms with eight corrupt holders and 11,792 with none, against 16, by a count by hand. Beside the named terms, the figure at
the design is about `2⁻¹¹⁸` for one input with whole verdicts. With short verdicts it is `2⁻⁸⁵`, and `2⁻⁶⁶` at `2²⁰` inputs, where that file pays `2⁻⁸⁷`
once. The limits in the headers of the two files stand: lengths of
calls are not counted, and the calls for one seed are bounded by the reads under all seeds. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine.Setting (Has perKey)
open SeedEngine.Setup.Setting (Serves Wire Slot above client inner setSolver hiddenSets wiredSimulator wiredBound setTerms)
open Suite
open scoped BigOperators

/-- A bound on the reads of a party in one step of a batch: one for each seed and key for covers, and one more than the number of holders for each pair key. -/
def Setup.stepReads {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) : ℕ := ∑ a : J.E.KeyName with ∃ j, Has j a, perKey a
/-- A bound on all reads under keys of the signer, if `β` bounds those of one step of a batch. An act of a run reads at most twice the
seeds for each attempt, and pads, MACs and covers. -/
def Counts.streams {Γ : Profile} (G : Engine Γ) (n : Counts) (β : ℕ) : ℕ :=
  β * (n.batch.steps + n.batch.tests) +
    2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals)

/-- **Own keys.** On each path, each read in a batch or a run names a key that the reader has. -/
def OwnReads : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (W : P.Wiring) (C : Finset G.H)
    (cap apart : ℕ) (δ : ℝ) (strong : Bool) (B : S.Attacker W), Y.Reads δ apart →
  (whole Y W H C cap strong B).Calls (fun | .inr (.stream j a _) => ¬ Has j a | _ => false) 0
/-- **The calls of the solvers.** Let the forger send `t` messages to runs of the set-up and read `l` streams of set-ups that are not
admitted. A solver against the KEM asks for at most one decapsulation for each message and peer. The environment that the solvers
for pair keys and the finders run sends at most `t` messages and makes a bounded number of reads. A solver for a hidden seed or key for
covers asks its challenge at most once for each step of key generation and each read under keys of the signer. -/
def SolverCalls : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (cap q t l β : ℕ) (strong : Bool) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), B.Keeps m n q →
    S.X.Shaped → (∀ A, (S.J A).stepReads ≤ β) →
    B.Calls (fun | .inl (.inl (.inl .keys)) | .inl (.inl (.inl (.hash _))) => false | .inl (.inl (.inl _)) => true | _ => false) t →
    B.Calls (fun | .inl (.inl (.inr (.read ..))) => true | _ => false) l →
  let A := whole Y W H C cap strong B
  let A' := above T S.X F A
  A.Calls (fun | .inr (.stream ..) => true | _ => false) (n.streams G β) ∧
  (∀ x w, (GyreHelped.Links.Kem.opener Slot.host (client A') x w).Calls Sum.isRight (t * Fintype.card P.H)) ∧
  (inner A').Calls SeedEngine.Setup.Setting.Call.isStep t ∧
  (inner A').Calls SeedEngine.Setup.Setting.Call.isRead
    ((m.steps + m.tests) * (Fintype.card (Sym2 S.E.H) * (Fintype.card S.E.H + 1)) + (l + n.streams G β)) ∧
  ∀ a ∈ hiddenSets {S.E.plus}, let D := setSolver T S.X F Wire.opens (wiredSimulator W) {S.E.plus} a A
    D.Calls Sum.isRight (m.steps + m.tests + n.streams G β) ∧ D.Calls Sum.isLeft (m.calls S.E)
open Fips204 Fips204.Fixed in
/-- **The whole protocol down to FIPS 204 as written.** `Statement.Standard` says what the further terms are. -/
def WholeAsWritten : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound)
    (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
    (C : Finset G.H) (strong : Bool) (Q L M k r q apart : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), P.Ok →
    S.Fits (matrixOf X.G b) C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k → Y.Reads δ apart → B.Keeps m n q →
    m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) → (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 → b.tries = L + 1 →
    b.ball ≤ 256 →
  let V := plain X b
  let U := Γ.setting
  let D : Fixed.Forger := toReal X b (LowBits.reduce V pre solver M
    (Online.toStock V U L (toOnline S.J h V C Q (toOne Y T F W X.out C r B))))
  let derived : ℝ :=
    - advantage X b strong false D (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false D
  let hidden : ℝ := LowBits.atypical V pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  wholeGame Y T F W X.out C Q strong B ≤ once Y T F W X.out C Q strong B m q k δ apart + (r + 1) *
    ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k + U.theta ^ Q *
      (Fixed.chance X b strong false D + derived + hidden +
        (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U L else U.term) (matrixOf X.G b rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (D pk).Calls (·.isRight) (Q + M)
/-- The terms for keys: KEM and set-up with `F` under pair keys, `F` under hidden seeds and keys for covers, and the price of reading in
key generation. -/
def Suite.forKeys {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {P : SeedEngine.Setup.Setting}
    (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (pairs : ℕ) (δ : ℝ) (apart : ℕ) : ℝ :=
  let A := whole Y W H C cap strong B
  wiredBound (above T S.X F A) pairs + |setTerms T S.X F Wire.opens (wiredSimulator W) {S.E.plus} A| +
    S.E.readCost m (m.steps + m.tests) δ apart

open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The whole protocol at the design.** Key generation costs the figure for the machinery once. Each of the `r + 1` inputs for key generation multiplies the
machinery under a key, the guess of a seed, the price `η` of reading under a key, and the bracket of `AtDesign`. -/
def WholeAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (strong brief : Bool) (Q l l' r pairs apart : ℕ) (δ η : ℝ) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts)
    (pre : Bytes) (solver : LowBits.Solver), P.Ok → S.Fits (matrixOf X.G .least) C (Engine.least brief) →
    (∀ A, (S.J A).Fits A C (Engine.least brief)) → G.Fits C (Engine.least brief) → Y.Reads δ apart → B.Keeps m n pairs → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    S.E.Paired l → S.E.Rings l S.X.used → m.Capped S.X → (brief → m.tests ≤ 2 ^ 72) → Sized S.J l' n brief → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let V := plain X .least
  let U := Γ.setting
  let B' := toOnline S.J h V C Q (toOne Y T F W X.out C r B)
  let D : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V U 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  wholeGame Y T F W X.out C Q strong B ≤ forKeys Y T F W X.out C Q strong B m pairs δ apart + machinery brief +
    (r + 1) * (machinery brief + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123)) ∧
  ∀ pk, (D pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.SlotBatch.Joined
