import ExactSeeds.Joined.Statement.WholeClaims
/-! # The whole protocol: own keys, the calls of the solvers, and FIPS 204 as written

The terms for the KEM and for `F` in `Suite.once` are advantages of written solvers. Such a term says something only if its solver asks a
bounded number of times, so this file counts the calls. It does not count their lengths, and it bounds the calls for one seed by the
reads under all seeds, which is loose by the number of seeds. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine.Setting (Has perKey)
open SeedEngine.Setup.Setting (Serves Wire Slot above client inner setSolver hiddenSets wiredSimulator)
open Suite
open scoped BigOperators

/-- A bound on the reads of a party in one step of a batch: one for each seed and key for covers, and one more than the number of holders for each pair key. -/
def Setup.stepReads {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) : ℕ := ∑ a : J.E.KeyName with ∃ j, Has j a, perKey a
/-- A bound on all reads under keys of the signer, if `β` bounds those of one step of a batch. An act of a run reads at most twice the
seeds for each attempt, and pads and MACs. -/
def Counts.streams {Γ : Profile} (G : Engine Γ) (n : Counts) (β : ℕ) : ℕ :=
  β * (n.batch.steps + n.batch.tests) +
    2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3) * (n.steps + n.approvals)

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
/-- **The premises can be met,** at the design's slots and ring sizes, with keys of 256 bits and streams of bits, for each function in
place of ExpandA and each corrupt set. Key generation has at most `2²⁰` places and 78 rounds before Verdict, and batches have at most
`2²⁸` places and 151 rounds. The set-up has the sizes of `Setup.AtSize` and a name of a run for each party, and it serves on all its terms
with any three functions as its hashes. No premise reads the KEM or the keyed functions. The KEM that is shown to exist is a toy that
hides nothing. The price of reading under a key is under `2⁻¹²⁰` at the caps of `Size`, for streams with 300 spare bits, which is not
the layout of the specification. No run on these streams is shown, and `Joined.Statement.Played` has runs on exact values. -/
def WholeMet : Prop := ∃ Γ : Profile, Γ.σ = design ∧ Γ.σ.delta < 1 ∧ 1 ≤ Γ.f ∧ Γ.carry = true ∧
  ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting),
    (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧
      Fintype.card P.H ≤ 32) ∧
    (∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
      P'.Ok ∧ (∃ T : Serves S.E Y.keying P', ∀ τ, T.fits τ) ∧ ∃ W : P'.Wiring, W.κ.failure = 0) ∧
    Fintype.card Y.Key = 2 ^ 256 ∧ Y.Reads (1 / 2 ^ 300) 0 ∧ G.Fits C (q ^ 11) ∧ G.Sized ∧
    (S.Fits expandA C (q ^ 11) ∧ S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ S.X.width ≤ 2 ^ 32 ∧ S.K.c = 6308 ∧ S.K.g = 630 ∧
      Fintype.card S.E.Place ≤ 2 ^ 20 ∧ (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν) ∧
      ∀ x z, S.X.parse x = some z → z.prog.last ≤ 78 ∧ z.prog.nodeChance < 1 / 2 ^ 200) ∧
    ∀ A, (S.J A).D.Sound ∧ (S.J A).Fits A C (q ^ 11) ∧ (S.J A).E.Paired 256 ∧ (S.J A).E.Rings 256 (S.J A).X.used ∧
      (S.J A).X.width ≤ 2 ^ 32 ∧ Fintype.card (S.J A).E.Place ≤ 2 ^ 28 ∧ (∃ x, (S.J A).order x ≠ none) ∧
      (∀ x z, (S.J A).X.parse x = some z → z.prog.last ≤ 151) ∧ ∀ n : Counts, n.batch.steps + n.batch.tests ≤ 2 ^ 128 →
        n.steps + n.approvals ≤ 2 ^ 128 → reading (S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120
end ExactSeeds.Joined
