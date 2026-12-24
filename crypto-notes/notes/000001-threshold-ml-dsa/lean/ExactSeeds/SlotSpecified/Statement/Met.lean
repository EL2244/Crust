import ExactSeeds.SlotSpecified.Statement.ByUse
import ExactSeeds.SlotBatch.Statement.Met
import SeedEngine.Specified.Statement.Strings
/-! # The whole protocol on slots, on the engine as specified: the premises can be met

The instance has 25 holders, up to eight of them corrupt, nine slots, keys for covers and batches of 36 attempts. The header of
`ExactSeeds.Specified.Statement.Met` says what it proves and what it lacks beside the specification. The frames are those of `SlotBatch.Witness.Full` and
`KeyMet`, which are larger than those of the design. By a count by hand a step may read `2³⁷` pages, or `2⁴³` blocks of AES, and a label of covers has over
`2⁴⁰` bits, so honest parties could not run this instance. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Hashing Sizes Course Rule Follows Form Dealing)
open SeedEngine.Setup.Setting (Serves Hedging)
open scoped BigOperators

/-- **Programs of orders take rings, coins and weights from their frames,** in batches and in key generation. So the claims on these programs hold for
frames that leave out a ring or read coins from a stream. -/
def Inherits : Prop :=
  (∀ (N : ℕ) (D : Prep.Design N) (y : D.Order), let P := Prep.Design.program y
    P.rings = y.frame.rings ∧ P.coins = y.frame.coins ∧ P.expand = y.frame.expand) ∧
  ∀ (D : Prep.Key.Design) (y : D.Order), let P := Prep.Key.Design.program y
    P.rings = y.frame.rings ∧ P.coins = y.frame.coins ∧ P.expand = y.frame.expand

/-- Pages have 1,088 bytes and numbers of 128 bits, and the first coin has two keys and at most `2³⁶` pages. Each message has a string that reads as it. A party
writes its own entries of the round into a string, and it leaves a string that holds them as it is. All programs of the profile name their rings. They read
coins and weights by courses whose rules are BelowQ, BelowP and those for elements of `K` and for exponents. -/
def Streamed {E : SeedEngine.Setting} (Y : Hashing E) (X : E.Profile) (fill : E.Fill) : Prop :=
  (Y.Page = (Fin 1088 → Fin 256) ∧ Fintype.card Y.No = 2 ^ 128 ∧ Y.first.keys = 2 ∧ ∑ k, Y.first.count k ≤ 2 ^ 36) ∧
  (∀ P r m, ∃ e, X.read P r e = some m) ∧
  (∀ P j r sent e m, X.read P r e = some m → let m' : E.Msg := fun x => if P.when x = r ∧ P.owner x = some j then sent x else m x
    X.read P r (fill P j r sent e) = some m' ∧ (m' = m → fill P j r sent e = e)) ∧
  ∃ J : Option Bool → Course E.Tail, (∀ i k, ∀ d ∈ (J i).rules k, d ∈ [Rule.belowQ, .belowP, .element, .exponent]) ∧
    ∀ x y, X.parse x = some y → Follows J y.prog ∧ y.prog.rings ≠ none

/-- Large counts: `2¹²⁶` calls of each oracle, `2⁸⁴` steps of each kind, `2¹²⁸` salts, `2⁷²` tests and `2⁶⁴` names. -/
def large : SeedEngine.Setting.Counts := { hashes := 2 ^ 126, steps := 2 ^ 84, salts := 2 ^ 128, tests := 2 ^ 72, names := 2 ^ 64 }
/-- Small counts: `2⁶⁴` calls of each kind, and `names` inputs that parties take. -/
def small (names : ℕ) : SeedEngine.Setting.Counts := { hashes := 2 ^ 64, steps := 2 ^ 64, salts := 2 ^ 64, tests := 2 ^ 64, names := names }
@[inherit_doc small] def smallUnder : Counts := { batch := small (2 ^ 64), hashes := 2 ^ 64, steps := 2 ^ 64, tests := 2 ^ 64, approvals := 2 ^ 64 }
/-- The counts are at most the large ones, with `2⁸⁰` approvals and `2¹²⁰` calls for time. -/
def Within (m : SeedEngine.Setting.Counts) (n : Counts) (t : ℕ) : Prop :=
  (∀ c ∈ [m, n.batch], c.hashes ≤ large.hashes ∧ c.steps ≤ large.steps ∧ c.salts ≤ large.salts ∧ c.tests ≤ large.tests ∧ c.names ≤ large.names) ∧
    n.hashes ≤ large.hashes ∧ n.steps ≤ large.steps ∧ n.tests ≤ large.tests ∧ n.approvals ≤ 2 ^ 80 ∧ t ≤ 2 ^ 120

section Keys
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S)
/-- With AES no label has pages. With Keccak a seed has three keys of pages under the name of a batch or of a run of key generation, and two for an
attempt. A label has at most `2¹⁸` pages. -/
def Paging.Formed (aes : Bool) : Prop :=
  ((∀ n U, (Z.own.reach (.inl (.seed n U))).keys = if aes then 0 else 3) ∧ ∀ l, ∑ k, (Z.top.reach l).count k ≤ 2 ^ 18) ∧
  ∀ A, (∀ n U, ((Z.low A).reach (.inl (.seed n U))).keys = if aes then 0 else 3) ∧
    (∀ x U, ((Z.low A).reach (.inr (Z.label A (.seed x U)))).keys = if aes then 0 else 2) ∧ ∀ l, ∑ k, ((Z.low A).reach l).count k ≤ 2 ^ 18
/-- The labels of seeds in key generation, in batches and in runs, under a seed of the set-up. -/
def Paging.Seeded : Z.top.short.Label → Prop
  | .inl u => ∃ n U, u = .seed n U
  | .inr (a, x) => (∃ U, a = .inl U) ∧ ((∃ n U, x.2 = .inl (.seed n U)) ∨ ∃ y U, x.2 = Z.spot _ (.seed y U))
/-- The set-up `P` has keys of 256 bits and digests of 512, and it serves key generation on all its terms, with any three functions as its hashes. A run on a KEM
and a dealer can draw 64 fresh bytes. The function under seeds has a form by use. With AES the labels of seeds are long, in counter mode with blocks of 128 bits
under keys of 256 bits: two or three parts of at most `2²²` blocks for a batch, and two of at most `2¹²` for an attempt. The squares of `Long` are those at `2⁶⁴` starts of
each kind, and the price of the cut is that at `2⁶⁶` starts in all. -/
def Paging.Served (aes : Bool) (P : SeedEngine.Setup.Setting) : Prop :=
  (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32) ∧
  ∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
    P'.Ok ∧ (∃ T : Serves S.E Z.top.short P', ∀ τ, T.fits τ) ∧
    (∃ (W : P'.Wiring) (D : Hedging W), W.κ.failure = 0 ∧ Fintype.card D.Fresh = 2 ^ 512) ∧
    (∃ D : Dealing P', Fintype.card D.Fresh = 2 ^ 512) ∧
    (∃ L : Form Z.top P', L.parts = 3 ∧ Fintype.card L.Blk = 2 ^ 128 ∧ Fintype.card L.κ = 2 ^ 256 ∧
      L.squares {S.E.plus} (2 ^ 64 + (1 + 36) * 2 ^ 64) < 1 / 2 ^ 14 ∧
      if aes then L.blocks = 2 ^ 22 ∧ ∀ z, Z.Seeded z.2 → 2 ≤ L.π.count z ∧ ∀ i, L.long (L.π.part z i) else L.blocks = 0) ∧
    (aes → ∃ L : Uses Z P', L.cut = ⟨3, 2 ^ 22, 2, 2 ^ 12⟩ ∧ Fintype.card L.Blk = 2 ^ 128 ∧ Fintype.card L.κ = 2 ^ 256 ∧
      L.cut.price 36 < 1 / 2 ^ 17 ∧ ∀ z, Z.Seeded z.2 → 2 ≤ L.π.count z ∧ ∀ i, L.batch (L.π.part z i) ∨ L.run (L.π.part z i))
/-- **The instance.** It meets the premises of `AtDesign` at all counts within the large ones. Key generation has the counts of `KeyBatch.Enough`, at most `2²⁰`
places and 70 rounds between Join and Verdict, and batches at most `2³⁰` places and 142 such rounds. Each list of salts names a run of key generation, a first batch of 36 attempts on new
parts, and a batch of gates only, whose Verdict leaves out the ring of the modulus 1021. All holders prepare and are online, and a run may take all
attempts of a batch. -/
structure Paging.Instance (expandA : Rho → Mat) (C : Finset G.H) (z : Sizes) (β : ℕ) (aes lever brief again : Bool)
    (P : SeedEngine.Setup.Setting) : Prop where
  fits : Z.Fits expandA C z ∧ RunsMet G C lever brief ∧ S.K.again = again
  sized : ∀ m n t, Within m n t → Z.Sized z 256 256 m n t β brief
  keys : (S.K.c = 6308 ∧ S.K.g = 630 ∧ Fintype.card S.E.Place ≤ 2 ^ 20) ∧ (∀ ν, ∃ x y, S.X.parse x = some y ∧ y.salt = ν) ∧
    (∀ x y, S.X.parse x = some y → y.prog.last ≤ 70 ∧ y.prog.nodeChance < 1 / 2 ^ 200) ∧ Streamed Z.Y₀ S.X Z.fill₀
  batches : ∀ A, (S.J A).D.Sound ∧ Fintype.card (S.J A).E.Place ≤ 2 ^ 30 ∧ (∀ x y, (S.J A).X.parse x = some y → y.prog.last ≤ 142) ∧
    Streamed (Z.Y A) (S.J A).X (Z.fill A)
  orders : ∀ A, (∀ x y, (S.J A).order x = some y → y.r.attempts.length ≤ 36) ∧ ∀ ν,
    (∃ x w y, (S.J A).X.parse x = some w ∧ w.salt = ν ∧ (S.J A).order x = some y ∧ (y.r.kept, y.r.fresh, y.r.gates) = (36, 36, 36) ∧
      y.r.attempts.length = 36 ∧
      ∀ a ∈ y.r.attempts, a.1.1 = 0 ∧ a.2.1 = 0) ∧
    ∃ x w y, (S.J A).X.parse x = some w ∧ w.salt = ν ∧ (S.J A).order x = some y ∧
      (y.r.kept, y.r.fresh, y.r.gates, y.r.attempts) = (0, 0, 36, []) ∧
      ∃ R, (Prep.Design.program y).rings = some R ∧ .odd (S.J A).D.small ∉ R
  everyone : (Γ.σ.delta < 1 ∧ Γ.carry = true ∧ Γ.fixed = true ∧ Γ.M = Γ.N ∧ Γ.T = Γ.N ∧ 36 ≤ G.most) ∧
    ∀ A x y, (S.J A).order x = some y → (S.J A).preparers y = univ ∧ (S.J A).online x = some univ
  formed : Z.Formed aes
  served : Z.Served aes P
end Keys

/-- **All premises hold together,** with and without lever (b), with whole and with short verdicts, in both ways to give out the key and in both forms, for each
function in place of ExpandA and each corrupt set. The small counts with one input for key generation lie within the large ones. -/
def Met : Prop := Within (small 1) smallUnder (2 ^ 64) ∧ ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧
  ∀ (aes : Bool) (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (z : Sizes) (β : ℕ) (P : SeedEngine.Setup.Setting),
    Z.Instance expandA C z β aes lever brief again P
end ExactSeeds.SlotBatch.Joined.Specified
