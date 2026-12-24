import MoulinTables.Statement.Simulator
import MoulinTables.Statement.Test
import MoulinCores.Statement.Claims

/-! # Frazil in three rounds: the theorem

**Model.** The hash of FIPS 204 and `H₊` are classical random oracles, and the seed and the matrix are uniform and apart from them. Corruption is static.
Key generation, the outputs of batches, Commit, the coin, Mask and Release are ideal, digests are ideal, and the noise is drawn exactly. No state is
copied. The win is on a new message, for one key. `Keys` has many keys. Option (1) of proofs/frazil.md, a fixed signer set, has no claim. The messages
(Lemma 3 there) and the engine (Lemma 1) are no part of these claims. Over the ideal steps the proof needs no honest majority, and the messages and
the engine need `2f + 1 ≤ T`.

The streams of known seeds are ideal: each call for a kit gets fresh pieces `υ_U`. The oracles `F` and `H'`, names and salts do not appear, and their terms
are not priced. In that file one name shows the pieces of a whole batch, so `m` must count each kit at which the adversary looks.

**Against proofs/frazil.md.** The term for collisions of `μ` stands under the power here. The terms for oracles read `n = h + 2^18 (m + 1)`, for `h` calls of the hash
and `m` other moves, among them the calls of `H₊`. The hash is written at all positions of complete lists, at most `16 m`, and a kit with a large known error is
paid for each move. Calls of `H₊` and looks at kits are work that needs no honest party, and they count in `m` like messages. So at `h = m = 2^128` the terms for
fresh points and for collisions are `2^-216` and `2^-220`, where that file has `2^-254`, and they reach `2^-94` near `m = 2^189`.

**The end term** is key-only forgery with all of `t` given. `Lattices` bounds it by ML-DSA-65's MLWE and SelfTargetMSIS. `Common/LowBits` bounds it by
forgery against the stock signer on ideal draws, with about `2^38` signing queries and a linear program, where Corollary 3 of proofs/key-only.md asks for `10^7`. No
theorem here joins that step, keys from seeds or a matrix from ExpandA to the bound. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile}

/-! ## One use -/
/-- What the calls of the vault have used: also the positions of each complete list under its coin, the latest complete list of an attempt, and the
attempts that passed, with their lists. -/
structure Used where
  made : Set Item := ∅
  (committed tossed tested : Set Name := ∅)
  masks : Name → Option (Name × Chal × Fp) := fun _ => none
  lists : Name → Option (List Position) := fun _ => none
  latest : Name → Name := 0
  passed : Set (Name × Name) := ∅
/-- Items are drawn once and before use. An attempt is committed once and tested once, a coin shows once, and a kit masks once. An item of an
earlier complete list stands there after a position that has passed. A verdict reads the number that its kit has shown, and comes in the latest
list of its attempt, after refusals at all earlier positions. -/
def Used.Allows (u : Used) : Ask p → Prop
  | .nonce a _ => .attempt a ∉ u.made
  | .kit κ _ => .kit κ ∉ u.made
  | .coin n => .coin n ∉ u.made
  | .commit a .. => .attempt a ∈ u.made ∧ a ∉ u.committed
  | .complete l => .coin l.coin ∈ u.made ∧ l.coin ∉ u.tossed ∧ l.items.Nodup ∧ ∀ x ∈ l.positions,
      x.attempt ∈ u.committed ∧ x.attempt ∉ u.tested ∧ .kit x.kit ∈ u.made ∧ u.masks x.kit = none ∧
      ∀ n, ∀ l' ∈ u.lists n, ∀ i : ℕ, ∀ y ∈ l'[i]?, y.attempt = x.attempt ∨ y.kit = x.kit → ∃ z ∈ l'.take i, (n, z.attempt) ∈ u.passed
  | .mask a κ c => a ∈ u.committed ∧ .kit κ ∈ u.made ∧ u.masks κ = none ∧ Fit c
  | .verdict a κ c D => a ∉ u.tested ∧ u.masks κ = some (a, c, D) ∧ ∃ l ∈ u.lists (u.latest a), ∃ i : ℕ, ∃ x ∈ l[i]?,
      x.attempt = a ∧ x.kit = κ ∧ ∀ z ∈ l.take i, z.attempt ∈ u.tested ∧ (u.latest a, z.attempt) ∉ u.passed
  | _ => True
def Used.note (u : Used) : (x : Ask p) → x.Reply → Used
  | .nonce a _, _ => { u with made := insert (.attempt a) u.made }
  | .kit κ _, _ => { u with made := insert (.kit κ) u.made }
  | .coin n, _ => { u with made := insert (.coin n) u.made }
  | .commit a .., _ => { u with committed := insert a u.committed }
  | .complete l, _ => { u with
      tossed := insert l.coin u.tossed, lists := update u.lists l.coin (some l.positions)
      latest := fun a => if .attempt a ∈ l.items then l.coin else u.latest a }
  | .mask a κ c, D => { u with masks := update u.masks κ (some (a, c, D)) }
  | .verdict a .., z => { u with tested := insert a u.tested, passed := if z = none then u.passed else insert (u.latest a, a) u.passed }
  | _, _ => u
/-- Each call of the vault on each path is allowed, whatever the replies are. -/
def Obeys {α : Type} : Code p α → Used → Prop
  | .ret _, _ => True
  | .draw _ k, u => ∀ b, Obeys (k b) u
  | .ask (.inl _) k, u => ∀ r, Obeys (k r) u
  | .ask (.inr x) k, u => u.Allows x ∧ ∀ r, Obeys (k r) (u.note x r)
/-- **One use** (what Lemma 2 (a) and (b) say of the calls). -/
def OneUse : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Obeys (around C C' Q A) {}

/-! ## Fresh points -/
/-- Under a uniform shift no value is a candidate with a chance over `2^-500`, and no two offsets give one candidate. -/
def Spread (A : Mat) : Prop := ∀ w : Moulin.Digits, (∀ w₁, (unif Plus).toOuterMeasure
    {y | ∃ k, Moulin.bucket (Moulin.offsetBy A (w + Moulin.phase (A.app (modq y.int))) k) = w₁} ≤ .ofReal (bits 500)) ∧
  Injective fun k => Moulin.bucket (Moulin.offsetBy A w k)
/-- **All but `2^-300` of the matrices spread the candidates** (Lemma 5 on two rounds). -/
def MostSpread : Prop := (unif Mat).toOuterMeasure {A | ¬ Spread A} ≤ .ofReal (bits 300)

/-! ## The theorem -/
/-- The adversary makes at most `h` calls of the hash and `m` other calls. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- The terms outside the power: bad matrices and bad values of SampleInBall, known errors, fresh points and coins, and the far end. -/
def Row.floor (r : Row) (Q h m : ℕ) : ℝ := let n : ℝ := h + 2 ^ 18 * (m + 1)
  bits 217 + bits 299 + (m + 1) * bits 333 + n * (m + 1) * bits 490 + 2 * Q * bits r.farBits
/-- The floor in three rounds, where the far end costs `2^-160`. -/
def floor (Q h m : ℕ) : ℝ := Row.three.floor Q h m
/-- Key-only forgery of stock ML-DSA-65 with `t` given, with the term for collisions. -/
def endTerm (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.nma65 true (forger C C' Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The theorem, for one key,** at the order 256. -/
def Unforgeable : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C C' Q A) ≤ floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** Beside the floor, the end term is raised by at most `0.19 + a/256` bits from `2^-a` on. The floor holds `2^-159` for each attempt. At `2^65`
attempts it is `2^-94`, and the loss at `a = 94` is 0.56 bit. The value `2^-128` lies above the floor only under `2^31` attempts, and `2^-192` does not from one attempt on. -/
def InNumbers : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C C' Q A) ≤ floor Q h m + 2 ^ (0.19 + a / 256) * max (endTerm C C' Q A h m) (bits a)
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other call of the adversary. The count is coarse:
only Commit, List and later steps call the hash. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C C' Q A k) (h + 544 * m)

end MoulinTables
