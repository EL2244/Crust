import LargeTables.Statement.Simulator
import MoulinTables.Statement.Claims
import MoulinTables.Statement.Lattices

/-! # Frazil for large groups: the theorem over the ideal steps

**Model.** The hash of FIPS 204 and H₊ are classical random oracles, and the seed and the matrix are uniform and apart from them. Corruption is static.
Key generation, the outputs of batches, Commit, the coin, the number and the release are ideal, digests are ideal, and the noise is drawn exactly. No
state is copied. The win is on a new message, for one key. One claim serves lists of one attempt (Theorem 4) and chains (the last clause of Proposition 5).

**Against proofs/frazil-large.md.** The term for collisions of μ stands under the power here. The terms for oracles read n = h + 2^18 (m + 1), for h calls of the hash
and m other moves, among them the calls of H₊, as for Frazil (`MoulinTables`). A guess of the coin is paid for each call that names a value of a coin.

At h = m = 2^128 the terms for fresh points and for collisions are 2^-216 and 2^-220.

**The end term** is key-only forgery with all of t given. ToLattices bounds it by ML-DSA-65's MLWE and by SelfTargetMSIS in the form with two calls of the hash.
Common/LowBits bounds it by forgery against the stock signer on ideal draws, with about 2^38 signing queries and a linear program, where Corollary 3 of proofs/key-only.md
asks for 10^7. Programs/Ends joins that step to the bounds for the whole protocol. No theorem here joins keys from seeds or a matrix from ExpandA. A message is *new* if no list on it is complete, which
takes T - f or more honest approvals. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit)
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile}

/-! ## One use -/
/-- What the calls of the vault have used: also the positions of each complete list under its coin, the latest complete list of an attempt, and the
attempts that passed, with their lists. -/
structure Used where
  made : Set Item := ∅
  (committed tossed tested : Set Name := ∅)
  numbers : Name → Option (Name × Chal × Long) := fun _ => none
  lists : Name → Option (List Position) := fun _ => none
  latest : Name → Name := 0
  passed : Set (Name × Name) := ∅
/-- Items are drawn once and before use. An attempt is committed once and tested once, a coin shows once, and a kit shows its number once. A kit stands
in one complete list. An attempt of an earlier complete list stands there after a position that has passed, so with no chain it stands in one complete list.
A verdict reads the number that its kit has shown, and comes in the latest list of its attempt, after refusals at all earlier positions. -/
def Used.Allows (u : Used) : Ask p → Prop
  | .nonce a => .attempt a ∉ u.made
  | .kit κ => .kit κ ∉ u.made
  | .coin n => .coin n ∉ u.made
  | .commit a .. => .attempt a ∈ u.made ∧ a ∉ u.committed
  | .complete l => .coin l.coin ∈ u.made ∧ l.coin ∉ u.tossed ∧ l.items.Nodup ∧ l.positions.length ≤ p.most ∧ ∀ x ∈ l.positions,
      x.attempt ∈ u.committed ∧ x.attempt ∉ u.tested ∧ .kit x.kit ∈ u.made ∧ ∀ n, ∀ l' ∈ u.lists n, ∀ i : ℕ, ∀ y ∈ l'[i]?,
        y.kit ≠ x.kit ∧ (y.attempt = x.attempt → ∃ z ∈ l'.take i, (n, z.attempt) ∈ u.passed)
  | .number a κ c => a ∈ u.committed ∧ .kit κ ∈ u.made ∧ u.numbers κ = none ∧ Fit c
  | .verdict a κ c D => a ∉ u.tested ∧ u.numbers κ = some (a, c, D) ∧ ∃ l ∈ u.lists (u.latest a), ∃ i : ℕ, ∃ x ∈ l[i]?,
      x.attempt = a ∧ x.kit = κ ∧ ∀ z ∈ l.take i, z.attempt ∈ u.tested ∧ (u.latest a, z.attempt) ∉ u.passed
  | _ => True
def Used.note (u : Used) : (x : Ask p) → x.Reply → Used
  | .nonce a, _ => { u with made := insert (.attempt a) u.made }
  | .kit κ, _ => { u with made := insert (.kit κ) u.made }
  | .coin n, _ => { u with made := insert (.coin n) u.made }
  | .commit a .., _ => { u with committed := insert a u.committed }
  | .complete l, _ => { u with
      tossed := insert l.coin u.tossed, lists := update u.lists l.coin (some l.positions)
      latest := fun a => if .attempt a ∈ l.items then l.coin else u.latest a }
  | .number a κ c, D => { u with numbers := update u.numbers κ (some (a, c, D)) }
  | .verdict a .., z => { u with tested := insert a u.tested, passed := if z = none then u.passed else insert (u.latest a, a) u.passed }
  | _, _ => u
/-- Each call of the vault on each path is allowed, whatever the replies are. -/
def Obeys {α : Type} : Code p α → Used → Prop
  | .ret _, _ => True
  | .draw _ k, u => ∀ b, Obeys (k b) u
  | .ask (.inl _) k, u => ∀ r, Obeys (k r) u
  | .ask (.inr x) k, u => u.Allows x ∧ ∀ r, Obeys (k r) (u.note x r)
/-- **One use** (what Lemma 2 and Proposition 5 say of the calls). -/
def OneUse : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α), p.Ok → #C ≤ p.f → Obeys (around C Q A) {}

/-! ## The theorem -/
/-- The adversary makes at most h calls of the hash and m other calls, and at most g of these name a value of a coin: calls of H₊ and requests of step 2. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m g : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m ∧
  Law.Calls (fun | .inr (.plus ..) | .inr (.number ..) => true | _ => false) A g
/-- The terms outside the power: bad matrices and bad values of SampleInBall, fresh points, a guess of a coin, and the far end. -/
def Profile.floor (p : Profile) (Q h m g : ℕ) : ℝ := let n : ℝ := h + 2 ^ 18 * (m + 1)
  bits 217 + bits 299 + n * (m + 1) * bits 490 + g * p.luck + 2 * Q * bits 166
/-- Key-only forgery of stock ML-DSA-65 with t given, with the term for collisions. -/
def endTerm (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.nma65 true (forger C Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **Theorem 4, for one key,** at the order 256, with one attempt a list or with chains. -/
def Unforgeable : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m g : ℕ),
  p.Ok → #C ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m g →
  Pr (game C Q A) ≤ p.floor Q h m g + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C Q A h m ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** Beside the floor, the end term is raised by at most 0.19 + a/256 bits from 2^-a on, which is 0.69 at a = 128 and 0.94 at a = 192. The
floor holds 2^-165 for each attempt, so 2^-100 at 2^65 attempts. The value 2^-128 lies above the floor only under 2^37 attempts and 2^128 calls
that name a coin of 256 bits, and 2^-192 does not from one attempt on. -/
def InNumbers : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m g : ℕ) (a : ℝ),
  p.Ok → #C ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m g →
  Pr (game C Q A) ≤ p.floor Q h m g + 2 ^ (0.19 + a / 256) * max (endTerm C Q A h m) (bits a)
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other call of the adversary. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m g : ℕ) (k : Public),
  A.Calls h m g → Law.Calls (fun _ => true) (forger C Q A k) (h + 544 * m)
/-- **The bound in numbers ends in the lattice problems,** at written solvers that run the forger once. Their running time and calls are not counted. -/
def ToLattices : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m g : ℕ) (a : ℝ),
  p.Ok → #C ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m g →
  Pr (game C Q A) ≤ p.floor Q h m g + 2 ^ (0.19 + a / 256) * max (MoulinTables.latticeTerm (forger C Q A) h m) (bits a)

end LargeTables
