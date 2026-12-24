import Enrol.Statement.Deal

/-!
# Resharing by enrolled pads: what an adversary sees of one run

The old committee shares a secret `s` on `f(X) = s + a_1 X + ... + a_{T-1} X^{T-1}`, whose
higher coefficients are uniform coins. Each candidate `k` holds a pad `pad k j` for each old party
`j`. A run names a committee (a `Committee`), and each of its dealers posts its offsets for the members
outside the base.

**The view.** The adversary has *read* some places: an exposed old party shows its share and every
pad sent to it; an exposed candidate shows all of its pads; and a pair (old party `j`, candidate `k`)
is *open* when the pad of `k` to `j` is zero or known for another reason, such as a false ciphertext.
The view of a run is the shares of exposed old parties, the pads that are known, and all posted
offsets. False deals of exposed dealers and the adversary's own records are functions of this view
and of its choices, so they show it nothing more, and they are left out.

**What the view omits.** It holds nothing from signing, and no read of an honest share by another
protocol. So the claims are about a secret that only the resharing touches, and not about a key in
use: beside `T - 1` exposed old parties, one honest share read from outside gives the secret
(`Witness.Real.outsideReadFixes`). The first sharing has no public record here. The posts of the first
record (a dealer's offsets from pads to shares, or the values `y_j` after a key generation, as in
Lemma 0 of `proofs/enrolled-pads.md`) are not in the view.

**The adversary.** In `view` all pads are coins, also those of exposed candidates and open pairs,
and the committee, its base, the dealers and the reads are fixed in advance. `AdaptiveHides` lifts
both limits for the runs from one sharing: there the adversary sets the pads that it knows, and it
names committees, lets parties deal and reads places in stages, from what it has seen.

**Secrecy.** `SameLaw` says that each view comes from the same number of coin vectors under every
secret, so uniform coins give the view one distribution for all secrets. Its proofs use a shift,
as `proofs/enrolled-pads.md` does: a translation of the coins that keeps the view and moves the secret from `s` to
`s + w`. `LostShift`, `LostStep` and `PairPadsHide` write such shifts out. `Fixes` is the opposite: two
secrets that give the same view are equal. It says that the view determines the secret, and not how
to compute it, though here that is linear algebra.

**Which game.** The pads are ideal: values that the adversary does not see unless it reads them.
This is what remains after Game 6 in the proof of Theorem 2 of `proofs/enrolled-pads.md`, where the
pads of honest pairs enter only offsets and shares. It is not the ideal game of that theorem, which
draws each honest deal as a polynomial and posts no offsets. The steps from the real protocol (key
encapsulation, commitments, proofs, signatures on posts) to this state are not in Lean, nor is the
step from it to the ideal game. Theorem 2 is for static corruption, with at most `T - 1` corrupt
places in each committee and no open pair between honest places, so it covers fewer reads than this
model allows. Theorem 3 of that file, which bounds the distance under adaptive corruption, is not
modelled either.

The secret is one field element. A vector, such as a share of a key modulo a prime, is shared
coordinate by coordinate with coins of its own, and each claim applies to each coordinate.
-/

namespace Enrol

open Polynomial

variable {F P Q : Type*} [Field F] [DecidableEq P] [DecidableEq Q]

/-- The old committee: distinct nonzero points for its parties, and its threshold `T`. -/
structure Old (F P : Type*) [Field F] where
  /-- the point of each old party -/
  x : P → F
  x_inj : Function.Injective x
  x_ne : ∀ j, x j ≠ 0
  /-- the threshold: the sharing has degree below `T` -/
  T : ℕ
  one_le : 1 ≤ T

/-- The first sharing `s + a_1 X + ... + a_{T-1} X^{T-1}`. -/
noncomputable def Old.first (A : Old F P) (s : F) (a : Fin (A.T - 1) → F) : F[X] :=
  C s + ∑ m, C (a m) * X ^ (m.val + 1)

/-- The coins of a run: the higher coefficients of the first sharing, and one independent pad for
each candidate and old party. -/
abbrev Coins (A : Old F P) (Q : Type*) : Type _ := (Fin (A.T - 1) → F) × (Q → P → F)

/-- The places that the adversary has read. -/
structure Reads (P Q : Type*) where
  /-- exposed old parties: their shares and all pads sent to them are known -/
  old : Finset P
  /-- exposed candidates: all their pads are known -/
  new : Finset Q
  /-- for each old party, the candidates whose pad to it is zero or otherwise known -/
  opened : P → Finset Q

/-- Whether the pad of candidate `k` to old party `j` is known. -/
def Reads.knows (E : Reads P Q) (k : Q) (j : P) : Prop := j ∈ E.old ∨ k ∈ E.new ∨ k ∈ E.opened j

instance (E : Reads P Q) (k : Q) (j : P) : Decidable (E.knows k j) := by
  unfold Reads.knows; infer_instance

/-- The view of a run: shares of exposed old parties, known pads, and the offsets that each dealer
posts for the members outside the base. Entries that are not seen are zero. -/
abbrev View (F P Q : Type*) : Type _ := (P → F) × (Q → P → F) × (P → Q → F)

/-- The view of one run from the source sharing `f`, a polynomial: shares of exposed old parties,
known pads, and the offsets that each dealer posts for the members outside the base. Entries that
are not seen are zero. -/
noncomputable def runView (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (f : F[X]) (pad : Q → P → F) : View F P Q :=
  (fun j => if j ∈ E.old then f.eval (A.x j) else 0,
   fun k j => if E.knows k j then pad k j else 0,
   fun j k => if j ∈ dealers ∧ k ∈ com.members ∧ k ∉ com.B then offsetOf com A.x f pad j k else 0)

/-- The view of one run from the first sharing, under the secret `s`, the coefficients `a` and the
pads `pad`. -/
noncomputable def view (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (s : F) (a : Fin (A.T - 1) → F) (pad : Q → P → F) : View F P Q :=
  runView A com dealers E (A.first s a) pad

/-- `∏_{i ∈ S} (1 - X / pt i)`: for distinct nonzero points, the polynomial of degree `#S` with
value 1 at 0 and zeros at the points of `S`. -/
noncomputable def vanisher {ι : Type*} (S : Finset ι) (pt : ι → F) : F[X] :=
  ∏ i ∈ S, (1 - C (pt i)⁻¹ * X)

/-- The coefficients of `X, X^2, ..., X^d` of a polynomial. -/
def higher (d : ℕ) (g : F[X]) : Fin d → F := fun m => g.coeff (m.val + 1)

/-- The view fixes the secret: two secrets that give one view, under any coins, are equal. -/
def Fixes {Ω V : Type*} (see : F → Ω → V) : Prop := ∀ s s' ω ω', see s ω = see s' ω' → s = s'

open Classical in
/-- The view has one law for all secrets: each view comes from the same number of coin vectors
under any two secrets, so uniform coins give it the same chance. -/
def SameLaw {Ω V : Type*} [Fintype Ω] (see : F → Ω → V) : Prop :=
  ∀ s s' v, (Finset.univ.filter fun ω => see s ω = v).card
    = (Finset.univ.filter fun ω => see s' ω = v).card

end Enrol
