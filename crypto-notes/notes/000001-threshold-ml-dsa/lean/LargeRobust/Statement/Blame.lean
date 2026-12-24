import SeedEngine.Statement.Points
import MoulinCores.Statement.Claims

/-! # Robust Frazil for large groups: the gate, the locks, decoding and figures

These claims stand apart from the game of Steps and enter no bound. They are the gate and the complaint of Lemma 1, apart from each other and in one run, the
openings under the locks in Lemma 2 (a), and the facts on polynomials in the proofs of Theorem 6 and Proposition 7 of proofs/tables-large-robust.md, on values
or on small models with ideal signatures and ideal preimages. The types fix one run, one tag and the order
of a pair, so no signature is replayed from elsewhere. No run of the protocol and no late party is stated. -/
noncomputable section
namespace LargeRobust
open Common SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (bits)

/-! ## The gate -/
/-- One run of pair keys: the key that j holds toward l, and the mark and the print that a key gives for a pair. Both read the lower number first. -/
structure Run (H L K M : Type) where (key : H → H → K) (mark : Sym2 H → L → K → M) (print : Sym2 H → K → M)
namespace Run
variable {H L K M : Type} (r : Run H L K M) (C : Set H)
/-- The mark of j toward l on a label. -/
def own (j l : H) (ℓ : L) : M := r.mark s(j, l) ℓ (r.key j l)
/-- Signatures are ideal: a string (signer, peer, label, mark) has a valid signature if its signer is corrupt, or it is the signer's own mark, as (G1) of
proofs/tables-large-robust.md forms it. -/
def Signed (j l : H) (ℓ : L) (m : M) : Prop := j ∈ C ∨ m = r.own j l ℓ
/-- (G2) of proofs/tables-large-robust.md: the holder j shows its key toward l on a signed mark of l that is not its own. -/
def Shows (j l : H) : Prop := ∃ ℓ m, r.Signed C l j ℓ m ∧ m ≠ r.own j l ℓ
/-- What comes to the coordinator for the ends j and l on one label: the subkeys' marks that both showed, the marks that they signed, and keys. -/
structure Case (K M : Type) where (shown signed : Bool → M) (key : Bool → Option K)
/-- The ends, by a bit. -/
def pair (j l : H) (b : Bool) : H := if b then j else l
/-- An honest end shows its subkey, signs its mark, and shows its key exactly if the marks differ. -/
def Follows (j l : H) (ℓ : L) (x : Case K M) : Prop := ∀ b, pair j l b ∉ C → let i := pair j l b; let i' := pair j l (!b)
  x.shown b = r.own i i' ℓ ∧ x.signed b = r.own i i' ℓ ∧ x.key b = if x.signed true ≠ x.signed false then some (r.key i i') else none
/-- The coordinator names an end whose signed mark is not that of its subkey, or is not given by a shown key that meets the print ν of the record. -/
def Names (j l : H) (ℓ : L) (ν : M) (x : Case K M) (b : Bool) : Prop :=
  x.signed b ≠ x.shown b ∨ x.signed true ≠ x.signed false ∧ ∃ b', ∃ k ∈ x.key b', r.print s(j, l) k = ν ∧ r.mark s(j, l) ℓ k ≠ x.signed b
end Run
/-- **The gate** of Lemma 1 in proofs/tables-large-robust.md. Let honest ends hold one key. Then no key of an honest pair is shown. Let the record hold the
print of each honest end, and let no other shown
key have this print. Then the gate names no honest end. If the shown subkeys differ in their marks, it names an end, unless both are corrupt and no shown key meets the print. -/
def Gate : Prop := ∀ (H L K M : Type) (r : Run H L K M) (C : Set H), (∀ j ∉ C, ∀ l ∉ C, r.key j l = r.key l j) →
  (∀ j ∉ C, ∀ l ∉ C, ¬ r.Shows C j l) ∧ ∀ j l ℓ ν (x : Run.Case K M), r.Follows C j l ℓ x →
    (∀ b, Run.pair j l b ∉ C → let k := r.key (Run.pair j l b) (Run.pair j l (!b)); ν = r.print s(j, l) k ∧ ∀ b', ∀ k' ∈ x.key b', r.print s(j, l) k' = ν → k' = k) →
    (∀ b, r.Names j l ℓ ν x b → Run.pair j l b ∈ C) ∧
    (x.shown true ≠ x.shown false → (j ∉ C ∨ l ∉ C ∨ ∃ b, ∃ k ∈ x.key b, r.print s(j, l) k = ν) → ∃ b, r.Names j l ℓ ν x b)
/-- **The complaint** of Lemma 1 in proofs/tables-large-robust.md. The receiver was given the sum of the MACs t l of the senders L, and shows subkeys k l. An
honest sender holds the subkey own l and has
sent its MAC on what the coordinator gave. If the sum fails under the shown subkeys, a single MAC fails, so this test does not name the receiver. A sender whose MAC fails and whose
mark is that of the shown subkey is corrupt, unless two subkeys have one mark. -/
def Complaint : Prop := ∀ (H K M A : Type) [AddCommMonoid A] (L : Finset H) (C : Set H) (mac : H → K → A) (mark : H → K → M) (own k : H → K) (t : H → A) (m : H → M),
  (∀ l ∉ C, t l = mac l (own l) ∧ m l = mark l (own l) ∧ (mark l (own l) = mark l (k l) → own l = k l)) →
  (∑ l ∈ L, t l ≠ ∑ l ∈ L, mac l (k l) → ∃ l ∈ L, t l ≠ mac l (k l)) ∧ ∀ l, t l ≠ mac l (k l) → m l = mark l (k l) → l ∈ C

/-! ## The locks -/
/-- What the honest preparers of one batch have done: who has locked once and twice, is set, is ready, and has opened the part a or x. -/
structure Locks (H : Type) where (first second set ready openA openX : Set H := ∅)
/-- A step of an honest preparer in L. A string of an honest preparer is known only after its lock, and its note stands in each view. So set and
ready wait for all of L by their tests. A party that has opened never locks. -/
inductive Locks.Step {H : Type} (L : Set H) (s : Locks H) : Locks H → Prop
  | first {j} : j ∈ L → j ∉ s.openX → Step L s { s with first := insert j s.first }
  | set {j} : j ∈ s.first → L ⊆ s.first → Step L s { s with set := insert j s.set }
  | second {j} : j ∈ s.set → j ∉ s.openX → Step L s { s with second := insert j s.second }
  | ready {j} : j ∈ s.second → L ⊆ s.second → Step L s { s with ready := insert j s.ready }
  /-- A party opens each part that it has not locked. -/
  | «open» {j} : j ∈ L → j ∉ s.second → Step L s { s with openX := insert j s.openX, openA := if j ∈ s.first then s.openA else insert j s.openA }
/-- **The openings** in Lemma 2 (a) of proofs/tables-large-robust.md. If an honest party is set, none has opened the part a or ever does, and if one is ready, the same holds for the part x. -/
def Locked : Prop := ∀ (H : Type) (L : Set H) (s : Locks H), Relation.ReflTransGen (Locks.Step L) {} s →
  (s.set.Nonempty → L ⊆ s.first ∧ s.openA = ∅) ∧ (s.ready.Nonempty → L ⊆ s.second ∧ s.openX = ∅)

/-! ## Decoding -/
/-- **Single wires.** Among N > 3f holders, a polynomial of degree f that meets N - f points is the true one, so a point that is off is that of a corrupt holder. The same
holds for 2f + 1 signed points that fit (Proposition 7 of proofs/tables-large-robust.md). -/
def Decodes : Prop := ∀ (N f : ℕ) (R : Type) [CommRing R] (π : Points (Fin N) R) (C G : Finset (Fin N)) (y : Fin N → R) (P T : R[X]), #C ≤ f → 2 * f < #G →
  P.natDegree ≤ f → T.natDegree ≤ f → (∀ j ∉ C, y j = T.eval (π.x j)) → (∀ j ∈ G, y j = P.eval (π.x j)) → P = T ∧ ∀ j, y j ≠ P.eval (π.x j) → j ∈ C
/-- **Candidates** (Theorem 6 (f) of proofs/tables-large-robust.md). A set of N - f or more holders whose points fit the degree d in each bundle, on other
polynomials than the true ones, holds
N - f - d or more corrupt ones. -/
def Candidates : Prop := ∀ (N f d : ℕ) (R ι : Type) [CommRing R] (π : Points (Fin N) R) (C G : Finset (Fin N)) (y : ι → Fin N → R) (P T : ι → R[X]), N - f ≤ #G →
  (∀ t, (P t).natDegree ≤ d ∧ (T t).natDegree ≤ d) → (∀ t, ∀ j ∉ C, y t j = (T t).eval (π.x j)) → (∀ t, ∀ j ∈ G, y t j = (P t).eval (π.x j)) → P ≠ T →
  N - f - d ≤ #(G ∩ C)
/-- **The figures.** With 2^128 calls and tested votes, fewer batches and check rings of 2^256 residues, the terms (4 h + v) 2^-256 and (2 h + b)/k for oracles,
which Theorem 5 of proofs/tables-large-robust.md adds, sum to under 2^-125.
The terms 2^N/q^12 up to 200 holders and 2/q^6 lie under 2^-75 and 2^-136. At 67 of 100 the bound (N - f)² > N d_z admits bundles of 8 and not of 16, and then
f - (N - f - d_z) is 6. -/
def Figures : Prop := (∀ h v b k : ℝ, 0 ≤ h → h ≤ 2 ^ 128 → v ≤ 2 ^ 128 → 0 ≤ b → b < 2 ^ 128 → 2 ^ 256 ≤ k → (4 * h + v) * bits 256 + (2 * h + b) / k < bits 125) ∧
  (2 : ℝ) ^ 200 / q ^ 12 < bits 75 ∧ (2 : ℝ) / q ^ 6 < bits 136 ∧ 100 * (33 + 8 - 1) < 67 ^ 2 ∧ ¬ 100 * (33 + 16 - 1) < 67 ^ 2 ∧ 33 - (67 - (33 + 8 - 1)) = 6

end LargeRobust
