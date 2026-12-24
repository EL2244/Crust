import SpongeEnd.Reads
/-! The two games on ML-KEM over tables, against IND-CCA with one key and one ciphertext. -/
namespace Threshold.Moulin.Perm
open Skel E2E.RO E2E.AK Classical
open Lang (Oracle)

/-- The chance that decapsulation fails. -/
noncomputable def fails : Rat := tables.E fun O => let K := mlkemAt O; K.gen.E fun x => (K.enc x.1).Pr fun r => decide (K.dec x.2 r.1 ≠ r.2)
abbrev Cca := Oracle → Bytes → Bytes → Ky → Prog Bytes Ky Bool
/-- The sum of the mean advantages, one for each of k keys and r ciphertexts. -/
noncomputable def each (k r : Nat) (C : Nat → Nat → Cca) : Rat :=
  lsum (List.range k) fun u => lsum (List.range r) fun t => tables.E fun O => advCCA (mlkemAt O).toKem (C u t O)
/-- As Opened, for c calls (and q tests); each adversary decapsulates c times at most, and reads at most 250 (c + k) points more than D. -/
def Single (cca : (k r : Nat) → KemAt → Nat → Nat → Cca) : Prop :=
  ∀ k r c (D : KemAt), (∀ O, (D O).Budget (fun | .ek _ => 0 | _ => 1) c) →
    advKemAt k r D ≤ each k r (cca k r D) + k * r * (fails + (r + c) * (1 / 2 ^ 255)) + (k * r + 1) * (1 / 2 ^ 364) ∧
      ∀ u t e x y, (∀ O, (cca k r D u t O e x y).Budget (fun _ => 1) c) ∧
        ∀ v, Reads toQ ofA v D → Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) (cca k r D u t · e x y)
def SingleA (cca : (k r : Nat) → OpenAt → Nat → Nat → Cca) : Prop :=
  ∀ k r c q (D : OpenAt), (∀ O, (D O).Budget OQ.isUse c ∧ (D O).Budget OQ.isTest q) →
    advOpenAt k r D ≤ each k r (cca k r D) + k * r * (fails + (2 * c * (1 / 2 ^ 255) + q / 2 ^ 256)) + (k * r + 1) * (1 / 2 ^ 364) ∧
      ∀ u t e x y, (∀ O, (cca k r D u t O e x y).Budget (fun _ => 1) c) ∧
        ∀ v, Reads toO ofO v D → Reads (fun _ => id) (fun _ => id) (v + 250 * (c + k)) (cca k r D u t · e x y)
end Threshold.Moulin.Perm
