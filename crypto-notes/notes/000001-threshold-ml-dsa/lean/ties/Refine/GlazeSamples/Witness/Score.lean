import Refine.GlazeSamples.Proof.Witnessed
/-! # A witness passes -/
noncomputable section
namespace Refine.GlazeSamples.Score.Passes
open Glaze (F)
open GlazeJoined (low high)
open Val

def row : Numbers := ⟨1, 1, 8, 0, 2 ^ 28, 49⟩
def statement (score : F) : Input := ⟨[], [], 0, row, .ofFn fun i => if i.val < 49 then 1 else 0, [], [], (30, 2), fun _ => 1, score, fun _ => 5⟩
def leaf : GlazeLasting.Merged.Leaf := ⟨4000 :: .replicate 256 1, (1, 3), 2, fun _ => 3⟩
def kappa : List ℤ := 1 :: .replicate 127 0
def parts : List ℤ × List ℤ := ([512, 1], [7, 0])
theorem meets (score : F) (r : ℤ) : Meets (statement score) parts kappa leaf r ↔ (0 ≤ r ∧ r < 2 ^ 15) ∧
    ∀ p ∈ ([⟨plain 3, 0, 0⟩, ⟨[1, 4], 0, 16⟩, ⟨plain 7, 0, 0⟩, ⟨plain 4, 0, 0⟩, ⟨plain 8, 0, 0⟩, ⟨plain 8, 0, 0⟩, ⟨plain 10 ++ [450475], -1200000, 0⟩, ⟨plain 8, -2 ^ 15, 0⟩,
      ⟨plain 8, -2 ^ 15, 0⟩, ⟨plain 10, -2 ^ 19, 0⟩, ⟨plain 14 ++ [89478485], -2 ^ 28, 2⟩] : List Range).zip (vals (statement score) parts kappa leaf r), p.1.Holds p.2 := by
  rw [Meets, Base, show (statement score).row.slack = 2 ^ 28 from rfl, ranges, withBit_eq (top := 31) (n := 1) _ (by norm_num) (by norm_num),
    withBit_eq (n := 14) _ (by decide) (by decide)]
  have w : Within (leaf.a ++ kappa) := by unfold Within; decide +kernel
  have l : ∀ i, leaf.mu i + (statement score).lambda i * leaf.e = (statement score).link i := fun _ => show (3 : F) + 1 * 2 = 5 by norm_num
  simp only [w, l, and_true, implies_true, show leaf.j.1 < 32 ∧ leaf.j.2 < 32 by decide, true_and]; rfl

theorem form_two (a b : ℤ) (k x : List ℤ) : form [a, b] k x = k[0]! * (a * x[0]! + b * x[1]!) := by
  have z (i : ℕ) (h : 2 ≤ i) : [a, b][i]! = 0 := getElem!_neg _ _ (by simp; omega)
  rw [form, Finset.sum_eq_single 0 (fun t _ h => by rw [Finset.sum_eq_zero fun i _ => by rw [z _ (by omega), zero_mul], mul_zero]) (by simp),
    Finset.sum_eq_add_of_mem 0 1 (by simp) (by simp) (by simp) fun i _ h => by rw [z _ (by omega), zero_mul]]; rfl
theorem product (score : F) : kcT (statement score) kappa = .replicate 49 1 ++ .replicate 207 0 := by
  have one (i : ℕ) (h : i < 256) : (GlazeJoined.adjoined kappa)[i]! = if i = 0 then 1 else 0 := by
    have z (j : ℕ) (h : 0 < j) : kappa[j]! = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [kappa, List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [getElem!_pos _ i h, GlazeJoined.adjoined, Vector.getElem_ofFn]; dsimp only
    split_ifs <;> first | omega | (subst_vars; rfl) | rfl | exact z _ (by omega) | rw [z _ (by omega), neg_zero]
  refine List.ext_getElem (by simp [kcT, -List.reduceReplicate]) fun t h _ => ?_
  have ht : t < 256 := by simpa [kcT] using h
  simp only [kcT, Vector.getElem_toList]
  rw [Glaze.intProduct_get _ _ t ht, Finset.sum_eq_single t (fun e he n => by
    rw [Finset.mem_range] at he; unfold Mldsa.shifted; split <;> rw [one _ (by omega), if_neg (by omega)] <;> simp) (by simp [ht]), Mldsa.shifted, if_pos le_rfl, one _ (by omega),
    if_pos (by omega), mul_one, statement, getElem!_pos _ t ht, Vector.getElem_ofFn, List.getElem_append]
  simp only [List.length_replicate, List.getElem_replicate]; split <;> rfl

/-- **Some witness passes**, in a shell of the second table and with a rotation that is not zero. It fails below that shell and on a score past the slack. -/
theorem met : row.Taken ∧ let r : ℤ := 17816; let o : F := (2 - r * (31 + r) : ℤ)
    (witness (statement o) parts kappa leaf r).isSome ∧ witness (statement o) parts kappa leaf (r - 1) = none ∧ witness (statement (o + (2 ^ 28 + 1 : ℤ))) parts kappa leaf r = none := by
  refine ⟨by simp [row, Numbers.Taken], ?_⟩
  have ends : low[36]! = 17816 ∧ high[36]! = 17829 := by unfold low high glaze.tables.LOW glaze.tables.HIGH; constructor <;> decide +kernel
  have shell (o) : shellOf (statement o) leaf = 36 := rfl
  simp only [witness_eq, meets, Option.isSome_ite, ite_eq_right_iff, reduceCtorEq, imp_false]
  simp only [Range.Holds, vals, slackT, leftA, leftK, leftR, rest, room, both, f1, product, parts,
    form_two, shell, ends]
  decide +kernel

end Refine.GlazeSamples.Score.Passes
