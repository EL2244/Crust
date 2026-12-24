import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRows
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Scan
/-! # The controls on the count, at the proved numbers -/
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Common Cost Numbers
open Cost.Data (code)
open MoulinMajority.Counted (Forgery.steps)
open MoulinMajority.Adaptive.Counted (Instance)
/-- At the example prices, a query of at most 2^15 bits has a price under 2^27. So by ScanFails no reduction that scans at such a query fits the numbers
from 2^27 moves on. From 2^67 committees on, with η up to 2^16 and κ and ζ up to 2^64, the numbers allow fewer than m (m - 1) / 2 steps for m falls. So by
WalkFails no reduction that walks fits them, and up to 2^72 committees this lies within the sizes of the bounds. These are 3 · 2^67 parties, far past the
2^32 of the tables. At B = 2^33 this control says nothing up to 2^65 committees (computed). -/
def Row : Prop := ∀ x y, Priced x y → ∀ i < 4, (∀ j < 5, ∀ ℓ ≤ 2 ^ 15, Forgery.steps y (c i) j ℓ < 2 ^ 27) ∧
  ∀ η ≤ 2 ^ 16, y.κ ≤ 2 ^ 64 → y.ζ ≤ 2 ^ 64 → ∀ m ≥ 2 ^ 67, x.M = m → spent (triosKit m) x y η (c i) < m * (m - 1) / 2
/-- A control inside the first row of the tables. At 2^64 moves, with η up to 2^16 and κ and ζ up to 2^64, no reduction that passes over all earlier moves
at each move fits the numbers. The adversary is brief, and a short program walks in this way. At 2^62 moves of 2^33 bits the part for each move pays for
such a pass, so the control says nothing there. -/
def WalkInRow : Prop := (∀ G (k : Kit G) x y, Priced x y → G.n ≤ 2 ^ 32 → width k ≤ 2 ^ 16 → x.M = 2 ^ 64 → ∀ η ≤ 2 ^ 16, y.κ ≤ 2 ^ 64 → y.ζ ≤ 2 ^ 64 →
    ∀ (xs : List (Call G)) (o : Win), xs.length = 2 ^ 64 → (∀ u ∈ xs, ¬ u.isOra ∧ (code u).size ≤ x.B) → (code o).size ≤ x.B →
    let A : Adversary G Win := fun _ => script o xs
    Brief x A ∧ (∀ j < 4, ∀ E M (i : Instance) (Q' : Type) (R' : Q' → Type) (α' : Type) [Data Q'] [∀ z, Data (R' z)] [Data α'] ρ,
      (∀ z, ∃ r : R' z, (code r).size ≤ ρ) → Walks R' E ρ M i xs → ¬ Timed k x y η E (c j) A M Instance R' α' ρ) ∧
    ∃ M : Reduction, M.size ≤ 2 ^ 9 ∧ ∀ E (i : Instance), Walks Hash E (2 ^ 14) M i xs) ∧
  ∀ j < 4, 2 ^ 62 * (2 ^ 62 - 1) / 2 ≤ (2 ^ 62 + 1) * bill ⟨2 ^ 62, 2 ^ 33, 0⟩ ⟨0, 0, 0, 0, 0⟩ 0 (c j) 24
/-- With η up to 2^16 and ζ up to 2^40, the numbers of the solver against ML-KEM allow fewer than n (n - 1) / 2 steps for n logged queries of at most 2^15
bits, from n = 2^62 on at a cap of 2^64 moves and from n = 2^66 on at 2^72. So by LogFails no solver that passes over its log at each logged query fits them.
With a cap of 0 moves this holds from 2^31 queries on among 3 parties and from 2^33 on among 128 (computed). -/
def LogRow : Prop := ∀ G (k : Kit G) x y, Priced x y → G.n ≤ 2 ^ 32 → width k ≤ 2 ^ 16 → ∀ η ≤ 2 ^ 16, y.ζ ≤ 2 ^ 40 → ∀ ℓ ≤ 2 ^ 15,
  ∀ a ∈ [(64, 62), (72, 66)], x.M ≤ 2 ^ a.1 → ∀ n ≥ 2 ^ a.2, Kem.spent k x y η Kem.Numbers.c n ℓ < n * (n - 1) / 2
theorem walk_in_row : WalkInRow := by
  refine ⟨fun G k x y p hn hw hM η hη hκ hζ xs o l hx ho => ⟨brief_script (by omega) (fun u m => (hx u m).2) ho, fun j hj E M i Q' R' α' _ _ _ ρ some w t => ?_,
    keeper G.n along, keeper_size (by omega) (by decide), fun E i => keeper_walks E (by omega) i xs⟩, by decide +kernel⟩
  have a := walk_costs some (Adaptive.Counted.Witness.sizes.1 i) (fun u m => (hx u m).1) w t.2
  have := (rows.1 G k x y hn hw 64 (by decide) hM.le).1 p η j hj
  have e : c j 32 ≤ 2 ^ 56 ∧ c j 33 ≤ 2 ^ 56 := by clear * - hj; revert j; decide +kernel
  have := Nat.mul_le_mul e.1 hκ; have := Nat.mul_le_mul e.2 hζ
  rw [l] at a; omega
theorem log_row : LogRow := fun G k x y p hn hw η hη hζ ℓ l a ha hM n h => by
  have := Nat.mul_le_mul_left n (Nat.sub_le_sub_right h 1)
  have := Kem.Numbers.rows.1 G k x y η p hn hw a.1 (by clear * - ha; revert a; decide) hM n ℓ l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> dsimp only at * <;> omega
theorem row : Row := fun x y ⟨hB, hσ, hγ, hg⟩ i hi => by
  refine ⟨fun j hj ℓ hℓ => lt_of_le_of_lt (b := Forgery.steps ⟨0, 0, 0, 2 ^ 18, 0⟩ (c i) j (2 ^ 15)) (by unfold Forgery.steps; gcongr) ?_, fun η hη hκ hζ m hm e => ?_⟩
  · clear hℓ; revert i j; decide +kernel
  let top (j : ℕ) := bill ⟨0, 2 ^ 33, 0⟩ ⟨2 ^ 24, 2 ^ 24, 0, 2 ^ 18, 0⟩ (2 ^ 16) (c i) j
  have le (j) : bill x y η (c i) j ≤ top j := by unfold top bill Adaptive.Counted.bill; gcongr
  have num : top 8 ≤ 2 ^ 100 ∧ top 16 ≤ 2 ^ 63 ∧ top 24 ≤ 2 ^ 63 ∧ top 40 ≤ 2 ^ 40 ∧ c i 32 ≤ 2 ^ 56 ∧ c i 33 ≤ 2 ^ 56 := by
    clear le; revert i; decide +kernel
  have : spent (triosKit m) x y η (c i) ≤ 2 ^ 100 + 3 * m * 2 ^ 63 + (m + 1) * (2 ^ 63 + 1 * 2 ^ 40) + 2 ^ 56 * 2 ^ 64 + 2 ^ 56 * 2 ^ 64 := by
    unfold spent; rw [e]
    gcongr
    exacts [(le _).trans num.1, le_rfl, (le _).trans num.2.1, (le _).trans num.2.2.1, trios_width m, (le _).trans num.2.2.2.1, num.2.2.2.2.1, num.2.2.2.2.2]
  have := Nat.mul_le_mul_left m (Nat.sub_le_sub_right hm 1)
  omega
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
