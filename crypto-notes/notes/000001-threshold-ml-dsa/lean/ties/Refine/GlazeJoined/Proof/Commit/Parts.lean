import Refine.GlazeJoined.Proof.Commit.Write
import Refine.GlazeJoined.Proof.Commit.Sent
/-! # The text of the prover in two parts -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized taggedF taggedN Rows.push)
open Fips204 (integerToBits bytesToBits)
attribute [local irreducible] Glaze.Runs

section
variable (H : Glaze.Hash) (S : Sizes) (ctx : Bytes) (pairs : List (ℕ × ℕ)) (c : Held) (off : ℕ → F) (laws : List Law) (l : String) (T : Bytes)
def mixAt (k : ℕ) : List F := (coeffs (S.degree + 1) (poly (c.sealed.masks.getD k []) +
  (laws.getD k 0).spread S.rows pairs (unit 17) (rowPoly S c.sealed off))).tail
def sumAt (y : F) (g : ℕ) : F := ∑ r ∈ range S.layer, y ^ r * c.sealed.column S g r
def maskedAt (y : F) : List F := (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
  ∑ r ∈ range S.layer, y ^ r * (c.sealed.more.getD (k * S.layer + r) []).getD t 0
/-- The steps up to the values at the points: the bits and the transcript. -/
def frontOf : Option (Option (List Bool × Bytes)) :=
  let q := (List.range S.mixes).map (mixAt S pairs c off laws)
  let T := T ++ q.flatMap (taggedF "polynomial")
  match least H l T "glaze-joined/points" 8 with
  | none => some none
  | some n => (points S (counted H l T "glaze-joined/points" n)).map fun e => some
    (bitsF q.flatten ++ integerToBits n 32 ++ bitsF (e.flatMap fun y => S.sent.map (sumAt S c y)) ++ bitsF (e.flatMap (maskedAt S c)),
      T ++ taggedN "counter" n ++ taggedF "values" (e.flatMap fun y => (List.range S.columns).map (sumAt S c y)) ++
        taggedF "masked values" (e.flatMap (maskedAt S c)))
def openedAt (p : ℕ) : List F := (List.range S.layers).flatMap fun k => (List.range 17).map fun r => eval (c.sealed.line S (k * S.layer + r)) (point p)
def sentNode : ℕ × ℕ → Bytes := fun (h, i) =>
  if h < 5 then grown H S (c.sealed.leaf H S ctx) h i else grown H S ((cut S.hash 512 c.cap)[·]!) (h - 5) i
def backOf (b : List Bool) : Option (Option (List Bool)) :=
  match least H l T "glaze-joined/positions" 14 with
  | none => some none
  | some n => (positions S (counted H l T "glaze-joined/positions" n)).map fun P => some
    (b ++ integerToBits n 32 ++ bitsF (P.flatMap (openedAt S c)) ++ bytesToBits ((wanted P).flatMap (sentNode H S ctx c)))
theorem finish_eq : finish H S ctx pairs c off laws l T = frontOf H S pairs c off laws l T >>= fun o => match o with
    | none => some none
    | some x => backOf H S ctx c l x.2 x.1 := by
  unfold finish frontOf
  dsimp only
  change (match least H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap _) _ 8 with | some n => _ | _ => _) = _
  cases least H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap (taggedF "polynomial")) "glaze-joined/points" 8 with
  | none => rfl
  | some n =>
    dsimp only
    change (points S (counted H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap _) _ n) >>= _) = _
    cases points S (counted H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap (taggedF "polynomial")) "glaze-joined/points" n) with
    | none => rfl
    | some e =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, backOf]
      generalize hT : T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap (taggedF "polynomial") ++ taggedN "counter" n ++
        taggedF "values" (e.flatMap fun y => (List.range S.columns).map (sumAt S c y)) ++ taggedF "masked values" (e.flatMap (maskedAt S c)) = U
      change (match least H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap (taggedF "polynomial") ++ taggedN "counter" n ++
        taggedF "values" (e.flatMap fun y => (List.range S.columns).map (sumAt S c y)) ++ taggedF "masked values" (e.flatMap (maskedAt S c))) _ 14 with
        | some n => (positions S (counted H l (T ++ ((List.range S.mixes).map (mixAt S pairs c off laws)).flatMap (taggedF "polynomial") ++
          taggedN "counter" _ ++ taggedF "values" (e.flatMap fun y => (List.range S.columns).map (sumAt S c y)) ++
          taggedF "masked values" (e.flatMap (maskedAt S c))) _ n)).bind _
        | _ => _) = _
      rw [hT]
      cases least H l U "glaze-joined/positions" 14 with
      | none => rfl
      | some n => exact (Option.map_eq_bind ..).symm
end
theorem flat_size {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun x m => h x (by simp [m])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, add_one_mul]; omega
theorem bits_length (x n : ℕ) : (integerToBits x n).length = n := by simp [integerToBits]
theorem front_size {H S pairs c off laws l T x} (f : Fine S) (h : frontOf H S pairs c off laws l T = some (some x)) :
    x.1.length ≤ 32 + 44 * (S.mixes * S.degree + S.points * (S.columns - S.mixes + S.layers * S.positions)) := by
  unfold frontOf at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have l := (points_good he).1
  have s : S.sent.length = S.columns - S.mixes := by rcases f with rfl | rfl | rfl | rfl <;> decide +kernel
  have a := flat_size (List.range S.mixes) (mixAt S pairs c off laws) S.degree fun _ _ => by simp [mixAt, coeffs]
  have b := flat_size e (fun y => S.sent.map (sumAt S c y)) (S.columns - S.mixes) fun _ _ => by simp [s]
  have d := flat_size e (maskedAt S c) (S.layers * S.positions) fun _ _ => by rw [maskedAt, flat_list]; simp
  rw [List.length_range, List.flatMap_def] at a
  simp only [List.length_append, bitsF_length, bits_length, mul_add, ← l]
  omega
theorem back_size {H S ctx c l T b u} (f : Fine S) (h : backOf H S ctx c l T b = some (some u)) :
    u.length ≤ b.length + 32 + 44 * (S.positions * S.layers * 17) + 8 * (S.mostNodes * S.hash) := by
  unfold backOf at h
  split at h
  · cases h
  obtain ⟨P, hP, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have g := positions_good hP
  have a := flat_size P (openedAt S c) (S.layers * 17) fun _ _ => by rw [openedAt, flat_list]; simp
  have size (leaf : ℕ → Bytes) (hl : ∀ i, (leaf i).length ≤ S.hash) (k i : ℕ) : (grown H S leaf k i).length ≤ S.hash := by
    cases k with
    | zero => exact hl i
    | succ k => exact (short_size ..).le
  have d := flat_size (wanted P) (sentNode H S ctx c) S.hash fun x _ => by
    unfold sentNode
    dsimp only
    split
    · exact size _ (fun i => (short_size ..).le) _ _
    · refine size _ (fun i => ?_) _ _
      by_cases q : i < 512
      · rw [cut_get _ _ _ _ q]; simp
      · rw [getElem!_neg _ _ (by simpa [cut] using q)]; exact Nat.zero_le _
  have := Nat.mul_le_mul_right S.hash (wanted_le S f P g)
  have e (y : Bytes) : (bytesToBits y).length = 8 * y.length := by simp [bytesToBits, integerToBits, List.length_flatMap, mul_comm]
  rw [g.1, ← mul_assoc] at a
  simp only [List.length_append, bitsF_length, bits_length, e]
  omega

end Refine.GlazeJoined
