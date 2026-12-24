import Aggregate.Honest.Proof.Packed.Root
import Aggregate.Honest.Proof.Pairs
import Aggregate.Honest.Witness
import Fips204.Proof.Sample
import Fips204.Witness.Check

/-! # The rows of keys and streams, as packed numbers -/

namespace Aggregate.Honest.Packed
open Aggregate.Honest.Reg Fips204 Fips204.Pack
open Fips204.Twin (forceB forceB_eq allN allN_iff inttN zetasN val num num_eq piece piece_eq hashNum hashNum_eq)
open Common (Bytes)

/-- The numbers t hold the 37 rows of a key. -/
noncomputable def keyK (seated : Bool) (pk : Bytes) (t : List ℕ) : Bool := forceB pk fun pk => Twin.matrix ml65 (part pk 0 32) fun A =>
  now zetasN false fun Z => now (num pk) false fun N => now (hashNum pk 64) false fun tr =>
    allN 30 (fun c => now (inttN Z (A c)) false fun a => allN 256 fun u => val a u == dig 24 (t.getD c 0) u) &&
    allN 6 (fun c => now (piece N (32 + 320 * c) 320) false fun a => allN 256 fun u =>
      (8380417 - 8192 * dig 10 a u % 8380417) % 8380417 == dig 24 (t.getD (30 + c) 0) u) &&
    allN 256 fun u => (if u < 128 then (if seated then dig 8 tr (u / 2) >>> (4 * (u % 2)) % 16 else 16) else 0) == dig 24 (t.getD 36 0) u

theorem keyK_spec {seated pk t} (h : keyK seated pk t = true) : (matrix (pkDecode ml65 pk).1).isSome ∧
    ∀ c < 37, ∀ u < 256, ((keyRows seated pk).getD c #[]).getD u 0 = dig 24 (t.getD c 0) u := by
  rw [keyK, forceB_eq] at h
  obtain ⟨A, hA, h⟩ := Twin.matrix_spec h
  have e : matrix (pkDecode ml65 pk).1 = some (Twin.M 6 5 A) := by
    rewrite [show (pkDecode ml65 pk).1 = part pk 0 32 by rw [pkDecode_form], matrix_eq]
    exact expandA_keeps _ _ _ Witness.le_least _ hA
  simp only [now_eq, Bool.and_eq_true, allN_iff, beq_iff_eq, num_eq, piece_eq, hashNum_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [e]; rfl, fun c hc u hu => ?_⟩
  simp only [keyRows, e, Option.getD_some, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, hc, dif_pos]
  by_cases a : c < 30
  · rw [if_pos a, getD_map _ _ hu, ← h1 c a u hu, ← Twin.val_eq _ _ hu, Twin.P_intt]
    have e : (Twin.M 6 5 A)[Fin.ofNat 6 (c / 5)][Fin.ofNat 5 c] = Twin.P (A c) := by
      simp only [Twin.M, Fin.getElem_fin, Vector.getElem_ofFn, Twin.V_get, Fin.val_ofNat]
      exact congrArg (fun i => Twin.P (A i)) (by omega)
    rw [e]
  rw [if_neg a]
  by_cases b : c < 36
  · have := simpleBitUnpack_get (part pk (32 + 320 * (c - 30)) 320) (2 ^ (bitlen (Common.q - 1) - d) - 1) ⟨u, hu⟩
    rw [bitlens.2.1] at this
    have x := h2 (c - 30) (by omega) u hu
    rw [show 30 + (c - 30) = c by omega, dig_eq] at x
    rw [if_pos b, getD_map _ _ hu, ← x]
    simp only [Fin.getElem_fin] at this
    simp only [pkDecode, Fin.getElem_fin, Vector.getElem_ofFn, show 32 * (bitlen (Common.q - 1) - d) = 320 by decide +kernel, Fin.val_ofNat,
      show (c - 30) % 6 = c - 30 by omega, this, show ((Common.q : ℕ) : ℤ) = 8380417 from rfl]
    omega
  · obtain rfl : c = 36 := by omega
    rw [if_neg b, ← h3 u hu, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    by_cases a : u < 128
    · rw [dif_pos a, if_pos a, Option.getD_some, show dig 8 _ _ = _ from Twin.dig_byte _ _, ← Sample.squeeze_eq]
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    · rw [dif_neg a, if_neg a]; rfl

/-- The stream whose draws stand in numbers, 256 in each. The first values that it keeps pass f. -/
noncomputable def draw (parts : List ℕ) (i : ℕ) : ℕ := now (i / 256) 0 fun a => dig 48 (parts.getD a 0) (i % 256)
@[inherit_doc draw] noncomputable def stream (n : ℕ) (parts : List ℕ) : Fin n → Fin (2 ^ 48) := fun i => ⟨draw parts i, dig_lt _ _ _⟩
@[inherit_doc draw] noncomputable def streamK (n need : ℕ) (parts : List ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  walk f need (((List.range n).map fun i => draw parts i % 2 ^ 46).filter (· < Digest.P)) 0

theorem streamK_spec {n need parts f} (h : streamK n need parts f = true) : need ≤ (Digest.Family.keptIn (stream n parts)).length ∧
    ∀ j < need, f j ((Digest.Family.keptIn (stream n parts)).getD j 0) = true := by
  have e : (List.ofFn fun i : Fin n => (stream n parts i).val % 2 ^ 46) = (List.range n).map fun i => draw parts i % 2 ^ 46 :=
    List.ext_getElem (by simp) fun i _ _ => by simp [stream]
  simpa only [Digest.Family.keptIn, e, zero_add] using walk_spec h

/-- The numbers t hold the rows a. -/
def Holds (a : Array (Array ℕ)) (t : List ℕ) : Prop := ∀ c < 73, ∀ u < 256, (a.getD c #[]).getD u 0 = dig 24 (t.getD c 0) u

theorem Holds.at {l0 l1 : List (Array (Array ℕ))} {T0 T1 : List (List ℕ)} {n : ℕ} (h0 : ∀ s ≤ n, Holds (l0.getD s #[]) (T0.getD s []))
    (h1 : ∀ s ≤ n, Holds (l1.getD s #[]) (T1.getD s [])) :
    (∀ s ≤ n, ∀ c < 73, ∀ u < 256, Rows.at #[l0.toArray, l1.toArray] 0 s c u = rowAt T0 s c u) ∧
      ∀ s ≤ n, ∀ c < 73, ∀ u < 256, Rows.at #[l0.toArray, l1.toArray] 1 s c u = rowAt T1 s c u :=
  ⟨fun s hs c hc u hu => by simpa [Rows.at, rowAt, now_eq] using h0 s hs c hc u hu,
    fun s hs c hc u hu => by simpa [Rows.at, rowAt, now_eq] using h1 s hs c hc u hu⟩
theorem Holds.short {a t} {m : ℕ} (ha : a.size = m) (ht : t.length ≤ m) (h : ∀ c < m, ∀ u < 256, (a.getD c #[]).getD u 0 = dig 24 (t.getD c 0) u) :
    Holds a t := fun c _ u hu => by
  by_cases e : c < m
  · exact h c e u hu
  · rw [List.getD_eq_default _ _ (by omega), Array.getD_eq_getD_getElem? (xs := a), Array.getElem?_eq_none (by omega)]
    simp [dig_eq]
theorem Holds.append {a b : Array (Array ℕ)} {t} {m : ℕ} (ha : a.size = 37) (hb : b.size = m) (ht : t.length ≤ 37 + m)
    (h : ∀ c < 37, ∀ u < 256, (a.getD c #[]).getD u 0 = dig 24 (t.getD c 0) u)
    (h' : ∀ c < m, ∀ u < 256, (b.getD c #[]).getD u 0 = dig 24 (t.getD (37 + c) 0) u) : Holds (a ++ b) t :=
  .short (by rw [Array.size_append, ha, hb]) ht fun c hc u hu => by
    rw [Array.getD_eq_getD_getElem? (xs := a ++ b), Array.getElem?_append, ha]
    split_ifs with e
    · rw [← Array.getD_eq_getD_getElem?, h c e u hu]
    · rw [← Array.getD_eq_getD_getElem?, h' _ (by omega) u hu, show 37 + (c - 37) = c by omega]
theorem blank {t : List ℕ} (h : t.take 37 = List.replicate 37 0) : ∀ c < 37, ∀ u < 256,
    ((Array.replicate 37 (#[] : Array ℕ)).getD c #[]).getD u 0 = dig 24 (t.getD c 0) u := fun c hc u _ => by
  have := congrArg (·.getD c 0) h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, if_true, List.getElem?_replicate, Option.getD_some] at this
  simp [List.getD_eq_getElem?_getD, this, dig_eq, hc]

/-- Value i of a stream stands in row 37 + c at place u of both halves. -/
noncomputable def placed (t0 t1 : List ℕ) (c u x : ℕ) : Bool := now (37 + c) false fun c =>
  x % 8380417 == dig 24 (t0.getD c 0) u && x % 8257537 == dig 24 (t1.getD c 0) u
/-- The rows of the matrix of a stream, and of its pair. -/
noncomputable def matrixK (parts t0 t1 : List ℕ) : Bool :=
  streamK 9656 9216 parts fun i => placed t0 t1 (i / 256) (i % 256)
@[inherit_doc matrixK] noncomputable def pairK (parts t0 t1 : List ℕ) : Bool :=
  streamK 8600 8192 parts fun i => placed t0 t1 (i / 4096 * 16 + i % 16) (i % 4096 / 16)

theorem matrixK_spec {parts t0 t1} (h : matrixK parts t0 t1 = true) : let x := stream 9656 parts
    9216 ≤ (Digest.kept x).length ∧ ∀ c < 36, ∀ u < 256, ((streamRows 0 x).getD c #[]).getD u 0 = dig 24 (t0.getD (37 + c) 0) u ∧
      ((streamRows 1 x).getD c #[]).getD u 0 = dig 24 (t1.getD (37 + c) 0) u := by
  obtain ⟨a, b⟩ := streamK_spec h
  refine ⟨a, fun c hc u hu => ?_⟩
  have := b (256 * c + u) (by omega)
  simp only [placed, now_eq, Bool.and_eq_true, beq_iff_eq, show (256 * c + u) / 256 = c by omega, show (256 * c + u) % 256 = u by omega] at this
  simp only [streamRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hc, hu, dif_pos, Option.getD_some, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  exact this
theorem pairK_spec {parts t0 t1} (h : pairK parts t0 t1 = true) : let x := stream 8600 parts
    8192 ≤ (Digest.Family.keptIn x).length ∧ ∀ c < 32, ∀ u < 256, ((Pair.pairRows 0 x).getD c #[]).getD u 0 = dig 24 (t0.getD (37 + c) 0) u ∧
      ((Pair.pairRows 1 x).getD c #[]).getD u 0 = dig 24 (t1.getD (37 + c) 0) u := by
  obtain ⟨a, b⟩ := streamK_spec h
  refine ⟨a, fun c hc u hu => ?_⟩
  have := b (4096 * (c / 16) + 16 * u + c % 16) (by omega)
  simp only [placed, now_eq, Bool.and_eq_true, beq_iff_eq,
    show (4096 * (c / 16) + 16 * u + c % 16) / 4096 * 16 + (4096 * (c / 16) + 16 * u + c % 16) % 16 = c by omega,
    show (4096 * (c / 16) + 16 * u + c % 16) % 4096 / 16 = u by omega] at this
  simp only [Pair.pairRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hc, hu, dif_pos, Option.getD_some, List.getElem?_toArray,
    ← List.getD_eq_getElem?_getD]
  exact this

end Aggregate.Honest.Packed
