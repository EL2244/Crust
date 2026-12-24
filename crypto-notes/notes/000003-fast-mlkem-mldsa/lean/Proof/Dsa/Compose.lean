import Proof.Dsa.Meaning
/-!
# From the routines to the algorithms

Strings are given as functions of their indices. Each lemma takes the postconditions of calls and yields the precondition of a
later call or a result of FIPS 204.
-/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)
variable [π : Perm]

def upTo {α : Type} (n : Nat) (f : Nat → α) : List α := (List.range n).map f
def glued (n : Nat) (f : Nat → Bytes) : Bytes := (List.range n).flatMap f

/-- The bytes are entry (r, s) of ExpandA(ρ), for which six blocks suffice. -/
def Entry (ρ : Bytes) (r s : Nat) (b : Bytes) : Prop :=
  rejNTTPoly (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) = some (large b) ∧ (∀ k < 256, 0 ≤ (large b).at k ∧ (large b).at k < q) ∧
    256 ≤ (triples (take (shake128 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)) 1008)).length

/-- The bytes are entry n of ExpandS(ρ). -/
def Short (P : Params) (ρ : Bytes) (n : Nat) (b : Bytes) : Prop :=
  rejBoundedPoly P (ρ ++ integerToBytes n 2) = some (small b) ∧ Below (P.η + 1) (small b)

variable {π}

theorem mapM_range {α : Type} {f : Nat → Option α} {g : Nat → α} : ∀ {n : Nat}, (∀ i < n, f i = some (g i)) →
    (List.range n).mapM f = some (upTo n g)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_range fun i hi => h i (by omega)]
    simp [h n (by omega), upTo, List.range_succ]

variable [π]

def matrixOf (P : Params) (a : Nat → Nat → Bytes) : List (List Poly) := upTo P.k fun r => upTo P.l fun s => large (a r s)

variable {π}

theorem expandA_eq {P : Params} {ρ} {a : Nat → Nat → Bytes} (h : ∀ r < P.k, ∀ s < P.l, Entry ρ r s (a r s)) :
    expandA P ρ = some (matrixOf P a) := mapM_range fun r hr => mapM_range fun s hs => (h r hr s hs).1

variable {T : Target} {P : Params} {st : Nat}

theorem row_of {l : Nat} {a h : Nat → Bytes} {v : Nat → Poly} (rest : List Bytes)
    (ha : ∀ s < l, ∀ k < 256, 0 ≤ (large (a s)).at k ∧ (large (a s)).at k < q) (hh : ∀ s < l, T.Hat (h s) (v s)) :
    Row T l (upTo l a ++ upTo l h ++ rest) (upTo l v) ∧ matrix l (upTo l a ++ upTo l h ++ rest) = upTo l fun s => large (a s) := by
  have l1 : (upTo l a).length = l := by simp [upTo]
  have l2 : (upTo l h).length = l := by simp [upTo]
  rw [Row, matrix, List.append_assoc, List.take_left' l1, List.drop_left' l1, List.take_left' l2]
  refine ⟨⟨fun b hb => ?_, ?_⟩, by simp [upTo]⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb; exact ha s (List.mem_range.1 hs)
  · rw [upTo, upTo, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun s hs => hh s (List.mem_range.1 hs)

theorem after_row {l : Nat} (a h : Nat → Bytes) (rest : List Bytes) (j : Nat) :
    (upTo l a ++ upTo l h ++ rest)[2 * l + j]! = rest[j]! := by
  have : (upTo l a ++ upTo l h).length = 2 * l := by simp [upTo]; omega
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), this, Nat.add_sub_cancel_left]

theorem matrix_rows (a : Nat → Nat → Bytes) (v : List Poly) :
    matrixVectorNTT (matrixOf P a) (v.map ntt) = upTo P.k fun r => rowSum (upTo P.l fun s => large (a r s)) v := by
  simp [matrixVectorNTT, matrixOf, upTo, rowSum]

theorem eta_le (v : Valid P) : P.η ≤ 4 := by rcases v with rfl | rfl | rfl <;> decide

theorem Below.mono {m n : Nat} {f : Poly} (h : Below m f) (le : m ≤ n) : Below n f := fun k hk => Nat.lt_of_lt_of_le (h k hk) le

/-! ## Key generation -/

variable [π]

/-- What the calls of key generation give. s n is entry n of s₁, s₂. -/
structure Making (T : Target) (P : Params) (st : Nat) (ξ : Bytes) where
  (a : Nat → Nat → Bytes) (s packed hat t1 t0 junk : Nat → Bytes)
  entry : ∀ r < P.k, ∀ c < P.l, Entry ((H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128).take 32) r c (a r c)
  short : ∀ n < P.l + P.k, Short P (((H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128).drop 32).take 64) n (s n)
  pack : ∀ n < P.l + P.k, packed n = bitPack (small (s n)) P.η P.η
  ntt : ∀ j < P.l, T.Hat (hat j) (small (s j))
  row : ∀ i < P.k, (keyRow T st P).post (upTo P.l (a i) ++ upTo P.l hat ++ [s (P.l + i), junk i]) [t1 i, t0 i]

variable {π}

theorem keyRow_pre (v : Valid P) {a hat : Nat → Bytes} {f : Nat → Poly} {s2 j : Bytes}
    (ha : ∀ s < P.l, ∀ k < 256, 0 ≤ (large (a s)).at k ∧ (large (a s)).at k < q) (hh : ∀ s < P.l, T.Hat (hat s) (f s))
    (h2 : Below (P.η + 1) (small s2)) : (keyRow T st P).pre (upTo P.l a ++ upTo P.l hat ++ [s2, j]) :=
  ⟨⟨_, (row_of _ ha hh).1⟩, by
    rw [← Nat.add_zero (2 * P.l), after_row]; exact Below.mono h2 (by have := eta_le v; omega)⟩

theorem Making.result {ξ : Bytes} (m : Making T P st ξ) :
    let x := H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128
    let pk := x.take 32 ++ glued P.k m.t1
    keyGenInternal P ξ = some (pk, x.take 32 ++ x.drop 96 ++ H pk 64 ++ glued (P.l + P.k) m.packed ++ glued P.k m.t0) := by
  intro x pk
  have e : expandS P ((x.drop 32).take 64) = some (upTo P.l fun j => small (m.s j), upTo P.k fun i => small (m.s (P.l + i))) := by
    rw [expandS, mapM_range fun j hj => (m.short j (by omega)).1,
      mapM_range (g := fun i => small (m.s (P.l + i))) fun i hi => by rw [Nat.add_comm i]; exact (m.short _ (by omega)).1]; rfl
  have r := fun i (hi : i < P.k) =>
    have o := row_of (T := T) [m.s (P.l + i), m.junk i] (fun c hc => (m.entry i hi c hc).2.1) m.ntt
    (m.row i hi _ o.1).imp (fun h => by rw [o.2, ← Nat.add_zero (2 * P.l), after_row] at h; exact h)
      (fun h => by rw [o.2, ← Nat.add_zero (2 * P.l), after_row] at h; exact h)
  have flat {n : Nat} {f g : Nat → Bytes} (h : ∀ i < n, f i = g i) : (List.range n).flatMap f = (List.range n).flatMap g :=
    List.flatMap_congr fun i hi => h i (List.mem_range.1 hi)
  simp only [keyGenInternal, expandA_eq m.entry, x, e, Option.bind_eq_bind, Option.bind_some, matrix_rows]
  simp only [upTo, List.map_map, each2_range, each_range, pkEncode, skEncode, List.flatMap_map, Option.pure_def,
    Function.comp_def, List.getElem!_cons_zero] at r ⊢
  have p : pk = _ := congrArg (x.take 32 ++ ·) (flat fun i hi => (r i hi).1)
  simp only [x] at p
  rw [← p, glued, glued, List.range_add, List.flatMap_append, List.flatMap_map, flat (f := m.t0) fun i hi => (r i hi).2,
    flat (n := P.l) fun j hj => m.pack j (by omega), flat (n := P.k) fun i hi => m.pack (P.l + i) (by omega)]
  simp only [List.append_assoc]

/-! ## Verification -/

variable [π]

structure Checking (T : Target) (P : Params) (st : Nat) (pk μ σ : Bytes) where
  (a : Nat → Nat → Bytes) (hat t1 mask w1 : Nat → Bytes) (c : Bytes) (further : Nat → Nat) (ch : Poly)
  hints : unpackHints P.k P.ω (σ.drop (P.lam / 4 + P.l * zBytes P.γ1)) = some (upTo P.k fun i => little (mask i))
  entry : ∀ r < P.k, ∀ s < P.l, Entry (part pk 0 32) r s (a r s)
  z : ∀ j < P.l, T.Hat (hat j) (bitUnpack (part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1)
  ball : sampleInBall P (part σ 0 (P.lam / 4)) = some ch
  hc : T.C c ch
  ht : ∀ i < P.k, T.T1 (t1 i) (simpleBitUnpack (part pk (32 + 320 * i) 320) t1Max)
  row : ∀ i < P.k, (verifyRow T st P (further i)).post (mask i :: (upTo P.l (a i) ++ upTo P.l hat ++ [c, t1 i])) [w1 i]

variable {π}

theorem verifying {a hat : Nat → Bytes} {v : Nat → Poly} {m c t : Bytes} {ch t1 : Poly}
    (ha : ∀ s < P.l, ∀ k < 256, 0 ≤ (large (a s)).at k ∧ (large (a s)).at k < q) (hh : ∀ s < P.l, T.Hat (hat s) (v s))
    (hc : T.C c ch) (ht : T.T1 t t1) : Verifying T P (m :: (upTo P.l a ++ upTo P.l hat ++ [c, t])) (upTo P.l v) ch t1 :=
  ⟨(row_of _ ha hh).1, by rw [List.getElem!_cons_succ, ← Nat.add_zero (2 * P.l), after_row]; exact hc,
    by rw [List.getElem!_cons_succ, after_row]; exact ht⟩

theorem z_norm (v : Valid P) (z : Nat → Bytes) :
    normGe (upTo P.l fun j => bitUnpack (z j) (P.γ1 - 1) P.γ1) (P.γ1 - P.β) = false ↔
      ∀ j < P.l, Below (P.γ1 - P.β) (bitUnpack (z j) (P.γ1 - 1) P.γ1) := by
  rw [← Bool.not_eq_true, upTo, normGe_range]
  simp only [not_exists, not_and, Nat.not_le, Below]
  refine forall₂_congr fun j _ => forall₂_congr fun k hk => ?_
  have r := bitUnpack_range (z j) (P.γ1 - 1) P.γ1 hk
  have w : ((2 ^ bitlen (P.γ1 - 1 + P.γ1) : Nat) : Int) ≤ 2 ^ 20 ∧ P.γ1 ≤ 2 ^ 19 := by rcases v with rfl | rfl | rfl <;> decide
  rw [modPM_of_small rfl (by omega) (by omega)]

theorem Checking.rows {pk μ σ : Bytes} (m : Checking T P st pk μ σ) : ∀ i ∈ List.range P.k, m.w1 i = simpleBitPack (Poly.map2 (useHint P.γ2) (ofMask (little (m.mask i)))
      (nttInv (Poly.map2 (· - ·) (rowSum (upTo P.l fun s => large (m.a i s)) (upTo P.l fun j =>
        bitUnpack (part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1)) (multiplyNTT (ntt m.ch)
        (ntt ((simpleBitUnpack (part pk (32 + 320 * i) 320) t1Max).map (· * 2 ^ d))))))) (w1Max P) := fun i hi => by
    have hi := List.mem_range.1 hi
    have := m.row i hi _ _ _ (verifying (fun c hc => (m.entry i hi c hc).2.1) m.z m.hc (m.ht i hi))
    rw [List.drop_succ_cons, List.drop_zero, (row_of _ (fun c hc => (m.entry i hi c hc).2.1) m.z).2] at this
    exact this

/-- w₁ depends on the key and the signature only. -/
theorem Checking.same {pk μ μ' σ : Bytes} (m : Checking T P st pk μ σ) (n : Checking T P st pk μ' σ) : glued P.k m.w1 = glued P.k n.w1 :=
  List.flatMap_congr fun i hi => by
    have lt := List.mem_range.1 hi
    have a : upTo P.l (fun s => large (m.a i s)) = upTo P.l fun s => large (n.a i s) := List.map_congr_left fun s hs =>
      Option.some.inj ((m.entry i lt s (List.mem_range.1 hs)).1.symm.trans (n.entry i lt s (List.mem_range.1 hs)).1)
    rw [m.rows i hi, n.rows i hi, a, Option.some.inj (m.ball.symm.trans n.ball),
      List.map_inj_left.1 (Option.some.inj (m.hints.symm.trans n.hints)) i hi]

theorem Checking.result {pk μ σ : Bytes} (v : Valid P) (m : Checking T P st pk μ σ) :
    ∃ b, verifyMu P pk μ σ = some b ∧ (b = true ↔ (∀ j < P.l, Below (P.γ1 - P.β)
      (bitUnpack (part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1)) ∧
      part σ 0 (P.lam / 4) = H (μ ++ glued P.k m.w1) (P.lam / 4)) := by
  have r := m.rows
  have n := z_norm v fun j => part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)
  have e := List.flatMap_congr r
  simp only [verifyMu, pkDecode_eq, sigDecode_eq P σ (n := zBytes P.γ1) rfl, hintBitUnpack_eq, m.hints, Option.map_some, expandA_eq m.entry,
    m.ball, Option.bind_eq_bind, Option.bind_some, matrix_rows, Option.pure_def, glued, e]
  simp only [upTo, List.map_map, each_range, scalarVectorNTT, each2_range, w1Encode, List.flatMap_map, Function.comp_def] at n ⊢
  refine ⟨_, rfl, ?_⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', n, beq_iff_eq]
  rfl

/-- Malformed hints, or a z that is too large, make a signature invalid whatever else it holds. -/
theorem refused_hints {pk μ σ : Bytes} (h : unpackHints P.k P.ω (σ.drop (P.lam / 4 + P.l * zBytes P.γ1)) = none) :
    verifyMu P pk μ σ = some false := by
  simp only [verifyMu, sigDecode_eq P σ (n := zBytes P.γ1) rfl, hintBitUnpack_eq, h, Option.map_none]; rfl

theorem refused_z (v : Valid P) {pk μ σ : Bytes} {j : Nat} (hj : j < P.l)
    (h : ¬ Below (P.γ1 - P.β) (bitUnpack (part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)) (P.γ1 - 1) P.γ1)) :
    verifyMu P pk μ σ ≠ some true := by
  have n := mt (z_norm v fun j => part σ (P.lam / 4 + zBytes P.γ1 * j) (zBytes P.γ1)).1 fun a => h (a j hj)
  rw [Bool.not_eq_false, upTo] at n
  simp only [verifyMu, sigDecode_eq P σ (n := zBytes P.γ1) rfl, n]
  intro e
  split at e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    simp at e
  · cases e

/-! ## Signing -/

variable [π]

/-- What is known when the commitment of an attempt has been made. -/
structure Committed (T : Target) (P : Params) (st : Nat) (sk μ ρ : Bytes) (κ : Nat) where
  (a : Nat → Nat → Bytes) (mask hat w1 low : Nat → Bytes)
  inRange : ∀ n < P.l + P.k, Below (P.η + 1) (bitUnpack (part sk (128 + sBytes P.η * n) (sBytes P.η)) P.η P.η)
  entry : ∀ r < P.k, ∀ s < P.l, Entry (part sk 0 32) r s (a r s)
  hmask : ∀ j < P.l, mask j = H (ρ ++ integerToBytes (κ + j) 2) (zBytes P.γ1)
  ntt : ∀ j < P.l, T.Hat (hat j) (bitUnpack (mask j) (P.γ1 - 1) P.γ1)
  row : ∀ i < P.k, (commitRow T st P).post (upTo P.l (a i) ++ upTo P.l hat ++ []) [w1 i, low i]

/-- What is known when its challenge has been sampled as well. -/
structure Committing (T : Target) (P : Params) (st : Nat) (sk μ ρ : Bytes) (κ : Nat) extends Committed T P st sk μ ρ κ where
  os : List Nat
  ball : sampleInBall P (H (μ ++ glued P.k w1) (P.lam / 4)) = some (ofOffsets os)
  count : os.length = P.τ
  range : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512

namespace Committed
variable {sk μ ρ : Bytes} {κ : Nat} (m : Committed T P st sk μ ρ κ)

def y (j : Nat) : Poly := bitUnpack (m.mask j) (P.γ1 - 1) P.γ1
def w (i : Nat) : Poly := nttInv (rowSum (upTo P.l fun s => large (m.a i s)) (upTo P.l m.y))

variable {π}

theorem rows {i : Nat} (hi : i < P.k) : m.w1 i = simpleBitPack ((m.w i).map (highBits P.γ2)) (w1Max P) ∧
    T.Low P (m.low i) ((m.w i).map (lowBits P.γ2)) := by
  have o := row_of (T := T) [] (fun c hc => (m.entry i hi c hc).2.1) m.ntt
  have := m.row i hi _ o.1
  rw [o.2] at this
  exact this

theorem commitment : glued P.k m.w1 = w1Encode P ((List.range P.k).map fun i => (m.w i).map (highBits P.γ2)) := by
  rw [w1Encode, List.flatMap_map]
  exact List.flatMap_congr fun i hi => (m.rows (List.mem_range.1 hi)).1

theorem masks : expandMask P ρ κ = upTo P.l m.y := List.map_congr_left fun j hj => by rw [y, m.hmask j (List.mem_range.1 hj)]; rfl

theorem product : (matrixVectorNTT (matrixOf P m.a) ((expandMask P ρ κ).map Spec.Dsa.ntt)).map nttInv = (List.range P.k).map m.w := by
  rw [m.masks, matrix_rows, upTo, List.map_map]
  exact List.map_congr_left fun i _ => by rw [w, Function.comp]

end Committed

namespace Committing
variable {sk μ ρ : Bytes} {κ : Nat} (m : Committing T P st sk μ ρ κ)

def attempt (v : Valid P) : Attempt P (skDecode P sk) (matrixOf P m.a) μ ρ κ where
  s1 j := bitUnpack (part sk (128 + sBytes P.η * j) (sBytes P.η)) P.η P.η
  s2 i := bitUnpack (part sk (128 + sBytes P.η * (P.l + i)) (sBytes P.η)) P.η P.η
  t0 i := bitUnpack (part sk (128 + sBytes P.η * (P.l + P.k) + 416 * i) 416) 4095 4096
  y := m.y
  w := m.w
  os := m.os
  valid := v
  hs1 := by rw [skDecode_eq P sk (n := sBytes P.η) rfl]
  hs2 := by rw [skDecode_eq P sk (n := sBytes P.η) rfl]; simp only [Nat.mul_add, Nat.mul_comm P.l, Nat.add_assoc]
  ht0 := by rw [skDecode_eq P sk (n := sBytes P.η) rfl, Nat.mul_comm (P.l + P.k)]
  small1 j hj := m.inRange j (by omega)
  small2 i hi := m.inRange _ (by omega)
  small0 i _ k hk := by
    have := bitUnpack_range (part sk (128 + sBytes P.η * (P.l + P.k) + 416 * i) 416) 4095 4096 hk
    rw [show bitlen (4095 + 4096) = 13 by decide] at this; omega
  hy := m.masks
  smally j _ k hk := by
    have r := bitUnpack_range (m.mask j) (P.γ1 - 1) P.γ1 hk
    have w : 2 ^ bitlen (P.γ1 - 1 + P.γ1) = 2 * P.γ1 := by rcases v with rfl | rfl | rfl <;> decide
    rw [w] at r; rw [Committed.y]; omega
  hw := m.product
  ball := m.commitment ▸ m.ball
  count := m.count
  range := m.range

variable {π}

theorem low_small (v : Valid P) (i : Nat) : Below (P.γ2 + 1) ((m.w i).map (lowBits P.γ2)) := fun k hk => by
  have := decompose_range (m.attempt v).facts.1 ((m.w i).at k)
  rw [at_map _ _ hk]; omega

/-- The hint routine reads the high parts back from their bytes. -/
theorem high (v : Valid P) {i : Nat} (hi : i < P.k) : simpleBitUnpack (m.w1 i) (w1Max P) = (m.attempt v).high i := by
  rw [(m.rows hi).1]
  refine simpleBitUnpack_pack fun k hk => ?_
  have := decompose_range (m.attempt v).facts.1 ((m.w i).at k)
  rw [at_map _ _ hk, q_cast] at *
  rcases v with rfl | rfl | rfl
  · rw [show bitlen (w1Max mldsa44) = 6 by decide, show mldsa44.γ2 = 95232 by decide] at *; omega
  · rw [show bitlen (w1Max mldsa65) = 4 by decide, show mldsa65.γ2 = 261888 by decide] at *; omega
  · rw [show bitlen (w1Max mldsa87) = 4 by decide, show mldsa87.γ2 = 261888 by decide] at *; omega

theorem refused (v : Valid P) (h : ¬ ((m.attempt v).First ∧ (m.attempt v).Second)) :
    Spec.Dsa.attempt P (skDecode P sk) (matrixOf P m.a) μ ρ κ = some none := by
  rw [(m.attempt v).result, ite_eq_right h]

/-- z j and bits i are what the routines z and hint give. -/
theorem accepted (v : Valid P) {z bits : Nat → Bytes} (h : (m.attempt v).First ∧ (m.attempt v).Second)
    (hz : ∀ j < P.l, z j = bitPack ((m.attempt v).z j) (P.γ1 - 1) P.γ1)
    (hb : ∀ i < P.k, ofMask (little (bits i)) = (m.attempt v).h i) :
    Spec.Dsa.attempt P (skDecode P sk) (matrixOf P m.a) μ ρ κ = some (some
      (H (μ ++ glued P.k m.w1) (P.lam / 4) ++ glued P.l z ++ packHints P.ω (upTo P.k fun i => little (bits i)))) := by
  have e : (List.range P.k).map (m.attempt v).h = (upTo P.k fun i => little (bits i)).map ofMask := by
    rw [upTo, List.map_map]; exact List.map_congr_left fun i hi => (hb i (List.mem_range.1 hi)).symm
  have o := h.2.2
  rw [e, ones_ofMask] at o
  rw [(m.attempt v).result, ite_eq_left h, sigEncode, e, hintBitPack_eq P (by simp [upTo]) o, List.flatMap_map, m.commitment,
    glued, List.flatMap_congr fun j hj => hz j (List.mem_range.1 hj)]
  rfl

end Committing

variable {π}

theorem signMu_eq {sk μ rnd σ : Bytes} {a : Nat → Nat → Bytes} (entry : ∀ r < P.k, ∀ s < P.l, Entry (part sk 0 32) r s (a r s)) (n : Nat)
    (before : ∀ m < n, attempt P (skDecode P sk) (matrixOf P a) μ (H (part sk 32 32 ++ rnd ++ μ) 64) (m * P.l) = some none)
    (last : attempt P (skDecode P sk) (matrixOf P a) μ (H (part sk 32 32 ++ rnd ++ μ) 64) (n * P.l) = some (some σ)) :
    signMu P sk μ rnd = some σ := by
  have : expandA P (skDecode P sk).ρ = some (matrixOf P a) := expandA_eq entry
  rw [signMu, this]
  exact signLoop_eq n 0 (fun m hm => by rw [Nat.zero_add]; exact before m hm) (by rw [Nat.zero_add]; exact last)

end PQ.Dsa
