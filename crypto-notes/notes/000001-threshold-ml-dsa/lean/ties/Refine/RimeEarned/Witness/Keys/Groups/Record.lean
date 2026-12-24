import Refine.RimeEarned.Witness.Keys.Groups.Toy
import Refine.RimeEarned.Proof.FixedSet.Group
/-! # A record and a certificate that pass their tests, and parcels that are taken unless a draw fails -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Small
open Classical Rust Fips204 Finset Groups
open RimeCapped (first packed unpacked polys)
set_option maxRecDepth 100000

open Fips204.Witness Fips204.Twin in
theorem zero_check : (Fips204.Twin.matrix ml87 (.replicate 32 0) fun _ => true) = true := by decide +kernel
open Fips204.Witness Fips204.Twin in
theorem expands : ∃ A, expandA ml87 real Mldsa.used (Z 32) = some A := by
  obtain ⟨A, e, -⟩ := Twin.matrix_spec zero_check
  exact ⟨_, by rw [Z]; exact expandA_keeps _ _ _ (by simp [Bound.Le, bnd, Mldsa.used]) _ e⟩
theorem packed_congr {m n : ℕ} {u v : ℕ → ℤ} (h : ∀ p < 256 * n, u p = v p) : packed m n u = packed m n v := by
  rw [packed, packed, show polys n u = polys n v from Vector.ext fun l hl => Vector.ext fun t ht => by
    simp only [polys, Vector.getElem_ofFn]; exact h _ (by omega)]

/-! ## Records -/
/-- Coefficient c of each polynomial of t is 2^13 c, and a is the form of its low part. -/
def image (a p : ℕ) : ℤ := 8192 * (p % 256 : ℕ) + a
theorem unpacked_image {a p : ℕ} (ha : a ≤ 4096) (hp : p < 256 * 8) : unpacked 23 (packed 23 8 (image a)) p = image a p :=
  Sums.unpacked_packed hp fun p => by unfold image; omega
attribute [local irreducible] cd Hk Hx packed unpacked
variable (c : Bool)
def X : Record := ⟨D c, (D c).head ++ (Z 160 ++ packed 23 8 (image 4096))⟩
theorem head_length : (D c).head.length = 134 := by
  simp [Description.head, Description.did, didOf, zeros, show (D c).ρ = small from rfl, cd_length]
theorem X_length : (X c).bytes.length = 6182 := by simp [X, head_length, Sums.packed_length]
theorem reads : (D c).read (X c).bytes = .ok (X c) := by
  have e : (X c).bytes.drop 294 = packed 23 8 (image 4096) := by
    rw [X, ← List.append_assoc, List.drop_left' (by simp [head_length])]
  have t {r j : ℕ} (hr : r < 8) (hj : j < 256) : (X c).t₁ (256 * r + j) = j ∧ (X c).t₀ (256 * r + j) = 0 := by
    rw [Record.t₁, Record.t₀, e, unpacked_image le_rfl (by omega), image]; omega
  rw [Description.read, need_pos (p := _ = recordLen _) (X_length c), need_pos (p := List.take 134 (X c).bytes = (D c).head) (List.take_left' (head_length c))]
  show (need _ _ >>= _) = _
  rw [need_pos]; · rfl
  refine fun r (hr : r < 8) => ⟨fun j hj => ?_, ?_⟩
  · erw [(t hr hj).1, (t hr hj).2]; unfold q; omega
  · rw [card_image_of_injOn, card_range]; · omega
    intro a ha b hb h
    have := (t hr (mem_range.1 ha)).1.symm.trans (h.trans (t hr (mem_range.1 hb)).1)
    omega
theorem grouped (kid : Bytes) : ∃ g, (X c).group kid = .ok g := by
  obtain ⟨A, hA⟩ := expands
  have r : (X c).rho = Z 32 := by rw [Record.rho, X, show 262 = 134 + 128 from rfl, part_right _ _ (head_length c), part_zero _ (by omega)]
  rw [Record.group, r]
  exact ⟨_, congrArg (must .nobody · >>= _) hA⟩
theorem dealt_group : ∃ g, dealtGroup toy (D true).bytes (X true).name (X true).bytes = .ok g := by
  rw [dealtGroup, for_deal]
  simp only [bind, Except.bind, Description.named, reads, need_pos, pure, Except.pure]
  exact grouped ..
/-- The record of a run whose inner record is the one above. -/
def joint : Bytes := (D false).did ++ (Z 224 ++ packed 23 8 (image 0))
theorem did_length : (D c).did.length = 64 := first_length ..
theorem joint_length : joint.length = 6176 := by simp [joint, did_length, Sums.packed_length]
theorem inner : (D false).inner joint = .ok (X false) := by
  have e : joint.drop 288 = packed 23 8 (image 0) := by rw [joint, ← List.append_assoc, List.drop_left' (by simp [did_length])]
  have z {i k : ℕ} (h : i + k ≤ 224) : part joint (64 + i) k = Z k := by rw [joint, part_right _ _ (did_length _), part_zero _ h]
  have r : ∀ j < 256, 2 ^ 13 * (power2Round ((8192 * (j : ℕ) + (0 : ℕ) : ℤ) : Fq)).1 + 4096 - (power2Round ((8192 * (j : ℕ) + (0 : ℕ) : ℤ) : Fq)).2 =
    8192 * (j : ℕ) + (4096 : ℕ) := by decide +kernel
  rw [Description.inner, need_pos (p := _ = 288 + _) joint_length, e,
    need_pos fun p (hp : p < (D false).ρ.nP) => by rw [unpacked_image (by omega) hp, image]; unfold q; omega,
    need_pos (p := List.take 64 joint = (D false).did) (List.take_left' (did_length _)), z (i := 0) (by omega), z (i := 128) (by omega), z (i := 192) (by omega)]
  show (D false).read _ = _
  rw [← reads, X, List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_assoc (Z 64) (Z 32), ← List.append_assoc (Z 64),
    Z_append, Z_append]
  refine congrArg (fun y => (D false).read (_ ++ (_ ++ y))) (packed_congr (n := 8) fun p hp => ?_)
  rw [unpacked_image (by omega) hp]
  exact r _ (Nat.mod_lt _ (by omega))
theorem run_group : ∃ g, runGroup toy (D false).bytes (first (Hk "id" [joint]) 64) joint (Z (4627 * 19)) = .ok g := by
  rw [runGroup, for_runs]
  simp only [bind, Except.bind, Description.certified, inner, need_pos]
  rw [need_pos (p := _ = 4627 * (D false).ρ.N) (Z_length (4627 * 19)), need_pos]
  exacts [grouped .., fun _ _ => rfl]

/-! ## Parcels -/
def pairs : Bytes := (List.range 18).flatMap fun a => List.replicate 32 (.ofNat 256 (a + 1))
theorem pairs_length : pairs.length = 576 := by decide +kernel
theorem lengths : storeLen small = 10096 ∧ recordLen small = 6182 ∧ 32 * (small.N + seeds small) = 5504 := by decide +kernel
def parcelWith (s : Bytes) : Bytes := Z 1568 ++ ((X true).bytes ++ (s ++ Z 4627))
theorem take_with {i : ℕ} (dz s : Bytes) (hs : s.length = 10096) {host : Bytes} (hh : host ≠ zeros 32) :
    Receiver.take toy ⟨D true, i, dz⟩ (parcelWith s) host =
      match (do (X true).test i s; need (((X true).held i s).drawn = some ((X true).stored s)) .nobody
                pure ((X true).name, keyed toy host 2 ((X true).bytes ++ s)) : Except Why (Bytes × Bytes)) with
      | .ok y => .taken y.1 y.2 | .error w => .ended w := by
  have pad (a b n) : (D true).pad toy i a b n = Z n := (first_const 0 n).trans (Z_eq n)
  have l : (parcelWith s).length = 22473 := by simp [parcelWith, X_length, hs]
  rw [Receiver.take, if_neg hh, if_neg (not_not.2 ⟨by
    rw [l, show storeLen (D true).ρ = 10096 from lengths.1, show recordLen (D true).ρ = 6182 from lengths.2.1], rfl⟩), Receiver.opened]
  simp only [show storeLen (D true).ρ = 10096 from lengths.1, show recordLen (D true).ρ = 6182 from lengths.2.1, pad]
  rw [parcelWith, part_right _ _ (Z_length _), ← Nat.add_zero 6182, part_right _ _ (X_length _), part_left _ _ hs,
      ← Nat.add_zero 1568, part_right _ _ (Z_length _), part_left _ _ (X_length _), reads, xor_zero _ hs]
  rfl

def head' : Bytes := pairs ++ (Z 4928 ++ packed 20 7 (fun _ => 1))
theorem head'_length : head'.length = 9984 := by simp [head', pairs_length, Sums.packed_length]
def body' (v : Bytes) : Bytes := pairs ++ (Z 4928 ++ (packed 20 7 (fun _ => 1) ++ v))
def store' (i : ℕ) (v : Bytes) : Bytes := body' v ++ ((X true).tag i (body' v) ++ (X true).label i)
theorem split (i v) : store' i v = head' ++ (v ++ ((X true).tag i (body' v) ++ (X true).label i)) := by
  simp only [store', body', head', List.append_assoc]
theorem few : ∀ i < 19, (holding small (2 ^ i)).length ≤ 153 := by decide +kernel
/-- The seeds that the stores made by hand hold. -/
def seedsOf (i : ℕ) : Seeds := (X true).held i head'
theorem part_head (y : Bytes) {a : ℕ} (h : a + 32 ≤ 9984) : part (head' ++ y) a 32 = part head' a 32 := by
  rw [part, part, List.drop_append_of_le_length (by rw [head'_length]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, head'_length]; omega)]
theorem held_eq {i : ℕ} (h : i < 19) (v) : (X true).held i (store' i v) = seedsOf i := by
  rw [seedsOf, Record.held, Record.held, split]
  congr 1
  · exact part_head _ (show 32 * (19 - 1) + 32 ≤ 9984 by omega)
  · funext H
    have a : (holding small (2 ^ i)).idxOf H ≤ 153 := List.idxOf_le_length.trans (few i h)
    exact part_head _ (show 32 * (19 + (holding small (2 ^ i)).idxOf H) + 32 ≤ 9984 by omega)
theorem stored_eq (i) {v : Bytes} (hv : v.length = 64) : (X true).stored (store' i v) = v := by
  rw [Record.stored, show storeLen (X true).d.ρ = 10096 from lengths.1, split, show 10096 - 112 = 9984 + 0 from rfl,
    part_right _ _ head'_length, part_left _ _ hv]
theorem drawn_length {k : Seeds} {v} (e : k.drawn = some v) : v.length = 64 := by
  unfold Seeds.drawn at e
  obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact first_length ..
theorem tested' {i : ℕ} (h : i < 19) {v : Bytes} (hv : v.length = 64) : (X true).test i (store' i v) = .ok () := by
  have bl : (body' v).length = 10048 := by simp [body', pairs_length, Sums.packed_length, hv]
  have t : ((X true).tag i (body' v)).length = 32 := first_length ..
  have sl : (store' i v).length = 10096 := by simp [store', bl, Record.tag, Record.label, Record.name]
  have s {p : ℕ} (hp : p < 256 * 7) : (X true).share (store' i v) p = 1 := by
    rw [Record.share, show 32 * ((X true).d.ρ.N + seeds (X true).d.ρ) = 5504 from lengths.2.2, store', body', List.append_assoc, List.append_assoc, ← List.append_assoc pairs,
      List.drop_left' (by simp [pairs_length]), List.append_assoc, ← FixedSet.unpacked_take _ 4480 _ _ (by omega),
      List.take_left' (i := 4480) (Sums.packed_length 20 7 _), Sums.unpacked_packed hp fun _ => by omega]
  have p {a : ℕ} (ha : a < 18) : part (store' i v) (32 * a) 32 = List.replicate 32 (.ofNat 256 (a + 1)) := by
    rw [store', body', List.append_assoc, pairs, part_flatMap _ _ 32 (fun _ => List.length_replicate ..) _ a (by simpa), List.getElem_range]
  have d : ∀ a < 18, List.replicate 32 (Fin.ofNat 256 (a + 1)) ≠ zeros 32 ∧
    ∀ b < a, List.replicate 32 (Fin.ofNat 256 (a + 1)) ≠ List.replicate 32 (.ofNat 256 (b + 1)) := by decide +kernel
  rw [Record.test]
  simp only [show storeLen (X true).d.ρ = 10096 from lengths.1]
  rw [need_pos ⟨h, sl⟩, need_pos (by rw [store', ← List.append_assoc, List.drop_left' (by simp [bl, t])]),
    need_pos (by rw [store', List.take_left' bl, ← Nat.add_zero (10096 - 48), part_right _ _ bl, part_left _ _ t])]
  refine need_pos ⟨fun l (hl : l < 7) => ⟨fun j hj => by rw [s (by omega)]; decide, 0, by omega, by rw [s (by omega)]; decide⟩,
    fun a (ha : a < 18) => ⟨p ha ▸ (d a ha).1, fun b hb => ?_⟩⟩
  rw [p ha, p (by omega)]; exact (d a ha).2 b hb
theorem store'_length (i) {v : Bytes} (hv : v.length = 64) : (store' i v).length = 10096 := by
  simp [store', body', pairs_length, Sums.packed_length, hv, Record.tag, Record.label, Record.name]
/-- Some parcel is taken, unless a draw fails on some store that passes its tests. -/
theorem taken {i : ℕ} (h : i < 19) (dz : Bytes) {host : Bytes} (hh : host ≠ zeros 32) :
    (∃ parcel s, parcel.length = 22473 ∧ Receiver.take toy ⟨D true, i, dz⟩ parcel host = .taken (X true).name s) ∨
      ∃ store, (X true).test i store = .ok () ∧ ((X true).held i store).drawn = none := by
  cases e : (seedsOf i).drawn with
  | none => exact .inr ⟨store' i (Z 64), tested' h (Z_length _), by rw [held_eq h, e]⟩
  | some v =>
    have hv := drawn_length e
    refine .inl ⟨parcelWith (store' i v), keyed toy host 2 ((X true).bytes ++ store' i v), by simp [parcelWith, X_length, store'_length i hv], ?_⟩
    rw [take_with dz _ (store'_length i hv) hh, tested' h hv, held_eq h, stored_eq i hv, need_pos e]
    rfl
end Refine.RimeEarned.Witness.Keys.Small
