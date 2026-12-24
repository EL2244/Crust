import OnProgram.Ball
import OnProgram.FastBytes
/-! Contracts of the samplers. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream Pm.hat Pm.unhat
theorem uniform.spec (a s : Vec) (k : Nat) (ha : a.size = 256) (hs : s.size = 1008) (hb : Bnd s 256) (hk : k ≤ 336) :
    uniform.Does O [k] [a, s] fun r out => r = bit (256 ≤ (acc s k).length) ∧ (r = 1 → Is (out 0) 256 fun j => (acc s k).getD j 0) := by
  vc_start
  vc
  vc_for n ≤ 256 ∧ n ≤ (acc s t).length ∧ (n = 256 ∨ n = (acc s t).length) ∧ ∀ k, k < n → rd a k = (acc s t).getD k 0
  · simp [acc, *]
  · have e0 : rd (slice s (3 * t) 3) 0 = rd s (3 * t) := rd_slice_lt (by decide)
    have e1 : rd (slice s (3 * t) 3) 1 = rd s (3 * t + 1) := rd_slice_lt (by decide)
    have e2 : rd (slice s (3 * t) 3) 2 = rd s (3 * t + 2) := rd_slice_lt (by decide)
    have b0 := hb (3 * t)
    have b1 := hb (3 * t + 1)
    have b2 := hb (3 * t + 2)
    have bs : Bnd (slice s (3 * t) 3) 256 := hb.slice
    obtain ⟨i1, i2, i3, i4⟩ := inv
    vc
    · have hz' : z = rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7) := by omega
      rw [acc, ← hz', if_pos hc.1, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
      rw [getD_snoc, rd_wr]
      by_cases e : k = n_0
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; exact i4 k (by omega)
    · have hz' : z = rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7) := by omega
      rw [acc, ← hz']
      split
      · rw [List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
        rw [getD_snoc, if_neg (by omega)]; exact i4 k hk
      · exact ⟨i1, i2, i3, i4⟩
  · vc
    obtain ⟨i1, i2, i3, i4⟩ := inv
    exact ⟨eq_bit (fun h => by omega) fun h => by omega, fun h => ⟨sz_a, fun k hk => i4 k (by omega)⟩⟩
theorem acc_congr {a b : Vec} (t : Nat) (h : ∀ j, j < 3 * t → rd a j = rd b j) : acc a t = acc b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [acc, acc, ih fun j hj => h j (by omega), h _ (by omega), h (3 * t + 1) (by omega), h (3 * t + 2) (by omega)]
/-- The first 840 bytes give the first values of the stream. -/
theorem acc_first {s b : Vec} {x : Bytes} (hs : s.size = 1008) (h : b.toList = stream O .shake128 x 840) :
    ∃ r, Fips.coeffs (stream O .shake128 x 1008) = acc (splice s 0 b) 280 ++ r := by
  have sb : b.size = 840 := by rw [size_of_toList h, length_stream]
  have e := acc_coeffs (s := (stream O .shake128 x 1008).toArray) (Bnd.stream (List.toList_toArray ..)) 280 (by simp [length_stream])
  rw [← acc_congr (a := splice s 0 b) 280 fun j hj => by
    rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, rd_of_stream h (by omega), rd_toArray, getD_stream (by omega)]] at e
  exact ⟨_, e.symm⟩

theorem and_one {x y z : Nat} (h : z = x &&& y) (hx : x ≤ 1) (hy : y ≤ 1) : z ≤ 1 ∧ (z = 1 ↔ x = 1 ∧ y = 1) := by
  subst h
  match x, y, hx, hy with
  | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _ => decide
def FullA (ρ : Bytes) (m : Nat) : Prop := 256 ≤ (Fips.coeffs (stream O .shake128 (ρ ++ [m % 7, m / 7]) 1008)).length
theorem short_tab {α : Type} (n : Nat) (f : Nat → List α) : ¬ Short (tab n f) ↔ ∀ m, m < n → 256 ≤ (f m).length :=
  ⟨fun h m hm => Nat.le_of_not_lt fun c => h ⟨_, List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩, c⟩, fun h ⟨a, ha, c⟩ => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    exact Nat.not_le_of_lt c (h m (List.mem_range.1 hm))⟩
theorem short_rowsA (ρ : Bytes) : ¬ Short (rowsA O ρ) ↔ ∀ m, m < 56 → FullA O ρ m := by
  rw [rowsA, short_tab]
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  rw [List.length_take, FullA]; omega
attribute [local irreducible] Fips.coeffs

theorem row_ok {ρ l : Bytes} {r c x : Nat} {a : Vec} (hc : c < 7) (hP : ∃ u, Fips.coeffs (stream O .shake128 (ρ ++ [c, r]) 1008) = l ++ u)
    (h : x = bit (256 ≤ l.length) ∧ (x = 1 → Is a 256 fun j => l.getD j 0)) (hx : x = 1) :
    FullA O ρ (7 * r + c) ∧ ∀ n, 1792 * r + 256 * c ≤ n → n < 1792 * r + 256 * (c + 1) → rd a (n - 256 * (7 * r + c)) = entryA O ρ n := by
  obtain ⟨u, e⟩ := hP
  have k : 256 ≤ l.length := bit_eq_one.1 (h.1 ▸ hx)
  refine ⟨by rw [FullA, show (7 * r + c) % 7 = c by omega, show (7 * r + c) / 7 = r by omega, e, List.length_append]; omega,
    fun n h1 h2 => ?_⟩
  rw [(h.2 hx).2 _ (by omega), entryA, show n / 256 % 7 = c by omega, show n / 256 / 7 = r by omega,
    show n - 256 * (7 * r + c) = n % 256 by omega, e]
  show l.getD _ 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by omega)]

theorem expand.spec (A rho : Vec) (hA : A.size = 14336) (hr : rho.size = 32) :
    expand.Does O [] [A, rho] fun r out => r = bit (¬ Short (rowsA O rho.toList)) ∧ (r = 1 → IsA (out 0) (matA O rho.toList)) := by
  vc_start
  vc
  vc_for Bnd s 256 ∧ ok ≤ 1 ∧ (ok = 1 ↔ ∀ m, m < 7 * r → FullA O rho.toList m) ∧
    (ok = 1 → ∀ n, n < 1792 * r → rd A n = entryA O rho.toList n)
  · exact ⟨Bnd.zeros (by decide), by omega, ⟨fun _ m hm => by omega, fun _ => by omega⟩, fun _ n hn => by omega⟩
  · vc_for Bnd s 256 ∧ ok ≤ 1 ∧ (ok = 1 ↔ ∀ m, m < 7 * r + c → FullA O rho.toList m) ∧
      (ok = 1 → ∀ n, n < 1792 * r + 256 * c → rd A n = entryA O rho.toList n)
    · exact inv
    · obtain ⟨i0, i1, i2, i3⟩ := inv
      vc_step 3
      have hx := ‹_ = stream O .shake128 _ 840›
      rw [two_toList sz_ix] at hx
      have P := acc_first O sz_s hx
      vc_call uniform.spec O _ _ 280 (size_slice (by omega)) (by rw [size_splice]; exact sz_s) (i0.splice (Bnd.stream hx)) (by decide)
      have first := row_ok O hi_c P h_uniform
      have l1 : a ≤ 1 := h_uniform.1 ▸ bit_le
      clear h_uniform P
      vc_cut Bnd s 256 ∧ a ≤ 1 ∧ (a = 1 ↔ FullA O rho.toList (7 * r + c)) ∧
        (ok = 1 → ∀ n, n < 1792 * r + 256 * c → rd A n = entryA O rho.toList n) ∧
        (a = 1 → ∀ n, 1792 * r + 256 * c ≤ n → n < 1792 * r + 256 * (c + 1) → rd A n = entryA O rho.toList n)
      · vc
        · rw [acc_all bnd_s sz_s, xof_s, two_toList sz_ix] at h_uniform
          have second := row_ok O hi_c ⟨[], (List.append_nil _).symm⟩ h_uniform
          refine ⟨bnd_s, h_uniform.1 ▸ bit_le, ⟨fun h => (second h).1, fun h => ?_⟩, fun h n hn => ?_, fun h n h1 h2 => ?_⟩
          · rw [FullA, show (7 * r + c) % 7 = c by omega, show (7 * r + c) / 7 = r by omega] at h
            exact h_uniform.1.trans (bit_pos h)
          · rw [rd_splice_out (by omega), rd_splice_out (by omega)]; exact i3 h n hn
          · rw [rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega)]; exact (second h).2 n h1 h2
        · have a1 : a = 1 := by omega
          refine ⟨i0.splice (Bnd.stream hx), l1, ⟨fun h => (first h).1, fun _ => a1⟩, fun h n hn => ?_, fun h n h1 h2 => ?_⟩
          · rw [rd_splice_out (by omega)]; exact i3 h n hn
          · rw [rd_splice_in (by omega) (by omega) (by omega)]; exact (first h).2 n h1 h2
      · obtain ⟨c0, c1, c2, c3, c4⟩ := hcut
        vc
        obtain ⟨k1, k2⟩ := and_one hok i1 c1
        refine ⟨c0, k1, by rw [k2, ← Nat.add_assoc, forall_lt_succ', i2, c2], fun h n hn => ?_⟩
        by_cases e : n < 1792 * r + 256 * c
        · exact c3 (k2.1 h).1 n e
        · exact c4 (k2.1 h).2 n (by omega) hn
    · vc
      exact ⟨inv.1, inv.2.1, by rw [inv.2.2.1, Nat.mul_succ], fun h n hn => inv.2.2.2 h n (by omega)⟩
  · vc
    have e := inv.2.2.1.trans (short_rowsA O rho.toList).symm
    exact ⟨eq_bit e.2 fun h => by have := mt e.1 h; omega, fun h => isA_of O ⟨sz_A, inv.2.2.2 h⟩⟩

theorem maskO_eq (ρ : Bytes) (k n : Nat) (hn : n < 1792) : maskO O ρ k n =
    524288 - (Spec.unpack 20 (stream O .shake256 (ρ ++ [(k + n / 256) % 256, (k + n / 256) / 256]) 640) 0 (n % 256) : Nat) := by
  have b := Sig.Encode.block_of_flatMap (List.range 7) (fun r => stream O .shake256 (ρ ++ [(k + r) % 256, (k + r) / 256]) 640) 640
    (fun _ => length_stream ..) [] (n / 256) (by rw [List.length_range]; omega)
  rw [List.append_nil, List.getElem_range, List.flatMap_def] at b
  rw [maskO, unpacked, Fips.bitUnpack_eq, tab, show 0 + 32 * 20 * (n / 256) = n / 256 * 640 by omega, b, Sig.Encode.bitUnpack, Spec.unpack, List.drop_zero]

theorem mask.spec (y rho : Vec) (k : Nat) (hy : y.size = 1792) (hr : rho.size = 64) (hk : k ≤ 8192) :
    mask.Does O [k] [y, rho] fun _ out => Res (out 0) 1792 (maskO O rho.toList k) := by
  vc_start
  vc_for ∀ n, n < 256 * r → rd y n =
    Spec.unpack 20 (stream O .shake256 (rho.toList ++ [(k + n / 256) % 256, (k + n / 256) / 256]) 640) 0 (n % 256)
  · intro n hn; omega
  · vc
    intro n hn
    by_cases e : n < 256 * r
    · rw [rd_splice_out (by omega)]; exact inv n e
    · have z : (slice y (256 * r) 256).size = 256 := size_slice (by omega)
      rw [rd_splice_in (by omega) (by omega) (by omega), h_unpack20.1.2 _ (by omega), xof_b, two_toList sz_ix,
        show n / 256 = r by omega, show n - 256 * r = n % 256 by omega]
      congr 5 <;> omega
  · have b : Bnd y 8380417 := Bnd.of_lt (by decide) fun n hn => by
      rw [inv n (by omega)]; exact Nat.lt_trans (Pm.unpack_lt ..) (by decide)
    vc
    refine ⟨by omega, fun n hn => ?_⟩
    have l := Pm.unpack_lt (c := 20) (b := stream O .shake256 (rho.toList ++ [(k + n / 256) % 256, (k + n / 256) / 256]) 640) 0 (n % 256)
    show _ = (maskO O rho.toList k n % 8380417).toNat
    rw [h_ffrom.2 n (by omega), maskO_eq O _ _ _ hn]
    dsimp only
    rw [inv n (by omega)]
    omega
end MlDsa.PCode
