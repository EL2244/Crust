import CallerProg.BaseSpecA
import Lang.KeccakProof
/-! Contracts of the hashes and of the tests on files. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Threshold.Lang.Kp Classical
variable (O : Oracle)

theorem and_bit {c : Nat} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (hc : c ≤ 1) (h : q ↔ c = 1 ∧ p) : c &&& bit p = bit q := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rw [bit_neg (p := q) (by simp [h])]; simp
  · by_cases k : p <;> simp [bit, h, k]
theorem c_sponge.spec (r d : Nat) (y a b : Vec) (hy : y.size = 64) (hr : r = 72 ∧ d = 6 ∨ r = 136 ∧ d = 31) : c_sponge.Does O [r, d] [y, a, b] fun _ out =>
    (out 0).toList = (List.range 64).map (Keccak.sponge r d (a.toList ++ b.toList)) ∧ Bnd (out 0) 256 := by
  have h0 : 0 < r ∧ r ≤ 200 := by omega
  have pos : ∀ (s : Keccak.State × Nat) (m : Bytes), s.2 < r → (Keccak.feed r s m).2 < r := fun s m h => by
    rw [Keccak.feed_pos s m h]; exact Nat.mod_lt _ h0.1
  vc_start
  vc_call sponge_absorb_does size_zeros h0.1 h0.2
  have p1 := pos (zeros 25, 0) a.toList h0.1
  rw [← h_sponge_absorb] at p1
  vc_call sponge_absorb_does sz_st p1 h0.2
  have p2 := pos _ b.toList p1
  rw [← h_sponge_absorb] at p2
  vc_call sponge_squeeze_does sz_st p2 h0.2 (by omega : y.size < 2 ^ 64)
  vc
  have e : out.toList = (List.range 64).map (Keccak.sponge r d (a.toList ++ b.toList)) := by
    rw [h_sponge_squeeze, h_sponge_absorb, h_sponge_absorb_0, ← Keccak.feed_append, hy]
    refine List.map_congr_left fun p _ => ?_
    unfold Keccak.sponge; simp only
    rw [Keccak.absorb_pad h0.1 (by rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide), Keccak.repeat_succ']; rfl
  refine ⟨e, bnd_of_mem fun x hx => ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 (e ▸ hx)
  exact Nat.mod_lt _ (by decide)
theorem c_sha3.spec (y a b : Vec) (hy : y.size = 64) :
    c_sha3.Does O [] [y, a, b] fun _ out => (out 0).toList = sha3 (a.toList ++ b.toList) ∧ Bnd (out 0) 256 := by
  vc_start; vc; exact sha3_eq _ ▸ h_c_sponge
theorem c_hmac.spec (y K m : Vec) (hy : y.size = 64) (hk : K.size = 64) (bk : Bnd K 256) :
    c_hmac.Does O [] [y, K, m] fun _ out => (out 0).toList = hmac K.toList m.toList ∧ Bnd (out 0) 256 := by
  have e0 : (splice (zeros 72) 0 K).toList = K.toList ++ List.replicate 8 0 := by
    rw [toList_splice (by simp; omega), toList_zeros, hk]; simp
  have b0 : Bnd (splice (zeros 72) 0 K) 256 := (Bnd.zeros (by decide)).splice bk
  have s0 : (splice (zeros 72) 0 K).size = 72 := by simp
  have mp : ∀ {a c : Vec} {f : Nat → Nat}, a.size = 72 → Is c 72 (fun j => f (rd a j)) → c.toList = a.toList.map f := fun h h' => by
    rw [h'.toList, toList_eq_map h, List.map_map]; rfl
  vc_start
  vc
  generalize splice (zeros 72) 0 K = z at *
  vc_for Fill k z (fun j => rd z j ^^^ 54) i
  · exact Fill.start
  · have := inv.here
    vc; exact inv.wr (by omega) (by rw [this])
  have i1 := inv.is sz_k
  have b1 : Bnd k 256 := i1.bnd (by decide) fun j _ => xor_lt (k := 8) rfl (b0 j) (by decide)
  vc
  vc_for Fill k k₀ (fun j => rd z j ^^^ 92) i
  · exact Fill.start
  · have := inv.here
    vc; exact inv.wr (by omega) (by rw [this, i1.2 i hi_i, Nat.xor_assoc]; rfl)
  vc
  refine ⟨?_, h_c_sha3.2⟩
  rw [h_c_sha3.1, h_c_sha3_0.1, mp (f := (· ^^^ 54)) s0 i1, mp (f := (· ^^^ 92)) s0 (inv.is sz_k), e0, hmac_eq (by simpa using hk)]
theorem c_closing.spec (k : Nat) (y b m : Vec) (hy : y.size = 64) (hm : m.size = ML) : c_closing.Does O [k] [y, b, m] fun _ out =>
    (out 0).toList = closing (if k = 1 then some m.toList else none) b.toList ∧ Bnd (out 0) 256 := by
  vc_start
  vc
  · exact ⟨by rw [if_pos hc, h_c_sha3.1, h_c_sha3_0.1, List.append_nil]; rfl, h_c_sha3.2⟩
  · exact ⟨by rw [if_neg hc, h_c_sha3.1, List.append_nil]; rfl, h_c_sha3.2⟩
theorem opened_iff {k : Option Bytes} {n : Nat} {f : Bytes} :
    opened k n f = some (f.take n) ↔ f.length = n + 64 ∧ f.drop n = closing k (f.take n) := by unfold opened; split <;> simp [*]
theorem opened_some {k : Option Bytes} {n : Nat} {f b : Bytes} (h : opened k n f = some b) : b = f.take n := by
  unfold opened at h; split at h <;> simp_all
theorem opened_short {k : Option Bytes} {n : Nat} {f : Bytes} (h : f.length ≠ n + 64) : opened k n f = none := if_neg fun e => h e.1
theorem c_whole.spec (n k : Nat) (f m : Vec) (hf : f.size = n + 64) (hm : m.size = ML) (bf : Bnd f 256) : c_whole.Does O [n, k] [f, m] fun r _ =>
    r = bit (opened (if k = 1 then some m.toList else none) n f.toList = some (f.toList.take n)) := by
  vc_start
  vc
  refine h_c_same.trans (bit_congr ?_)
  rw [opened_iff, drop_toList, take_toList, ← h_c_closing.1, hf, Nat.add_sub_cancel_left, ← vec_eq, length_toList']
  exact ⟨fun e => ⟨hf, e.symm⟩, fun e => e.2.symm⟩
theorem c_file.spec (o max : Nat) (pub : Vec) (h : o + 8 + max ≤ pub.size) (bp : Bnd pub 256) (hs : pub.size < 2 ^ 32) : c_file.Does O [o, max] [pub] fun r _ =>
    r ≤ max + 1 ∧ file pub.toList o max = if r = 0 then none else some (slice pub (o + 8) (r - 1)).toList := by
  vc_start
  vc
  vc_split
  all_goals vc
  · refine ⟨by omega, ?_⟩
    rw [file, cut_toList, ← h_c_num.1, if_neg (by omega), if_neg (by omega), if_neg (by decide), slice_zero]
  · refine ⟨by omega, ?_⟩
    rw [file, cut_toList, ← h_c_num.1]
    split
    · rfl
    · rw [if_pos (by omega), cut_toList]
theorem c_opens.spec (o n : Nat) (pub : Vec) (h : o + 72 + n ≤ pub.size) (hm : ML ≤ pub.size) (bp : Bnd pub 256) (hs : pub.size < 2 ^ 32) :
    c_opens.Does O [o, n] [pub] fun r _ => r ≤ 1 ∧
      (file pub.toList o (n + 64)).bind (opened none n) = if r = 1 then some (slice pub (o + 8) n).toList else none := by
  simp only [ML] at hm
  vc_start
  vc
  vc_split
  all_goals vc
  · refine ⟨h_c_whole ▸ bit_le, ?_⟩
    rw [file, cut_toList, ← h_c_num.1, if_neg (by omega), if_pos (by omega), hc, cut_toList, Option.bind_some, h_c_whole, if_neg (by decide : ¬ 0 = 1),
      show n + 65 - 1 = n + 64 from rfl, take_toList, slice_slice (by omega), Nat.add_zero]
    simp only [bit_eq_one]
    split
    · assumption
    · rename_i k
      refine Option.eq_none_iff_forall_ne_some.2 fun b hb => k ?_
      rw [hb, (opened_some hb), take_toList, slice_slice (by omega), Nat.add_zero]
  · refine ⟨by omega, ?_⟩
    rw [file, cut_toList, ← h_c_num.1, if_neg (by decide : ¬ 0 = 1)]
    split
    · rfl
    · rw [Option.bind_some, opened, if_neg]
      rintro ⟨k, -⟩
      split at k
      · rw [length_cut (by simp; omega)] at k; omega
      · simp at k
theorem c_bound.spec (o : Nat) (pub h : Vec) (ho : o + 136 ≤ pub.size) (hh : h.size = 64) (bp : Bnd pub 256) (bh : Bnd h 256) (hs : pub.size < 2 ^ 32) :
    c_bound.Does O [o] [pub, h] fun r _ => r = bit (Bound (file pub.toList o 128) h.toList) := by
  vc_start
  vc
  unfold Bound
  rw [h_c_opens.2, h_c_same]
  refine and_bit h_c_opens.1 ?_
  split <;> simp [*, Array.toList_inj]
theorem c_later.spec (o now : Nat) (pub : Vec) (ho : o + 80 ≤ pub.size) (bp : Bnd pub 256) (hs : pub.size < 2 ^ 32) :
    c_later.Does O [o, now] [pub] fun r _ => r = bit (Later (file pub.toList o 72) now) := by
  vc_start
  vc
  vc_split
  all_goals vc
  · have e : ∃ f, file pub.toList o 72 = some f := by rw [file, cut_toList, ← h_c_num_0.1, if_neg hc]; exact ⟨_, rfl⟩
    obtain ⟨f, e⟩ := e
    have k := h_c_opens.2
    rw [show 8 + 64 = 72 from rfl, e, Option.bind_some] at k
    unfold Later
    rw [hr, e]
    simp only [Option.mem_def, Option.some.injEq, forall_eq', k]
    refine and_bit h_c_opens.1 ?_
    split <;> simp [*]
  · refine (bit_pos ?_).symm
    unfold Later
    rw [file, cut_toList, ← h_c_num.1, if_pos (by omega)]; simp
end Threshold.CCode
