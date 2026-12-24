import Refine.Graupel.Witness.Deploy
import Refine.Graupel.Proof.Keys
/-! # A share loads, and its erased forms do not -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

/-- At each size some share of party 1 in range loads, with zero bytes at its own place among the pair keys. The same share is refused
with the committee's hash zero, with the coin key zero, and with any one pair key zero. -/
def Loads : Prop := ∀ T N, 2 ≤ T → T ≤ N → N ≤ 128 → ∃ k : key.KeyShare, ShareOk k ∧ k.group.threshold.val = T ∧
  k.group.parties.val = N ∧ k.party.val = 1 ∧ let P := k.pair_keys.val.val
  let Reads (r : key.KeyShare) (Q : core.result.Result key.KeyShare Abort → Prop) :=
    ∃ x : Slice U8, bytes x.val = shareBytes r ∧ key.KeyShare.decode x ⦃ Q ⦄
  AllZero (P.take 32) ∧ Reads k (∃ k', · = .Ok k' ∧ shareBytes k' = shareBytes k) ∧
  Reads { k with committee := arr 64#usize 0 } (· = .Err .Malformed) ∧ Reads { k with coin_key := ⟨arr 32#usize 0⟩ } (· = .Err .Malformed) ∧
  ∀ j, 1 ≤ j → j < N → ∃ z, z.val = P.take (32 * j) ++ .replicate 32 0#u8 ++ P.drop (32 * (j + 1)) ∧
    Reads { k with pair_keys := ⟨z⟩ } (· = .Err .Malformed)

theorem share_fits {k : key.KeyShare} (h : ShareOk k) : (shareBytes k).length ≤ Usize.max := by
  have := (Keys.shareBytes_parts h (bytes_unbytes _).symm).2.2.1
  have := h.1.2.2
  rw [unbytes_length] at *
  exact fits (by omega)
theorem refused {k : key.KeyShare} (h : ShareOk k) (no : ¬ Unerased k) :
    ∃ x : Slice U8, bytes x.val = shareBytes k ∧ key.KeyShare.decode x ⦃ (· = .Err .Malformed) ⦄ := by
  refine ⟨slice _ (share_fits h), bytes_slice _ _, spec_mono (keys.2.2.2.2.2.1 _) ?_⟩
  rintro (k' | e) out
  · exact absurd (Keys.unerased_of_bytes out.1 h (out.2.2.trans (bytes_slice _ _)) out.2.1) no
  · rw [out.1]
theorem loads : Loads := fun T N h2 hT hN => by
  have val (n : ℕ) (h : n ≤ 128) : (unbyte (.ofNat 256 n)).val = n := by simp; omega
  have big := usize_big
  let k₀ := store ⟨0, T, N, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩, 0, 0, fun _ _ => 1⟩
  have t : k₀.group.threshold.val = T := val T (by omega)
  have n : k₀.group.parties.val = N := val _ hN
  have me : k₀.party.val = 1 := val 1 (by omega)
  have ok (z : alloc.vec.Vec U8) (lz : z.val.length = 32 * N) (c o) : ShareOk { k₀ with pair_keys := ⟨z⟩, coin_key := c, committee := o } :=
    ⟨by show 2 ≤ k₀.group.threshold.val ∧ k₀.group.threshold.val ≤ k₀.group.parties.val ∧ k₀.group.parties.val ≤ 128; omega, me.ge,
      by show k₀.party.val ≤ k₀.group.parties.val; omega, ⟨_, (limbs_of 15360 (by norm_num) _).choose_spec⟩, lz.trans (congrArg _ n.symm)⟩
  have flat (M : Usize) (b : Fin 256) (y) (m : y ∈ (arr M fun _ => b).val) : y.val = b.val := by
    simp only [arr, Array.from_val, unbytes, List.mem_map, List.mem_ofFn] at m
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := m
    simp
  have one (M : Usize) (h : 0 < M.val) : ¬ AllZero (arr M fun _ => 1).val := fun z =>
    have m : (arr M fun _ => 1).val ≠ [] := List.ne_nil_of_length_pos (by simpa using h)
    one_ne_zero ((flat _ 1 _ (List.head_mem m)).symm.trans (z _ (List.head_mem m)))
  let P : List U8 := .replicate 32 0#u8 ++ .replicate (32 * (N - 1)) 1#u8
  have lP : P.length = 32 * N := by simp only [P, List.length_append, List.length_replicate]; omega
  let v : alloc.vec.Vec U8 := .from P (by omega)
  have ev : v.val = P := alloc.vec.Vec.from_val _ _
  let k : key.KeyShare := { k₀ with pair_keys := ⟨v⟩, committee := arr 64#usize fun _ => 1 }
  have okk : ShareOk k := ok v (ev ▸ lP) _ _
  have whole : Unerased k := by
    refine ⟨one _ (by decide), one _ (by decide), fun j hj ne z => ?_⟩
    have hj : j < N := n ▸ hj
    have ne : j + 1 ≠ 1 := me ▸ ne
    have := z 1#u8 (by
      show _ ∈ (v.val.drop _).take _
      rw [ev, List.drop_append, List.drop_replicate, List.drop_replicate, List.length_replicate, show 32 - 32 * j = 0 by omega,
        List.replicate_zero, List.nil_append, List.take_replicate]
      exact List.mem_replicate.2 ⟨by omega, rfl⟩)
    simp at this
  refine ⟨k, okk, t, n, me, fun y m => ?_, ⟨slice _ (share_fits okk), bytes_slice _ _, spec_mono (keys.2.2.2.2.2.1 _) ?_⟩,
    refused (ok v (ev ▸ lP) _ _) fun d => d.1 (flat _ 0), refused (ok v (ev ▸ lP) _ _) fun d => d.2.1 (flat _ 0), fun j h1 hj => ?_⟩
  · rw [show k.pair_keys.val.val = P from ev, List.take_left' List.length_replicate] at m
    rw [(List.mem_replicate.1 m).2]; rfl
  · rintro (k' | e) out
    · exact ⟨k', rfl, out.2.2.trans (bytes_slice _ _)⟩
    · exact absurd (bytes_slice _ _).symm (out.2 k okk whole)
  · have l1 : (P.take (32 * j)).length = 32 * j := by rw [List.length_take]; omega
    have lz : (P.take (32 * j) ++ .replicate 32 0#u8 ++ P.drop (32 * (j + 1))).length = 32 * N := by
      simp only [List.length_append, l1, List.length_replicate, List.length_drop]; omega
    refine ⟨.from _ (by rw [lz]; omega), by rw [alloc.vec.Vec.from_val]; exact ev ▸ rfl,
      refused (ok _ (by rw [alloc.vec.Vec.from_val, lz]) _ _) fun d => d.2.2 j (by show j < k₀.group.parties.val; omega)
        (by show j + 1 ≠ k₀.party.val; omega) fun y m => ?_⟩
    simp only [alloc.vec.Vec.from_val] at m
    rw [List.append_assoc, List.drop_left' l1, List.take_left' List.length_replicate] at m
    rw [(List.mem_replicate.1 m).2]; rfl
end Refine.Graupel.Witness
