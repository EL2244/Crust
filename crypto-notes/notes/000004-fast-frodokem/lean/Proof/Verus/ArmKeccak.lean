import Spec.ArmStatements
import Proof.Verus.Keccak
import Proof.Verus.Products

/-! # The statements of the aarch64 sampler and Keccak routines give the Verus contracts -/

namespace FrodoAsm.Arm

open Verus Spec.Arm

variable {mc : List (BitVec 8)}

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- One list of regions is inside another. -/
scoped macro "among" "[" ts:term,* "]" : tactic =>
  `(tactic| simp [$[$ts:term],*, u8.region, u64.region, length_round_constants])

theorem sample_meets (h : sample_correct mc) (safe : sample_safe mc) : sample_contract mc := by
  intro _ ⟨x, len⟩ table pc sp ra mem ws hr
  obtain ⟨⟨h0, _⟩, h1, h2⟩ := hr.1
  simp only [Seq.len, u8.length_view] at h0 h1
  have ht := u8.length_view ⟨table, 24⟩ mem
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  refine ⟨call_correct_mono (h x table len (u8.view ⟨x, len⟩ mem) (u8.view ⟨table, 24⟩ mem) pc sp ra
      ⟨h0, h1⟩ hs) (List.subset_append_left _ _) ?_ ?_,
    call_safe_exists (safe.choose_spec x table len pc sp ra ⟨h0, h1⟩ hs)
      (List.subset_append_left _ _) (by among [ws, sample])⟩
  · rintro _ rfl
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    rw [← word_eq _ rfl (by rw [ht]; show _ ≤ 24; omega)]
    exact h2 i (by omega)
  · exact fun _ m hp => ⟨by simp only [Seq.len, u8.length_view], (samples_iff ht _ _).2 hp⟩

theorem squeeze_post [Unspecified] (form : Squeeze) {L : Nat} (hL : squeeze_lanes form = L)
    {stride blocks : BitVec 64} (h1 : 1 ≤ blocks.toNat) (h2 : 168 * blocks.toNat ≤ stride.toNat)
    {out st : BitVec 64} {m m' : Memory} {slen olen : Nat} (hs : slen = 25 * L)
    (ho : olen = L * stride.toNat)
    (h : ∀ r, r < L → Frodo.subrange (load_list out olen m') (r * stride.toNat)
      (r * stride.toNat + 168 * blocks.toNat) =
        Frodo.squeezed (Frodo.group (memory_words st slen m) r) 168 (168 * blocks.toNat)) :
    (squeeze_rows form ⟨out, olen⟩ stride ⟨st, slen⟩ blocks).ensures m m' := by
  refine ⟨by simp only [Seq.len, u8.length_view], ?_⟩
  rw [hL]
  refine forall_range.mpr fun r hr => ?_
  have hst : (u64.view ⟨st, slen⟩ m).length = slen := u64.length_view _ _
  have hout : (u8.view ⟨out, olen⟩ m').length = olen := u8.length_view _ _
  have hrow : r * stride.toNat + stride.toNat ≤ L * stride.toNat := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  have hg : 25 * r + 25 ≤ (u64.view ⟨st, slen⟩ m).length := by omega
  rw [subrange_eq _ (i := r * stride.toNat) (j := r * stride.toNat + 168 * blocks.toNat)
      (by rw [Int.natCast_mul]) (by rw [Int.natCast_add, Int.natCast_mul]; omega)
      (by omega) (by omega),
    group_eq _ rfl hg, asNat_eq (n := 168 * blocks.toNat) (by omega),
    squeezed_eq (s := Frodo.group _ r) (Frodo.length_subrange hg) (by omega) (by omega)]
  exact h r hr

theorem squeeze_meets (form : Squeeze) {k : Nat} (h : squeeze_correct mc (squeeze_lanes form) k)
    (safe : squeeze_safe mc (squeeze_lanes form) k) : squeeze_rows_contract mc form k := by
  intro _ ⟨out, olen⟩ stride ⟨st, slen⟩ blocks rc pc sp ra mem ws hr
  obtain ⟨⟨h1, _⟩, ⟨h2, h3⟩, h4, h5⟩ := hr.1
  simp only [Seq.len, u8.length_view, u64.length_view] at h4 h5
  obtain rfl : slen = 25 * squeeze_lanes form := by omega
  obtain rfl : olen = squeeze_lanes form * stride.toNat := by exact_mod_cast h5
  have hp : 8 * (25 * squeeze_lanes form) = 200 * squeeze_lanes form := by omega
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hs := separate_of_ready (ro := [(st, 200 * squeeze_lanes form), (rc, 192)]) hr (.refl _)
    (by among [squeeze_rows, hp])
  have h' := h out st rc stride.toNat blocks.toNat (u64.view ⟨st, 25 * squeeze_lanes form⟩ mem)
    pc sp ra ⟨h1, by omega, h3⟩ hs
  have safe' := safe.choose_spec out st rc stride.toNat blocks.toNat pc sp ra ⟨h1, by omega, h3⟩ hs
  simp only [ofNat_toNat] at h' safe'
  exact ⟨call_correct_mono h' (fun _ h => h) (fun _ hm => by subst hm; exact ⟨rfl, ht.1⟩)
      fun _ m hp => squeeze_post _ rfl h1 (by omega) rfl rfl hp,
    call_safe_exists safe' (fun _ h => h) (by among [ws, squeeze_rows, hp])⟩

theorem permute_meets {k : Nat} (h : keccak_correct mc k) (safe : keccak_safe mc k) :
    permute_contract mc k := by
  intro _ a rc pc sp ra mem ws hr
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hs := separate_of_ready hr (.refl _) (one_subset ht.2)
  exact ⟨call_correct_mono (h a rc (u64.view ⟨a, 25⟩ mem) pc sp ra hs)
      (fun _ h => h) (fun _ hm => by subst hm; exact ⟨rfl, ht.1⟩)
      fun _ m hp => hp.trans (keccak_p_eq (u64.length_view ⟨a, 25⟩ mem)).symm,
    call_safe_exists (safe.choose_spec a rc pc sp ra hs) (fun _ h => h)
      (by among [ws, kernel_permute])⟩

end FrodoAsm.Arm
