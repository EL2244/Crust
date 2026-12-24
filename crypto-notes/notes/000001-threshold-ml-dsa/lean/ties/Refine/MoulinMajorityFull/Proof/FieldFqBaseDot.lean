import Refine.MoulinMajorityFull.Proof.FieldFqBasePow
import Refine.MoulinMajorityFull.Proof.Laws
open Common
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset moulin_majority_full

def natDot (a b : List field.Fq) (s e : ℕ) : ℕ := ∑ j ∈ Ico s e, (a.getD j 0#u32).val * (b.getD j 0#u32).val

theorem natDot_step (a b : List field.Fq) {s i : ℕ} (h : s ≤ i) :
    natDot a b s (i + 1) = natDot a b s i + (a.getD i 0#u32).val * (b.getD i 0#u32).val := by
  unfold natDot; rw [Finset.sum_Ico_succ_top h]

theorem natDot_le (a b : List field.Fq) (ha : ∀ x ∈ a, FqOk x) (hb : ∀ x ∈ b, FqOk x) (s i : ℕ)
    (hi : i ≤ a.length) (hi' : i ≤ b.length) : natDot a b s i ≤ (i - s) * (8380416 * 8380416) := by
  unfold natDot
  rw [← Nat.card_Ico s i, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hj' := (Finset.mem_Ico.1 hj).2
  have h1 : (a.getD j 0#u32).val < 8380417 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact ha _ (List.getElem_mem _)
  have h2 : (b.getD j 0#u32).val < 8380417 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hb _ (List.getElem_mem _)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem fq_dot_inner (a b : Slice field.Fq) (ha : ∀ x ∈ a.val, FqOk x) (hb : ∀ x ∈ b.val, FqOk x) (e s : Usize)
    (he : e.val ≤ a.val.length) (he' : e.val ≤ b.val.length) (hes : e.val - s.val ≤ 2 ^ 18)
    (sum : U64) (i : Usize) (hsi : s.val ≤ i.val) (hie : i.val ≤ e.val) (hsum : sum.val = natDot a.val b.val s.val i.val) :
    field.Fq.dot_loop0_loop0 a b e sum i ⦃ y => y.val = natDot a.val b.val s.val e.val ⦄ := by
  unfold field.Fq.dot_loop0_loop0
  refine loop.spec_decr_nat (fun x => e.val - x.2.val)
    (fun x => s.val ≤ x.2.val ∧ x.2.val ≤ e.val ∧ x.1.val = natDot a.val b.val s.val x.2.val) _ _ _ ?_ ⟨hsi, hie, hsum⟩
  rintro ⟨sum, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.Fq.dot_loop0_loop0.body
  split <;> rename_i hlt
  · have hl : i.val < e.val := by scalar_tac
    clear hlt
    step*
    have hf : f.val < 8380417 := by rw [f_post]; exact ha _ (List.getElem_mem _)
    have hf1 : f1.val < 8380417 := by rw [f1_post]; exact hb _ (List.getElem_mem _)
    have ef : a.val.getD i.val 0#u32 = f := by rw [f_post, List.getD_eq_getElem]
    have ef1 : b.val.getD i.val 0#u32 = f1 := by rw [f1_post, List.getD_eq_getElem]
    have ei1 : i1.val = f.val := by rw [i1_post, UScalar.cast_val_eq]; simp; omega
    have ei2 : i2.val = f1.val := by rw [i2_post, UScalar.cast_val_eq]; simp; omega
    have bound := natDot_le a.val b.val ha hb s.val i.val (by omega) (by omega)
    have hprod : i3.val ≤ 8380416 * 8380416 := by rw [i3_post, ei1, ei2]; exact Nat.mul_le_mul (by omega) (by omega)
    have esum : sum1.val = sum.val + i3.val := by
      rw [sum1_post]; simp [core.num.U64.wrapping_add_val_eq, U64.size, U64.numBits]; omega
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [esum, h3, i4_post, natDot_step _ _ h1, i3_post, ei1, ei2, ef, ef1]
  · have hl : e.val ≤ i.val := by scalar_tac
    clear hlt
    simp only [spec_ok]
    rw [show e.val = i.val by omega]; exact h3

theorem fq_block : field.Fq.dot.BLOCK ⦃ r => r.val = 262144 ⦄ := by
  unfold field.Fq.dot.BLOCK
  have hn := System.Platform.numBits_eq
  step*
  · rcases hn with h | h <;> simp [h]
  · rcases hn with h | h <;> simp [Usize.size, Usize.numBits, h] at r_post <;> omega

theorem natDot_split (a b : List field.Fq) {s m e : ℕ} (h1 : s ≤ m) (h2 : m ≤ e) :
    natDot a b s e = natDot a b s m + natDot a b m e := by
  unfold natDot; rw [Finset.sum_Ico_consecutive _ h1 h2]

theorem fq_dot_outer (a b : Slice field.Fq) (ha : ∀ x ∈ a.val, FqOk x) (hb : ∀ x ∈ b.val, FqOk x) (count : Usize)
    (hc : count.val = min a.val.length b.val.length) (whole : field.Fq) (start : Usize) (hw : FqOk whole)
    (hs : start.val ≤ count.val) (hv : fqOf whole = (natDot a.val b.val 0 start.val : Fq)) :
    field.Fq.dot_loop0 a b count whole start ⦃ y => FqOk y ∧ fqOf y = (natDot a.val b.val 0 count.val : Fq) ⦄ := by
  unfold field.Fq.dot_loop0
  refine loop.spec_decr_nat (fun x => count.val - x.2.val)
    (fun x => FqOk x.1 ∧ x.2.val ≤ count.val ∧ fqOf x.1 = (natDot a.val b.val 0 x.2.val : Fq)) _ _ _ ?_ ⟨hw, hs, hv⟩
  rintro ⟨whole, start⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.Fq.dot_loop0.body
  split <;> rename_i hlt
  · have hl : start.val < count.val := by scalar_tac
    clear hlt
    obtain ⟨bv, hbe, hbv⟩ := spec_imp_exists fq_block
    have hin : ∀ en : Usize, start.val < en.val → en.val ≤ count.val → en.val - start.val ≤ 2 ^ 18 →
        field.Fq.dot_loop0_loop0 a b en 0#u64 start ⦃ y => y.val = natDot a.val b.val start.val en.val ⦄ :=
      fun en e1 e2 e3 => fq_dot_inner a b ha hb en start (by omega) (by omega) e3 0#u64 start le_rfl (by omega)
        (by simp [natDot])
    have hred := fq_reduce_spec'
    have hadd := fq_add_spec'
    rw [hbe]
    step as ⟨i, hi, _⟩
    split <;> rename_i hgt
    · have hg : i.val > bv.val := by scalar_tac
      clear hgt
      step*
      · omega
      refine ⟨whole1_post, by omega, ?_, by omega⟩
      rw [whole1_post1, h3, f_post1, sum_post, natDot_split _ _ (Nat.zero_le _) (show start.val ≤ «end».val by omega)]
      push_cast; ring
    · have hg : i.val ≤ bv.val := by scalar_tac
      clear hgt
      step*
      refine ⟨whole1_post, le_rfl, ?_, by omega⟩
      rw [whole1_post1, h3, f_post1, sum_post, natDot_split _ _ (Nat.zero_le _) h2]
      push_cast; ring
  · have hl : count.val ≤ start.val := by scalar_tac
    clear hlt
    simp only [spec_ok]
    rw [show count.val = start.val by omega]; exact ⟨h1, h3⟩

theorem fq_shorter (a b : Slice field.Fq) : field.shorter a b ⦃ r => r.val = min a.val.length b.val.length ⦄ := by
  unfold field.shorter
  dsimp only
  split <;> rename_i h <;> simp only [spec_ok] <;> scalar_tac

theorem natDot_cast (a b : List field.Fq) (m : ℕ) :
    (natDot a b 0 m : Fq) = ∑ i ∈ range m, (a.map fqOf).getD i 0 * (b.map fqOf).getD i 0 := by
  have h0 : fqOf 0#u32 = 0 := by simp [fqOf]
  unfold natDot
  rw [← Finset.range_eq_Ico]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h0, List.getD_map, List.getD_map]
  rfl

theorem fq_dot_base (a b : Slice field.Fq) (ha : ∀ x ∈ a.val, FqOk x) (hb : ∀ x ∈ b.val, FqOk x) :
    field.Fq.dot a b ⦃ r => FqOk r ∧ fqOf r = dotOf fqOf a.val b.val ⦄ := by
  unfold field.Fq.dot
  have hs := fq_shorter a b
  step as ⟨count, hc⟩
  refine spec_mono (fq_dot_outer a b ha hb count hc field.Fq.ZERO 0#usize ?_ (by simp) ?_) ?_
  · unfold field.Fq.ZERO FqOk; decide
  · unfold field.Fq.ZERO fqOf; simp [natDot]
  · rintro r ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, natDot_cast, hc]
    rfl
end Refine.MoulinMajorityFull
