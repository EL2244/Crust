import Proof.X86.Routines.FrodoAesAsVnniLaid
import Proof.X86.Routines.FrodoAesAsZmm

/-!
# The routine `frodo_aes_as_vnni`

The three lists of the variant, and the two statements.
-/

namespace FrodoAsm.X86

open Frodo

variable {c : aes_call} {m0 : Memory}

/-- The round keys go to seven registers and to the scratch. -/
theorem as_vnni_keys (hc : c.ok) (v : wide_state) (hm : agrees_outside c.ws m0 v.mem)
    (hcopy : c.copied m0 v.mem) (h2 : v.regs 2#4 = c.rk) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vnni_keys v).ev ∧
      asz_outer c m0 7 0 (wide_run frodo_as_vnni_keys v).zmm
        (wide_run frodo_as_vnni_keys v).mem ∧ (wide_run frodo_as_vnni_keys v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  have hk := asz_key hc hm
  rw [file16_eta r, file32_eta z]
  dsimp only at h2 h14 hcopy hk
  wide_eval frodo_as_vnni_keys [h2, h14, and_true]
  refine ⟨?_, fun _ _ h => absurd h (Nat.not_lt_zero _), ⟨?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · repeat first
      | exact frodo_added_nil | refine asz_load_key (by omega) ?_
      | refine asz_store_scratch (by omega) ?_
  · exact asz_copied_kept hc (agrees_outside_store512 (agrees_outside_refl _ _) 0 _ (.head _)
      (BitVec.add_zero _).symm (Nat.le_refl _))
      (io_part_outside _ (j := 6400) (l := 21504) (by omega) (by omega) (by omega)) (by omega) hcopy
  · simp only [Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      implies_true, true_and, Nat.reduceMul, load_store512, zlane_wdup (sz := V512) hl,
      zlane_zx128, id, ← hk 10 (by decide)]
  · simp (disch := decide) only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right,
      Nat.not_lt_zero, false_imp_iff, implies_true, and_self, Nat.reduceMul, Nat.reduceAdd,
      file32_read, zlane_wdup (sz := V512) hl, zlane_zx128, id, ← hk]

theorem as_vnni_head (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 8)
    (ht : c.tables m0 v.mem) (ho : asz_outer c m0 7 u v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (128 * u)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vnni_head v).ev ∧
      asz_inner c m0 7 5 u 0 (wide_run frodo_as_vnni_head v).zmm
        (wide_run frodo_as_vnni_head v).mem ∧ (wide_run frodo_as_vnni_head v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  have hs := hc.size
  rw [file16_eta r, file32_eta z]
  dsimp only at h8 h14 ht ho
  wide_eval frodo_as_vnni_head [h8, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      file32_read] using ho.2.2
  have hk := ho.2.2 l hl
  have k10 := ho.2.1.2 l hl 0 (by decide)
  have f0 := asz_F ht (i := 8 * u + l) (off := 128 * u + 30720) (by omega) hl (by omega)
  have f1 := asz_F ht (i := 8 * u + l + 4) (off := 128 * u + 30784) (by omega) hl (by omega)
  have g0 := ht.G 0 (by omega)
  have g1 := ht.G 1 (by omega)
  have e0 := asz_last (m0 := m0) hc (i := 8 * u + l) (t := 0) (by omega) (by omega)
  have e1 := asz_last (m0 := m0) hc (i := 8 * u + l + 4) (t := 0) (by omega) (by omega)
  simp only [asz_keys, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.forall_lt_succ_right,
    Nat.not_lt_zero, false_imp_iff, implies_true, true_and, asz_rounds, asz_start]
    at hk k10 g0 g1 e0 e1
  simp only [asz_lane, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
    Nat.reduceAdd, file32_read, zlane_wmap2 (sz := V512) hl, zlane_wdup (sz := V512) hl,
    zlane_zx128, id, hk, k10, f0, f1, g0, g1, e0, e1, Nat.reduceMul, asz_zero,
    asz_dot, bsum_zero, asz_rounds, asz_start, and_self]

theorem as_vnni_step (hc : c.ok) (u t : Nat) (v : wide_state) (hu : u < c.n / 8)
    (hlt : t < c.n / 8) (ht : c.tables m0 v.mem) (hi : asz_inner c m0 7 5 u t v.zmm v.mem)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 16)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vnni_step v).ev ∧
      asz_inner c m0 7 5 u (t + 1) (wide_run frodo_as_vnni_step v).zmm
        (wide_run frodo_as_vnni_step v).mem ∧ (wide_run frodo_as_vnni_step v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨ho, hz⟩ := hi
  have hs := hc.size
  rw [file16_eta r, file32_eta z]
  dsimp only at h7 h14 ht ho hz
  wide_eval frodo_as_vnni_step [h7, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      file32_read] using ho.2.2
  have hk := ho.2.2 l hl
  have k10 := ho.2.1.2 l hl 0 (by decide)
  obtain ⟨f0, f1, hnow, hheld, hacc⟩ := hz l hl
  simp only [asz_keys, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.forall_lt_succ_right,
    Nat.not_lt_zero, false_imp_iff, implies_true, true_and, and_assoc] at hk k10 hacc hheld
  simp only [asz_lane, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
    Nat.reduceAdd, file32_read, zlane_wmap2 (sz := V512) hl, zlane_wmap3 (sz := V512) hl,
    zlane_wdup (sz := V512) hl, zlane_zx128, id, hk, k10, f0, f1, hnow hlt, pdpwssd, true_and,
    and_assoc]
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [(hheld h).1, (hheld h).2]
    exact ⟨asz_last hc (by omega) h, asz_last hc (by omega) h⟩
  · rw [show t * 16 + 27936 = 27904 + 16 * (t + 1 + 1) by omega, ht.G _ (by omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hacc
    repeat' apply And.intro
    all_goals
      exact asz_step ho.2.1.1 (by with_reducible assumption) rfl (by decide) hlt (by omega)

theorem as_vnni_statements :
    aes_correct frodo_aes_as_vnni_mc aes_as_product high_zero ∧ aes_safe frodo_aes_as_vnni_mc :=
  aes_statements (f := asz_parts frodo_as_vnni_keys frodo_as_vnni_head frodo_as_vnni_step _ _)
    frodo_aes_as_vnni_mc_bridge frodo_aes_as_vnni_ok fun _ _ hc =>
    ⟨asz_form hc (by decide) (as_vnni_keys hc) (as_vnni_head hc) (as_vnni_step hc)⟩

theorem FRODO_AES_AS_VNNI_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_as_vnni_mc aes_as_product high_zero := as_vnni_statements.1

theorem FRODO_AES_AS_VNNI_SUBROUTINE_SAFE : aes_safe frodo_aes_as_vnni_mc := as_vnni_statements.2

end FrodoAsm.X86
