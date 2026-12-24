import Refine.MoulinCore.Proof.Field.RootsBuilt
import Refine.MoulinHelped.Core.Proof.Field.Fp
open Moulin
namespace Refine.Helped.Roots
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

def tableOf (l : List (U64 × U64)) : Moulin.Roots.Table := l.map fun e => (e.1.val, e.2.val)

theorem roots_entry_tableOf (l : List (U64 × U64)) (i : ℕ) (h : i < l.length) :
    Moulin.Roots.entry (tableOf l) i = ((l[i]'h).1.val, (l[i]'h).2.val) := by
  simp [Moulin.Roots.entry, tableOf, List.getElem?_eq_getElem h]

@[step] theorem roots_SLOTS_spec : field.SLOTS ⦃ r => r.val = Moulin.Roots.SLOTS ⦄ := by
  unfold field.SLOTS field.TWOS
  step*
  · rw [i_post]; rcases System.Platform.numBits_eq with h | h <;> omega
  · rw [r_post, i_post]
    have : 2 ^ 32 ≤ Usize.size := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]; rfl

@[step] theorem roots_slot_of_spec (t : U64) : field.slot_of t ⦃ r => r.val = Moulin.Roots.slot t.val ⦄ := by
  unfold field.slot_of field.TWOS
  step*
  have hi : i.val = t.val * 11400714819323198485 % 2 ^ 64 := by
    rw [i_post, core.num.U64.wrapping_mul_val_eq]; simp [U64.size, U64.numBits]
  have h3 : i3.val = t.val * 11400714819323198485 % 2 ^ 64 / 2 ^ 46 := by
    rw [i3_post, i2_post, i1_post, hi, Nat.shiftRight_eq_div_pow]
  have hlt : i3.val < 2 ^ 18 := by rw [h3]; omega
  rw [UScalar.cast_val_eq, h3, Moulin.Roots.slot]
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  exact Nat.mod_eq_of_lt (by omega)

theorem roots_step_succ (s j : ℕ) : (Moulin.Roots.step s j + 1) % Moulin.Roots.SLOTS = Moulin.Roots.step s (j + 1) := by simp only [Moulin.Roots.step, Moulin.Roots.SLOTS]; omega
theorem roots_step_dist (s j : ℕ) (hj : j < Moulin.Roots.SLOTS) : (Moulin.Roots.step s j + Moulin.Roots.SLOTS - s % Moulin.Roots.SLOTS) % Moulin.Roots.SLOTS = j := by
  simp only [Moulin.Roots.step, Moulin.Roots.SLOTS] at *; omega

def Probed (T : Moulin.Roots.Table) (t r : ℕ) : Prop := ∃ j, r = Moulin.Roots.step (Moulin.Roots.slot t) j ∧
  (∀ j' < j, (Moulin.Roots.entry T (Moulin.Roots.step (Moulin.Roots.slot t) j')).1 ≠ t ∧ (Moulin.Roots.entry T (Moulin.Roots.step (Moulin.Roots.slot t) j')).1 ≠ 0) ∧
  ((Moulin.Roots.entry T r).1 = t ∨ (Moulin.Roots.entry T r).1 = 0)

theorem roots_probe_loop_spec (table : Slice (U64 × U64)) (t : U64) (p0 : Usize) (j0 : ℕ)
    (hlen : table.val.length = Moulin.Roots.SLOTS) (hgap : ∃ i < Moulin.Roots.SLOTS, (Moulin.Roots.entry (tableOf table.val) i).1 = 0)
    (hj0 : p0.val = Moulin.Roots.step (Moulin.Roots.slot t.val) j0)
    (hpre : ∀ j' < j0, (Moulin.Roots.entry (tableOf table.val) (Moulin.Roots.step (Moulin.Roots.slot t.val) j')).1 ≠ t.val ∧
      (Moulin.Roots.entry (tableOf table.val) (Moulin.Roots.step (Moulin.Roots.slot t.val) j')).1 ≠ 0) :
    field.probe_loop table t p0 ⦃ r => Probed (tableOf table.val) t.val r.val ⦄ := by
  unfold field.probe_loop
  apply loop.spec_decr_nat (measure := fun p : Usize => Moulin.Roots.SLOTS - (p.val + Moulin.Roots.SLOTS - Moulin.Roots.slot t.val % Moulin.Roots.SLOTS) % Moulin.Roots.SLOTS)
    (inv := fun p : Usize => ∃ j < Moulin.Roots.SLOTS, p.val = Moulin.Roots.step (Moulin.Roots.slot t.val) j ∧ ∀ j' < j,
      (Moulin.Roots.entry (tableOf table.val) (Moulin.Roots.step (Moulin.Roots.slot t.val) j')).1 ≠ t.val ∧ (Moulin.Roots.entry (tableOf table.val) (Moulin.Roots.step (Moulin.Roots.slot t.val) j')).1 ≠ 0)
  · rintro p ⟨j, hj, hp, hpre⟩
    unfold field.probe_loop.body
    step*
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      simp only [Slice.length]; omega
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      simp only [Slice.length]; omega
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      simp only [Moulin.Roots.SLOTS] at hpl; scalar_tac
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      have he : (Moulin.Roots.entry (tableOf table.val) p.val).1 = i1.val := by
        rw [roots_entry_tableOf _ _ (by omega), ← i1_post]
      have hii : i = i1 := (Prod.mk.inj (i_post.trans i1_post.symm)).1
      have hne0 : i1.val ≠ 0 := by
        have : i1 ≠ 0#u64 := by simpa using ‹(i1 != 0#u64) = true›
        exact fun h => this (UScalar.eq_of_val_eq (by simpa using h))
      have hnet : i1.val ≠ t.val := by
        have : i ≠ t := by simpa using ‹(i != t) = true›
        exact fun h => this (hii ▸ UScalar.eq_of_val_eq h)
      have hj1 : j + 1 < Moulin.Roots.SLOTS := Moulin.Roots.probe_lt hgap (Moulin.Roots.slot_lt _) fun j' h' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h'' | rfl
        · exact (hpre j' h'').2
        · rw [← hp, he]; exact hne0
      have hs1 : slot1.val = Moulin.Roots.step (Moulin.Roots.slot t.val) (j + 1) := by
        rw [slot1_post, i2_post, ‹i3.val = Moulin.Roots.SLOTS›, hp]; exact roots_step_succ _ _
      refine ⟨⟨j + 1, hj1, hs1, fun j' h' => ?_⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h'' | rfl
        · exact hpre j' h''
        · rw [← hp, he]; exact ⟨hnet, hne0⟩
      · rw [hs1, hp, roots_step_dist _ _ hj1, roots_step_dist _ _ hj]; omega
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      have he : (Moulin.Roots.entry (tableOf table.val) p.val).1 = i1.val := by
        rw [roots_entry_tableOf _ _ (by omega), ← i1_post]
      have h0 : i1.val = 0 := by simpa using ‹¬(i1 != 0#u64) = true›
      exact ⟨j, hp, hpre, Or.inr (by rw [he, h0])⟩
    · have hpl : p.val < Moulin.Roots.SLOTS := hp ▸ Moulin.Roots.step_lt _ _
      have he : (Moulin.Roots.entry (tableOf table.val) p.val).1 = i.val := by
        rw [roots_entry_tableOf _ _ (by omega), ← i_post]
      have h0 : i.val = t.val := by simpa using ‹¬(i != t) = true›
      exact ⟨j, hp, hpre, Or.inl (by rw [he, h0])⟩
  · exact ⟨j0, Moulin.Roots.probe_lt hgap (Moulin.Roots.slot_lt _) (fun j' h => (hpre j' h).2), hj0, hpre⟩

@[step] theorem roots_probe_spec (table : Slice (U64 × U64)) (t : U64) (hlen : table.val.length = Moulin.Roots.SLOTS)
    (hgap : ∃ i < Moulin.Roots.SLOTS, (Moulin.Roots.entry (tableOf table.val) i).1 = 0) :
    field.probe table t ⦃ r => Probed (tableOf table.val) t.val r.val ⦄ := by
  unfold field.probe
  step with roots_slot_of_spec as ⟨s, hs⟩
  exact roots_probe_loop_spec table t s 0 hlen hgap (by rw [hs]; simp [Moulin.Roots.step, Nat.mod_eq_of_lt (Moulin.Roots.slot_lt _)])
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem roots_tableOf_set (l : List (U64 × U64)) (p : ℕ) (t c : U64) :
    tableOf (l.set p (t, c)) = (tableOf l).set p (t.val, c.val) := by
  simp [tableOf, List.map_set]

theorem roots_probed_lt {T : Moulin.Roots.Table} {t r : ℕ} (h : Probed T t r) : r < Moulin.Roots.SLOTS := by
  obtain ⟨j, rfl, -⟩ := h; exact Moulin.Roots.step_lt _ _

@[step] theorem roots_place_spec (table : Slice (U64 × U64)) (t c : field.Fp) (hlen : table.val.length = Moulin.Roots.SLOTS)
    (hgap : ∃ i < Moulin.Roots.SLOTS, (Moulin.Roots.entry (tableOf table.val) i).1 = 0) :
    field.place table t c ⦃ r => ∃ p, Probed (tableOf table.val) t.val p ∧ p < Moulin.Roots.SLOTS ∧
      tableOf r.val = (tableOf table.val).set p (t.val, c.val) ⦄ := by
  unfold field.place
  step*
  · simp only [Slice.length]; have := roots_probed_lt slot_post; omega
  · refine ⟨slot.val, slot_post, roots_probed_lt slot_post, ?_⟩
    rw [r_post, ← roots_tableOf_set]; first | rfl | simp [Slice.set, Slice.setAtNat]

theorem roots_val_of {t : field.Fp} {z : Fp} (ht : FpOk t) (h : fpOf t = z) : z.val = t.val := by
  rw [← h, fpOf, ZMod.val_natCast_of_lt ht]

theorem roots_pow_step (z : Fp) (k : ℕ) : (z ^ 2) ^ k * z * z = (z ^ 2) ^ (k + 1) := by ring
theorem roots_inv_step (z : Fp) (k : ℕ) : z⁻¹ ^ k * z⁻¹ = z⁻¹ ^ (k + 1) := by ring

theorem roots_table_loop_spec (g gi : field.Fp) (hg : FpOk g) (hgi : FpOk gi) (hgv : fpOf g = Moulin.Roots.gen)
    (hgiv : fpOf gi = Moulin.Roots.gen⁻¹) (table : alloc.vec.Vec (U64 × U64)) (t c : field.Fp) (k : Usize)
    (hk : k.val ≤ 2 ^ 16) (hB : Moulin.Roots.Built (tableOf table.val) k.val) (ht : FpOk t) (hc : FpOk c)
    (htv : fpOf t = (Moulin.Roots.gen ^ 2) ^ k.val) (hcv : fpOf c = Moulin.Roots.gen⁻¹ ^ k.val) :
    field.inverse_root_table_loop g table gi t c k ⦃ r => Moulin.Roots.Built (tableOf r.val) (2 ^ 16) ⦄ := by
  unfold field.inverse_root_table_loop
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec (U64 × U64) × field.Fp × field.Fp × Usize => 2 ^ 16 - p.2.2.2.val)
    (inv := fun p : alloc.vec.Vec (U64 × U64) × field.Fp × field.Fp × Usize => p.2.2.2.val ≤ 2 ^ 16 ∧
      Moulin.Roots.Built (tableOf p.1.val) p.2.2.2.val ∧ FpOk p.2.1 ∧ FpOk p.2.2.1 ∧
      fpOf p.2.1 = (Moulin.Roots.gen ^ 2) ^ p.2.2.2.val ∧ fpOf p.2.2.1 = Moulin.Roots.gen⁻¹ ^ p.2.2.2.val)
  · rintro ⟨table, t, c, k⟩ ⟨hk, hB, ht, hc, htv, hcv⟩
    simp only at hk hB ht hc htv hcv ⊢
    unfold field.inverse_root_table_loop.body
    step*
    all_goals try simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    all_goals try step*
    · have := hB.len; simp only [tableOf, List.length_map] at this; exact this
    · exact Moulin.Roots.built_gap hB (by have := ‹k < i1›; simp only [Moulin.Roots.SLOTS] at *; scalar_tac)
    · have hkl : k.val < 2 ^ 16 := by have := ‹k < i1›; simp only [Moulin.Roots.SLOTS] at *; scalar_tac
      have hkey : Moulin.Roots.keyAt k.val = t.val := roots_val_of ht htv
      have hcoef : Moulin.Roots.coefAt k.val = c.val := roots_val_of hc hcv
      obtain ⟨j, hs1, hpre, hent⟩ := s1_post
      have h0 : (Moulin.Roots.entry (tableOf table.val) s1).1 = 0 := by
        rcases hent with h | h
        · exfalso
          obtain ⟨k', hk', e⟩ := hB.keys s1 (by rw [show tableOf table.val = tableOf table.slice.val from rfl, h, ← hkey]; exact Moulin.Roots.keyAt_ne_zero _)
          rw [show tableOf table.val = tableOf table.slice.val from rfl, h, ← hkey] at e
          have := Moulin.Roots.keyAt_inj hkl (by omega) e
          omega
        · exact h
      have hB' := Moulin.Roots.built_step hB hkl (j := j) (by rw [hkey]; exact fun j' h => (hpre j' h).2) (by rw [hkey, ← hs1]; exact h0)
      rw [hkey, hcoef, ← hs1] at hB'
      refine ⟨by omega, ?_, t1_post, c1_post, ?_, ?_, by omega⟩
      · rw [k1_post]; convert hB' using 1; exact s1_post2
      · rw [t1_post1, f_post1, htv, hgv, k1_post]; exact roots_pow_step _ _
      · rw [c1_post1, hcv, hgiv, k1_post]; exact roots_inv_step _ _
  · exact ⟨hk, hB, ht, hc, htv, hcv⟩

@[step] theorem roots_inverse_root_table_spec : field.inverse_root_table ⦃ r => Moulin.Roots.Good (tableOf r.val) ⦄ := by
  unfold field.inverse_root_table
  step*
  · unfold FpOk; simp [P]
  · rfl
  · have h7 : fpOf 7#u64 = 7 := by simp [fpOf]
    have hodd : (field.ODD).val = 125706255 := by unfold field.ODD; rfl
    have hg : fpOf g = Moulin.Roots.gen := by rw [g_post1, h7, hodd]
    have hT : tableOf table.val = List.replicate Moulin.Roots.SLOTS (0, 0) := by
      rw [table_post, ‹i.val = Moulin.Roots.SLOTS›]; simp [tableOf]
    have hB0 : Moulin.Roots.Built (tableOf table.val) (0#usize).val := by rw [hT]; exact Moulin.Roots.built_zero
    refine spec_mono (roots_table_loop_spec g g_inverse g_post g_inverse_post hg (by rw [g_inverse_post1, hg])
      table field.Fp.ONE field.Fp.ONE 0#usize (by simp) hB0 fp_one_ok fp_one_ok (by rw [fp_one_val]; simp)
      (by rw [fp_one_val]; simp)) ?_
    intro r hr; exact Moulin.Roots.built_good hr
end Refine.Helped.Roots
