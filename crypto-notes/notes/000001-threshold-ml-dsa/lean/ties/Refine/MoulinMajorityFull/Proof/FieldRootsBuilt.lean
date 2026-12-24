import Refine.MoulinMajorityFull.Proof.FieldRootsTable
open Moulin
namespace Refine.MoulinMajorityFull.Roots
open Moulin.Proof

def keyAt (k : ℕ) : ℕ := ((gen ^ 2) ^ k).val
def coefAt (k : ℕ) : ℕ := ((gen⁻¹) ^ k).val

structure Built (T : Table) (k : ℕ) : Prop where
  len : T.length = SLOTS
  sound : Sound T
  keys : ∀ i, (entry T i).1 ≠ 0 → ∃ k' < k, (entry T i).1 = keyAt k'
  has : ∀ k' < k, ∃ i, (entry T i).1 = keyAt k'
  distinct : Distinct T
  chained : Chained T
  count : T.countP (fun e => e.1 != 0) = k

theorem gen_ne_zero : gen ≠ 0 := sq_prim.ne_zero (by norm_num) |> fun h e => h (by rw [e]; ring)

theorem inv_sq_pow {z : Fp} (hz : z ≠ 0) (k : ℕ) : (z⁻¹ ^ k) ^ 2 * (z ^ 2) ^ k = 1 := by
  rw [← pow_mul, ← pow_mul, inv_pow, mul_comm k 2]; exact inv_mul_cancel₀ (pow_ne_zero _ hz)

theorem keyAt_ne_zero (k : ℕ) : keyAt k ≠ 0 := by
  unfold keyAt; rw [Ne, ZMod.val_eq_zero]; exact pow_ne_zero _ (pow_ne_zero _ gen_ne_zero)

theorem keyAt_inj {k k' : ℕ} (hk : k < 2 ^ 16) (hk' : k' < 2 ^ 16) (e : keyAt k = keyAt k') : k = k' :=
  sq_pow_inj hk hk' (ZMod.val_injective _ e)

theorem entry_empty (i : ℕ) : (entry (List.replicate SLOTS (0, 0)) i).1 = 0 := by
  unfold entry; rw [List.getElem?_replicate]; split_ifs <;> rfl

theorem built_zero : Built (List.replicate SLOTS (0, 0)) 0 where
  len := by simp
  sound := fun i h => absurd (entry_empty i) h
  keys := fun i h => absurd (entry_empty i) h
  has := fun k' h => absurd h (Nat.not_lt_zero _)
  distinct := fun i _ _ _ h => absurd (entry_empty i) h
  chained := fun i _ h => absurd (entry_empty i) h
  count := by simp

theorem built_gap {T : Table} {k : ℕ} (hB : Built T k) (hk : k < SLOTS) : ∃ i < SLOTS, (entry T i).1 = 0 :=
  gap_of_count hB.len (hB.count ▸ hk)

theorem built_step {T : Table} {k j : ℕ} (hB : Built T k) (hk : k < 2 ^ 16)
    (hj : ∀ j' < j, (entry T (step (slot (keyAt k)) j')).1 ≠ 0) (h0 : (entry T (step (slot (keyAt k)) j)).1 = 0) :
    Built (T.set (step (slot (keyAt k)) j) (keyAt k, coefAt k)) (k + 1) := by
  set t := keyAt k with ht_def
  set p := step (slot t) j with hp_def
  have hp : p < T.length := hB.len ▸ step_lt _ _
  have ht0 : t ≠ 0 := keyAt_ne_zero k
  have hE := entry_set T p (t, coefAt k) hp
  have fresh : ∀ i, (entry T i).1 ≠ t := fun i hi => by
    obtain ⟨k', hk', e⟩ := hB.keys i (hi ▸ ht0)
    exact absurd (keyAt_inj (by omega) hk (e ▸ hi.symm ▸ rfl : keyAt k' = keyAt k) |>.symm) (by omega)
  have full : ∀ i, (entry T i).1 ≠ 0 → p ≠ i := fun i hi e => hi (e ▸ h0)
  refine ⟨by simp [hB.len], fun i hi => ?_, fun i hi => ?_, fun k' hk' => ?_, fun i i' hi hi' h1 h2 => ?_,
    fun i hi h1 => ?_, ?_⟩
  · rw [hE] at hi ⊢
    split_ifs at hi ⊢ with e
    · have hc : (keyAt k : Fp) = (gen ^ 2) ^ k := ZMod.natCast_zmod_val _
      have hd : (coefAt k : Fp) = gen⁻¹ ^ k := ZMod.natCast_zmod_val _
      refine ⟨ZMod.val_lt ((gen ^ 2) ^ k), ZMod.val_lt (gen⁻¹ ^ k), ?_, ?_⟩
      · rw [hc]; exact (sq_iff _).2 ⟨k, hk, rfl⟩
      · rw [hc, hd]; exact inv_sq_pow gen_ne_zero k
    · exact hB.sound i hi
  · rw [hE] at hi ⊢
    split_ifs at hi ⊢ with e
    · exact ⟨k, by omega, rfl⟩
    · obtain ⟨k', hk', e'⟩ := hB.keys i hi; exact ⟨k', by omega, e'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | rfl
    · obtain ⟨i, e⟩ := hB.has k' h
      refine ⟨i, ?_⟩
      rw [hE, if_neg (full i (e ▸ keyAt_ne_zero k'))]; exact e
    · exact ⟨p, by rw [hE, if_pos rfl]⟩
  · rw [hE] at h1; rw [hE, hE] at h2
    by_cases e : p = i
    · by_cases e' : p = i'
      · exact e.symm.trans e'
      · rw [if_pos e, if_neg e'] at h2; exact absurd h2.symm (fresh i')
    · by_cases e' : p = i'
      · rw [if_neg e, if_pos e'] at h2; exact absurd h2 (fresh i)
      · rw [if_neg e] at h1; rw [if_neg e, if_neg e'] at h2; exact hB.distinct i i' hi hi' h1 h2
  · rw [hE] at h1 ⊢
    by_cases e : p = i
    · subst e
      simp only [if_true]
      refine ⟨j, rfl, fun j' hj' => ?_⟩
      rw [hE, if_neg (full _ (hj j' hj'))]; exact hj j' hj'
    · simp only [e, if_false] at h1 ⊢
      obtain ⟨d, hd, hch⟩ := hB.chained i hi h1
      refine ⟨d, hd, fun j' hj' => ?_⟩
      rw [hE]; split_ifs
      · exact ht0
      · exact hch j' hj'
  · rw [List.countP_set hp, hB.count]
    have : T[p].1 = 0 := by simpa [entry, List.getElem?_eq_getElem hp] using h0
    simp [this, ht0]

theorem built_good {T : Table} (hB : Built T (2 ^ 16)) : Good T where
  len := hB.len
  sound := hB.sound
  complete := fun t ht => by
    obtain ⟨k, hk, rfl⟩ := (sq_iff t).1 ht
    exact hB.has k hk
  distinct := hB.distinct
  chained := hB.chained
  gap := built_gap hB (by norm_num)
end Refine.MoulinMajorityFull.Roots
