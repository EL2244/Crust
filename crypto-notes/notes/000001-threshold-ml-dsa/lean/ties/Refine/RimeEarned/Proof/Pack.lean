import Refine.RimeEarned.Proof.Pack.Calls
/-! # The calls of pack.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Packing

theorem put_fine_spec (h : IsRow x ρ) (out : alloc.vec.Vec U8) (v : Slice U16) (hv : v.length = ρ.nR ∧ ∀ e ∈ nats v.val, e < ρ.L'')
    (ho : out.length ≤ 2 ^ 31) : pack.put_fine out x v ⦃ r => bytes r.val = bytes out.val ++ ρ.encB (nats v.val) ⦄ := by
  have := h.sizes.nR
  unfold pack.put_fine RimeCapped.Row.encB
  rw [← h.fine] at hv ⊢
  exact put_groups_spec out v x.fine h.fitFine hv.2 (by omega) (by omega)
theorem take_fine_spec (h : IsRow x ρ) (b : Slice U8) (hb : b.length = ρ.lenB) :
    pack.take_fine x b ⦃ r => Gives (nats ·.val = ·) r (must .malformed (ρ.decB (bytes b.val))) ⦄ := by
  unfold pack.take_fine
  have := h.sizes.nR
  refine spec_bind (row_refined_spec h) fun i hi => ?_
  have := take_groups_spec b x.fine i h.fitFine (by omega) (by rw [h.fine, hi]; exact hb)
  rwa [h.fine, hi] at this
theorem decB_encB (h : ρ ∈ rows) {v : List ℕ} (hv : v.length = ρ.nR ∧ ∀ e ∈ v, e < ρ.L'') : ρ.decB (ρ.encB v) = some v :=
  decode_some hv rfl fun _ hu e => enc_inj (rows_fit ρ h).2.2.2.1 (hu.1.trans hv.1.symm) hu.2 hv.2 e
theorem decA_encA (h : ρ ∈ rows) {v : List ℕ} (hv : Coarse ρ ρ.nP v) : ρ.decA (ρ.encA v) = some v :=
  decode_some (coarse_iff.1 hv) rfl fun _ hu e => encA_inj h (coarse_iff.2 hu) hv e
theorem decA_range {b v} (h : ρ.decA b = some v) : Coarse ρ ρ.nP v := coarse_iff.2 (of_decode h).1
theorem Packing.coarse_flat (f : ℕ → List ℕ) (K : ℕ) (h : ∀ j < K, Coarse ρ ρ.nP (f j)) : Coarse ρ (ρ.nP * K) ((List.range K).flatMap f) := by
  induction K with
  | zero => exact ⟨rfl, fun p hp => by omega⟩
  | succ K ih =>
    obtain ⟨l, b⟩ := ih fun j hj => h j (by omega)
    obtain ⟨l', b'⟩ := h K (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, l']; ring, fun p hp => ?_⟩
    rw [Nat.mul_succ] at hp
    rw [getElem!_pos _ p (by rw [List.length_append]; omega), List.getElem_append]
    split
    · next c => have := b p (by omega); rwa [getElem!_pos _ p c] at this
    · next c =>
      have := b' (p - ρ.nP * K) (by omega)
      rw [getElem!_pos _ _ (by omega), show (p - ρ.nP * K) % ρ.nP = p % ρ.nP from Nat.sub_mul_mod (by omega)] at this
      simpa only [l] using this
theorem sums_range (_hρ : g.ρ ∈ rows) {b S} (h : g.sums b = some S) : Coarse g.ρ (g.ρ.nP * g.ρ.K) S := by
  unfold Group.sums every at h
  split at h
  · next c =>
    obtain rfl := Option.some.inj h
    refine coarse_flat _ _ fun j hj => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c j hj)
    dsimp only at hv ⊢
    rw [hv]; exact decA_range hv
  · cases h
theorem Coarse.part (_hρ : ρ ∈ rows) {K v} (h : Coarse ρ (ρ.nP * K) v) {j} (hj : j < K) : Coarse ρ ρ.nP (part v (ρ.nP * j) ρ.nP) := by
  have l := h.1
  have m := Nat.mul_le_mul_left ρ.nP (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at m
  have e : (Fips204.part v (ρ.nP * j) ρ.nP).length = ρ.nP := by rw [Fips204.part, List.length_take, List.length_drop]; omega
  refine ⟨e, fun p hp => ?_⟩
  have := h.2 (ρ.nP * j + p) (by omega)
  rw [getElem!_pos v _ (by omega), Nat.mul_add_mod] at this
  rw [getElem!_pos _ p (by omega)]
  simpa only [Fips204.part, List.getElem_take, List.getElem_drop] using this
theorem number_spec (b : Slice U8) (i : Usize) (h : i.val + 8 ≤ b.length) : pack.number b i ⦃ r => r.val = num (bytes b.val) i.val 8 ⦄ := by
  have h : i.val + 8 ≤ b.val.length := h
  have := b.property
  unfold pack.number
  step*
  rw [u64_from_le, num, part, ← bytes_drop, ← bytes_take]
  congr 2
  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
  have hk : k < 8 := by simpa using hk
  simp only [List.getElem_take, List.getElem_drop]
  interval_cases k <;> simp [*]
theorem digest_at_spec (b : Slice U8) (i : Usize) (h : i.val + 64 ≤ b.length) : pack.digest_at b i ⦃ r => r.val = part b.val i.val 64 ⦄ := by
  have h : i.val + 64 ≤ b.val.length := h
  have := b.property
  unfold pack.digest_at
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨j, hj⟩
  step as ⟨s1, h1, l1⟩
  step as ⟨s2, h2⟩
  rw [Array.from_slice_val _ _ (by rw [h2]; simpa [hj] using l1), h2, h1, hj, List.slice, part]; simp
end Refine.RimeEarned
