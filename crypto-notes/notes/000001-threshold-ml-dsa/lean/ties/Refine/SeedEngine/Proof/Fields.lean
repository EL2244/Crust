import Refine.SeedEngine.Proof.Fields.Gen
import Refine.SeedEngine.Proof.Fields.Image
import Refine.SeedEngine.Proof.Fields.Eleven
/-! # The rings are fields, the readings lose nothing, and the weights are those of the model -/
noncomputable section
namespace Refine.SeedEngine.Proof.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem _root_.Refine.SeedEngine.Proof.nodes_K : Nodes nodeK := fun m hm m' hm' h =>
  isUnit_K (sub_ne_zero.2 fun e => h (digits_gen_inj (hm.trans (by decide +kernel)) (hm'.trans (by decide +kernel)) e))
theorem _root_.Refine.SeedEngine.Proof.nodes_F : Nodes nodeF := fun m hm m' hm' h => by
  have := (isUnit_sub_q (hm.trans (by norm_num)) (hm'.trans (by norm_num)) h).map (AdjoinRoot.of (Polynomial.X ^ 11 - Polynomial.C 2))
  rwa [map_sub, map_natCast, map_natCast] at this
theorem wide_lt_K (a : Array U64 4#usize) : wide a.val < 2 ^ 256 := by
  have := wide_lt a.val
  rwa [a.property] at this
theorem _root_.Refine.SeedEngine.Proof.elK_inj : Function.Injective elK := by
  intro a b h
  have e : a.val = b.val := wide_inj (a.property.trans b.property.symm) (digits_gen_inj (wide_lt_K a) (wide_lt_K b) h)
  exact Aeneas.Std.Array.ext _ _ e
theorem kBytes_digits {n : ℕ} (h : n < 2 ^ 256) : kBytes (digits gen n) = le 32 n := by
  have := Classical.epsilon_spec (p := fun c => c < 2 ^ 256 ∧ digits gen c = digits gen n) ⟨n, h, rfl⟩
  rw [kBytes, digits_gen_inj this.1 h this.2]
theorem _root_.Refine.SeedEngine.Proof.kBytes_elK (a : k.K) : kBytes (elK a) = le 32 (wide a.val) := kBytes_digits (wide_lt_K a)
theorem fCoeffs_fOf {l : List ℕ} (hl : l.length = 11) (h : ∀ x ∈ l, x < q) : fCoeffs (fOf l) = l := by
  have := Classical.epsilon_spec (p := fun c : List ℕ => c.length = 11 ∧ (∀ x ∈ c, x < q) ∧ fOf c = fOf l) ⟨l, hl, h, rfl⟩
  exact fOf_inj this.1 hl this.2.1 h this.2.2
theorem nats_lt {l : List U32} (h : Red l) : ∀ x ∈ nats l, x < q := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy
theorem nats_length_F (a : fq.F) : (nats a.val).length = 11 := (nats_length _).trans a.property
theorem _root_.Refine.SeedEngine.Proof.fCoeffs_elF (a : fq.F) (h : Red a.val) : fCoeffs (elF a) = nats a.val := fCoeffs_fOf (nats_length_F a) (nats_lt h)
theorem elF_inj {a b : fq.F} (ha : Red a.val) (hb : Red b.val) (e : elF a = elF b) : a = b := by
  have e : nats a.val = nats b.val := fOf_inj (nats_length_F a) (nats_length_F b) (nats_lt ha) (nats_lt hb) e
  exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e)
theorem lane_inj {m w : ℕ} (h : Degree m) {a b : List U64} (ha : a.length = m * w) (hb : b.length = m * w)
    (e : ∀ i < 64 * w, lane m w a i = lane m w b i) : a = b := by
  refine ext_bits (ha.trans hb.symm) fun t ht => ?_
  rw [ha] at ht
  have hw : 0 < 64 * w := by rcases Nat.eq_zero_or_pos w with rfl | _ <;> omega
  have := bits_of_sum h (e _ (Nat.mod_lt t hw)) (t / (64 * w)) ((Nat.div_lt_iff_lt_mul hw).2 (by nlinarith))
  have et : 64 * (t / (64 * w) * w) + t % (64 * w) = t := by
    have := Nat.div_add_mod t (64 * w); nlinarith
  rwa [et] at this
theorem _root_.Refine.SeedEngine.Proof.faithful : Faithful :=
  ⟨elK_inj, fun _ _ => elF_inj, kBytes_elK, fCoeffs_elF, fun _ _ h _ _ => lane_inj h⟩

theorem members_eq {n U : ℕ} (hn : n ≤ 32) (hU : U < 2 ^ n) : members U = (among n U).map Fin.valEmbedding := by
  ext j
  simp only [mem_members, among, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨-, h⟩
    have : j < n := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
      exact absurd h (by simp)
    exact ⟨⟨j, this⟩, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨by omega, h⟩

theorem _root_.Refine.SeedEngine.Proof.joined_holds : Joined := by
  intro n hn
  refine ⟨fun m h hm => ⟨⟨fun j => pointE m j, fun j l ne => ?_⟩, fun _ => rfl⟩,
    ⟨⟨fun j => pointQ j, fun j l ne => ?_⟩, fun _ => rfl⟩, fun R _ π x hx a U hU j => ⟨?_, ?_⟩⟩
  · exact isUnit_K (sub_ne_zero.2 fun e => ne (Fin.ext (Nat.succ_injective (inE_inj h (by omega) (by omega) e))))
  · have hq : 33 < q := by norm_num
    exact isUnit_sub_q (by omega) (by omega) fun e => ne (Fin.ext (Nat.succ_injective e))
  · rw [phi, Points.phi, members_eq hn hU, Finset.prod_map]
    simp only [hx, Fin.valEmbedding_apply]
  · rw [weight, Points.weight, members_eq hn hU, ← Fin.valEmbedding_apply, ← Finset.map_erase, Finset.prod_map]
    simp only [hx, Fin.valEmbedding_apply]
    congr!

end Refine.SeedEngine.Proof.Rings
