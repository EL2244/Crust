import Refine.NunatakCores.Proof.Sign.Base
/-! # The parts of Check -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
variable [X : nunatak_cores.Ext]

omit X in
theorem slots_val : key.SLOTS.val = 256 := by unfold key.SLOTS; rfl
omit X in
theorem core_val : profile.CORE.val = 1536 := by unfold profile.CORE; rfl

theorem opened_spec (v : view.View) {slotF : Vector Rq 5 → Vector Rq 6 → ℕ → F}
    (hslot : ∀ (a b : Slice Mldsa.Poly) (s : Usize), AllRed a.val 5 → AllRed b.val 6 → s.val < 256 →
      key.slot a b s ⦃ r => IsF r (slotF (vq a.val 5) (vq b.val 6) s.val) ⦄) (hpsi : AllRed v.psi.val 5) (hlow : AllRed v.low.val 6) :
    sign.opened v ⦃ r => r.val.length = 256 ∧ RedF r.val ∧
      elsF r.val = (List.range 256).map (slotF ((vq v.psi.val 5).map ntt) ((vq v.low.val 6).map ntt)) ⦄ := by
  unfold sign.opened
  have big := @usize_big
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  refine spec_bind (Mldsa.vector_ntt_spec v.psi.to_slice 5#usize (by simpa using hpsi)) ?_
  rintro a ⟨a1, a2, a3, -⟩
  refine spec_bind (Mldsa.vector_ntt_spec v.low.to_slice 6#usize (by simpa using hlow)) ?_
  rintro b ⟨b1, b2, b3, -⟩
  have ea : (v.psi.from_slice a).to_slice.val = a.val := by
    rw [to_slice_val, Array.from_slice_val _ _ (by simpa using a3)]
  have eb : (v.low.from_slice b).to_slice.val = b.val := by
    rw [to_slice_val, Array.from_slice_val _ _ (by simpa using b3)]
  have a2 : vq a.val 5 = (vq v.psi.val 5).map ntt := by rw [to_slice_val] at a2; exact a2
  have b2 : vq b.val 6 = (vq v.low.val 6).map ntt := by rw [to_slice_val] at b2; exact b2
  unfold sign.opened_loop
  refine index_loop _ (fun i r => r.val.length = i ∧ RedF r.val ∧
    elsF r.val = (List.range i).map (slotF ((vq v.psi.val 5).map ntt) ((vq v.low.val 6).map ntt))) _ _ _ _ (by simp)
    ⟨rfl, by simp [RedF], by simp [elsF]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [slots_val] at hi
    simp only [sign.opened_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (hslot _ _ i (ea ▸ a1) (eb ▸ b1) hi) fun f hf => ?_
    rw [ea, eb, a2, b2] at hf
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by rw [hw, List.length_append, h1]; rfl, ?_, ?_⟩
    · rw [hw]; intro x hx
      rcases List.mem_append.1 hx with c | c
      · exact h2 x c
      · rw [List.mem_singleton.1 c]; exact hf.1
    · rw [hw, List.range_succ, List.map_append, ← h3]; simp [elsF, hf.2]
  · intro it it' r e h
    simp only [sign.opened_loop.body, e, bind_tc_ok]
    rw [slots_val] at h
    exact (spec_ok _).2 ⟨r, rfl, h⟩

omit X in
theorem top_words (b : alloc.vec.Vec U8) (top : alloc.vec.Vec U64) (hb : b.val.length ≤ 768) (ht : top.val = List.replicate 96 0#u64) :
    sign.packed_loop0 ⟨0#usize, b.len⟩ b top ⦃ r => r.val.length = 96 ∧ ∀ p, bit r.val p = (number (bytes b.val)).testBit p ⦄ := by
  unfold sign.packed_loop0
  refine index_loop _ (fun i v => v.val.length = 96 ∧ ∀ p, bit v.val p = (decide (p < 8 * i) && (number (bytes b.val)).testBit p))
    _ _ _ _ (by simp) ⟨by simp [ht], fun p => ?_⟩ ?_ ?_
  · rw [bit_eq, ht, Residue.replicate_zero rfl]; simp
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [sign.packed_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨j, hj⟩
    step as ⟨x, back, hx, hb⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, by simp [hb, h1], fun p => ?_⟩
    have e1 : y1.val = y.val := by rw [hy1]; simp
    rw [hb, alloc.vec.Vec.set_val_eq, Take.bit_set _ _ _ (by omega)]
    split
    · rename_i c
      have old := h2 p
      rw [bit_eq, c, getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_or, Nat.testBit_or, old, hy2, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, e1, hy, Take.byte_digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases c1 : p < 8 * i.val
      · simp [c1, show p < 8 * (i.val + 1) by omega, show ¬ p % 64 ≥ sh.val by omega]
      · by_cases c2 : p < 8 * (i.val + 1)
        · simp [c1, c2, show p % 64 ≥ sh.val by omega, show p % 64 - sh.val < 8 by omega, show p % 64 < 64 by omega,
            show p % 64 - sh.val + 8 * i.val = p by omega]
        · simp [c1, c2, show ¬ p % 64 - sh.val < 8 by omega]
    · rw [h2]; congr 1; simp; omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [sign.packed_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, h1, fun p => (h2 p).trans ?_⟩
    by_cases c : p < 8 * b.val.length
    · simp [c]
    · rw [Nat.testBit_lt_two_pow ((Take.number_lt' b.val).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp

omit X in
theorem zero_loop (x : fq.F) (d : U64) : sign.check_loop ⟨0#usize, fq.DEGREE⟩ x d
    ⦃ y r => y = x ∧ (r.val = 0 ↔ d.val = 0 ∧ ∀ j < 11, (x.val[j]!).val = 0) ⦄ := by
  unfold sign.check_loop
  have deg := Residue.degree_val
  refine index_loop _ (fun k (s : fq.F × U64) => s.1 = x ∧ (s.2.val = 0 ↔ d.val = 0 ∧ ∀ j < k, (x.val[j]!).val = 0)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨y, r⟩ hi e ⟨rfl, h⟩
    simp only [sign.check_loop.body, e, bind_tc_ok]
    refine spec_bind (Residue.at_spec y i (by show _ < 11; omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, rfl, ?_⟩
    have e1 : w.val = u.val := by rw [hw]; simp
    dsimp only at h ⊢
    rw [hz, UScalar.val_or, Nat.or_eq_zero_iff, h, e1, hu, Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨y, r⟩ e h
    simp only [sign.check_loop.body, e, bind_tc_ok]
    rw [deg] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

omit X in
theorem zeroF_iff {x : fq.F} (h : Red x.val) : (∀ j < 11, (x.val[j]!).val = 0) ↔ elF x = 0 := by
  constructor
  · intro z
    rw [Residue.elF_eq]
    exact Finset.sum_eq_zero fun j hj => by rw [z j (Finset.mem_range.1 hj)]; simp
  · intro z j _
    rw [Rings.elF_inj h isF_zero.1 (z.trans isF_zero.2.symm), Residue.zero_val]
    exact Residue.replicate_zero rfl 11 j
omit X in
theorem zeroK_iff (y : k.K) :
    (((y.val[0]!).val = 0 ∧ (y.val[1]!).val = 0) ∧ (y.val[2]!).val = 0) ∧ (y.val[3]!).val = 0 ↔ elK y = 0 := by
  constructor
  · obtain ⟨a, b, c, d, e⟩ := four y
    rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    rw [e] at h0 h1 h2 h3
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h0 h1 h2 h3
    rw [elK, e]; simp [wide_cons, h0, h1, h2, h3]
  · intro z
    rw [elK_inj (z.trans elK_zero.symm)]
    simp [k.K.ZERO]

end Refine.NunatakCores.Proof.Sign
