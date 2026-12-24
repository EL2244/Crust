import Refine.Rime87.Proof.Accept.Tables
/-! # accept.rs: the energy, the exponent and the accept test -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

variable {c : Challenge} {N : Pair}
theorem energy_spec (w : arith.Pair) (hs : Sized w) (hw : pair w = (scale c N.1, scale c N.2)) (h : Both (2 ^ 15) (pair w)) :
    accept.energy w ⦃ r => r.val = energy c N ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 43 ⦄ := by
  have e1 : vz 7 w.one.val = scale c N.1 := congrArg Prod.fst hw
  have e2 : vz 8 w.two.val = scale c N.2 := congrArg Prod.snd hw
  unfold accept.energy
  refine spec_bind (dots_vec (n := 7) w.one w.one hs.1 hs.1.ge h.1 h.1 (by norm_num)) fun a ⟨ha, ha'⟩ => ?_
  refine spec_bind (dots_vec (n := 8) w.two w.two hs.2 hs.2.ge h.2 h.2 (by norm_num)) fun b ⟨hb, hb'⟩ => ?_
  have p1 : 0 ≤ a.val := ha ▸ sum_nonneg fun _ _ => mul_self_nonneg _
  have p2 : 0 ≤ b.val := hb ▸ sum_nonneg fun _ _ => mul_self_nonneg _
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun d hd => ?_
  have hd : d.val = 2 * b.val := hd
  refine spec_mono (I64.add_spec (by scalar_tac) (by scalar_tac)) fun r hr => ⟨?_, by omega, by omega⟩
  rw [hr, hd, ha, hb]; simp only [energy, dot, sq, ← e1, ← e2]
theorem exponent_spec (d l : U64) (x w : arith.Pair) (Q : I64) (hs : Sized w) (hs' : Sized x) (hw : pair w = (scale c N.1, scale c N.2))
    (h : Both (2 ^ 15) (pair w)) (hx : Both (2 ^ 23) (pair x)) (hd : d.val ≤ 12) (hl : l.val < 2 ^ 40)
    (hQ : Q.val = energy c N) (hQ' : Q.val.natAbs ≤ 2 ^ 43) : accept.exponent d l x w Q ⦃ r =>
      r.val = 2 * (d.val : ℤ) * cross c N (pair x) + energy c N + l.val ∧ r.val.natAbs < 2 ^ 57 ⦄ := by
  have e1 : vz 7 w.one.val = scale c N.1 := congrArg Prod.fst hw
  have e2 : vz 8 w.two.val = scale c N.2 := congrArg Prod.snd hw
  have hc : ∀ y : U64, y.val < 2 ^ 40 → (UScalar.hcast .I64 y).val = y.val := fun y hy => by
    rw [UScalar.hcast_val_eq]; show Int.bmod _ (2 ^ 64) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
  have c1 := hc d (by omega)
  have c2 := hc l hl
  unfold accept.exponent
  simp only [bind_tc_ok, Std.lift]
  generalize UScalar.hcast .I64 d = d' at c1 ⊢
  generalize UScalar.hcast .I64 l = l' at c2 ⊢
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i1 h1 => ?_
  have h1 : i1.val = 2 * d.val := by rw [h1, c1]; rfl
  refine spec_bind (dots_vec (n := 7) x.one w.one hs'.1 hs.1.ge hx.1 h.1 (by norm_num)) fun a ⟨ha, ha'⟩ => ?_
  refine spec_bind (dots_vec (n := 8) x.two w.two hs'.2 hs.2.ge hx.2 h.2 (by norm_num)) fun b ⟨hb, hb'⟩ => ?_
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i4 h4 => ?_
  have h4 : i4.val = 8 * b.val := h4
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun i5 h5 => ?_
  have hm : (i1.val * i5.val).natAbs ≤ 24 * (18176 * 2 ^ 38) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (I64.mul_spec (by scalar_tac) (by scalar_tac)) fun i6 h6 => ?_
  refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun i7 h7 => ?_
  refine spec_mono (I64.add_spec (by scalar_tac) (by scalar_tac)) fun r hr => ⟨?_, by omega⟩
  rw [hr, h7, h6, h5, h4, h1, ha, hb, hQ, c2, cross, ← e1, ← e2]; rfl
/-- Bit j of the result says whether words[j] < t[j]. -/
theorem passed_spec (t words : Array U64 64#usize) : accept.accept_loop { start := 0#usize, «end» := 64#usize } t words 0#u64
    ⦃ r => ∀ j < 64, r.val.testBit j = true ↔ (words.val[j]!).val < (t.val[j]!).val ⦄ := by
  unfold accept.accept_loop
  refine range_loop _ 64 (fun i (x : U64) => ∀ j < 64, x.val.testBit j = true ↔ j < i ∧ (words.val[j]!).val < (t.val[j]!).val)
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' p hi e h3
    unfold accept.accept_loop.body core.hint.black_box
    dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (index_get words i (by simpa using hi)) fun x hx => spec_bind (index_get t i (by simpa using hi)) fun y hy => ?_
    have up : ∀ z : U64, (UScalar.cast .U128 z).val = z.val := fun z => by
      rw [UScalar.cast_val_eq]; show _ % 2 ^ 128 = _; exact Nat.mod_eq_of_lt (by scalar_tac)
    refine spec_bind (UScalar.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun s ⟨hs, _⟩ => ?_
    have hs : s.val = if x.val < y.val then 1 else 0 := by
      have := Scalar.top_of_sub (x := UScalar.cast .U128 x) (y := UScalar.cast .U128 y) (k := 127) rfl
        (by rw [up]; scalar_tac) (by rw [up]; scalar_tac)
      rw [up, up] at this; exact hs.trans this
    have hb : (UScalar.cast .U64 s).val = if x.val < y.val then 1 else 0 := by
      rw [UScalar.cast_val_eq, hs]; split_ifs <;> rfl
    refine spec_bind (UScalar.ShiftLeft_spec _ i (2 ^ 64) hi (Scalar.size_eq (ty := .U64)).symm) fun z ⟨hz, _⟩ => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h3 j hj, hz, hb, Nat.testBit_mod_two_pow]
    by_cases q : j = i.val
    · subst q; rw [← hx, ← hy]; by_cases g : x.val < y.val <;> simp [g, hj]
    · split_ifs
      · simp [Nat.shiftLeft_eq, Ne.symm q]; omega
      · simp; omega
  · intro it p e h3
    unfold accept.accept_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by rw [h3 j hj, and_iff_right hj]⟩
theorem accept_spec (t words : Array U64 64#usize) (e : I64) {Z D L : ℕ} {x : Pair} (u : Fin 64 → B 8) (ht : TrialsAre t Z)
    (hu : ∀ j : Fin 64, (words.val[j.val]!).val = Rime.le (u j)) (he : e.val = 2 * (D : ℤ) * cross c N x + energy c N + L) :
    accept.accept t e words ⦃ r => r = accept Z D L c N x u ⦄ := by
  unfold accept.accept
  refine spec_bind (passed_spec t words) fun p hp => ?_
  refine spec_bind (IScalar.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun s ⟨hs, _⟩ => ?_
  have hs : s.val = if e.val < 0 then -1 else 0 := hs.trans (Scalar.shr_sign e (k := 63) rfl)
  have hm : (e &&& ~~~s).val = max e.val 0 := by
    rw [← IScalar.bv_toInt_eq (e &&& _), IScalar.bv_and, IScalar.bv_not, Scalar.bv_of_sign hs]; split_ifs with g
    · simp [g.le]
    · rw [max_eq_left (not_lt.1 g)]; exact congrArg BitVec.toInt (by rw [BitVec.ofNat_eq_ofNat, BitVec.not_zero, BitVec.and_allOnes])
  have hc : (IScalar.hcast .U64 (e &&& ~~~s)).val = e.val.toNat := by
    rw [IScalar.hcast_val_eq, hm]; show (_ % 2 ^ 64 : ℤ).toNat = _
    rw [Int.emod_eq_of_lt (by omega) (by scalar_tac)]; omega
  simp only [bind_tc_ok, Std.lift]
  rw [spec_ok]
  generalize IScalar.hcast .U64 (e &&& ~~~s) = m at hc ⊢
  have hz : m &&& ~~~p = 0#u64 ↔ ∀ j : Fin 64, e.val.toNat.testBit j → p.val.testBit j := by
    rw [UScalar.eq_equiv_bv_eq, ← hc]; clear hc hp
    obtain ⟨m⟩ := m
    obtain ⟨p⟩ := p
    change BitVec 64 at m p
    show m &&& ~~~p = 0#64 ↔ ∀ j : Fin 64, m.getLsbD j → p.getLsbD j
    rw [BitVec.eq_of_getLsbD_eq_iff, Fin.forall_iff]
    refine forall₂_congr fun j hj => ?_
    simp [hj]
  unfold accept
  dsimp only
  rw [← he, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, hz]
  have hj : ∀ j : Fin 64, p.val.testBit j ↔ (Rime.le (u j) : ℤ) < (powers Z 64 192).getD j 0 := fun j => by
    rw [hp j j.isLt, ← ht j, hu j, Nat.cast_lt]
  simp only [hj]
  exact ⟨Or.inr, fun h => h.elim (fun g j => by simp [Int.toNat_eq_zero.2 g]) id⟩
/-- The thresholds at a row of the tables. -/
theorem trials_row {ρ : Row} (hρ : ρ ∈ allowed) (z : U64) (hz : z.val = ρ.Z) : accept.trials z ⦃ t => TrialsAre t ρ.Z ⦄ := by
  have := rows_tame ρ hρ
  exact hz ▸ trials_spec z (by omega) (by omega)
/-- The product of a challenge of weight 60 at most with a share that passed the key check at a row is short enough for
energy_spec and exponent_spec. -/
theorem scale_both {ρ : Row} (hρ : ρ ∈ allowed) (hc : ∑ k, |c k| ≤ (60 : ℕ)) (h : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N = true) :
    Both (2 ^ 15) (scale c N.1, scale c N.2) := by
  have b : 60 * 2 ^ ρ.nb ≤ 2 ^ 15 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (rows_tame ρ hρ).1.1)).trans (by norm_num)
  have s := keyCheck_small h
  exact ⟨fun i => (s.1.scale hc i).trans b, fun i => (s.2.scale hc i).trans b⟩
end Rime.Mldsa87.MaskedForm.Tie
