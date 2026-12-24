import Refine.Glaze.Witness.Plain
/-! # A key that passes the test of Pool1, at each row with no number -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Witness
open Common (Bytes q)
namespace Witness
theorem lcm9 : ∀ m ≤ 9, 1 ≤ (Finset.Icc 1 m).lcm id ∧ (Finset.Icc 1 m).lcm id ≤ 2520 := fun m hm => by
  have d : (Finset.Icc 1 m).lcm id ∣ 2520 := Finset.lcm_dvd fun b hb => by
    have := Finset.mem_Icc.1 hb
    have h7 : b ≤ 9 := by omega
    have h1 : 1 ≤ b := this.1
    show b ∣ 2520
    interval_cases b <;> decide
  exact ⟨Nat.pos_of_dvd_of_pos d (by decide), Nat.le_of_dvd (by decide) d⟩
theorem word (x : ℕ) (h : x ≤ 2520) : ∃ c : I64, c.val = (x : ℤ) :=
  ⟨IScalar.ofIntCore (ty := .I64) (x : ℤ) (by simp only [IScalarTy.numBits]; omega), by simp⟩
end Witness
theorem met : Met := by
  intro r row L hL
  obtain ⟨g, A, K, w, -, share, pairs', pk, kappa, -, rest, -⟩ := plain r row L hL
  let _ := zeros
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r row)
  have gr := w.row.1
  have sp := S.spare
  have dd := lcm9 (r.n.val - r.t.val + 1) (by omega)
  obtain ⟨c, ec⟩ := word _ dd.2
  let K' : session.Key := { K with
    list := none, scale := c
    tested := { K.tested with rest := { K.tested.rest with scale := c }, inverse := .repeat _ 0#i128, phi := .repeat _ 0#i128 } }
  have c1 : 1 ≤ c.val ∧ c.val ≤ 2520 := by omega
  have fit : (keyOf K').Fits (own g A L K' prover) (setting g) := by
    have v := w.fits
    dsimp only [Key.Fits, keyOf, own] at v
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, -, -, b3⟩ := v
    refine ⟨a1, a2, a3, a4, a5, a6, a7, rfl, show 0 < c.val by omega, show c.val < (8380417 : ℕ) by omega,
      show g.row.number.val = 0 by rw [gr]; exact (rows_plain row).2.2.1, b3⟩
  have wz : Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  have lk : (setting g).l + (setting g).k = (Mldsa.par (setOf r.format)).l + (Mldsa.par (setOf r.format)).k := by
    show (Mldsa.par (setOf g.row.format)).l + (Mldsa.par (setOf g.row.format)).k = _
    rw [gr]
  have ex : (Nonce.restOf K'.tested).x = .replicate ((setting g).l + (setting g).k) (Vector.replicate 256 0) := by
    rw [lk]; exact @id (K.tested.rest.x.val.map ip = _) (rest.trans share)
  have inside : Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K'.tested) := by
    have i := (⟨w.inside.length, w.inside.fits, w.inside.variances, w.inside.wide⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [Nonce.restOf] at i
    obtain ⟨i1, i3, i4, i9⟩ := i
    refine ⟨i1, show 1 ≤ c.val ∧ c.val < 2 ^ 23 by omega, i3, i4, fun j hj => ?_, ?_, ?_, ?_, i9⟩
    · rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; omega), List.getElem_replicate, sq_none]
      exact ⟨by simp only [zero_mul]; positivity, by positivity⟩
    · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity)
      rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; have := Finset.mem_range.1 hj; omega), List.getElem_replicate, sq_none]
      simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
  have ok : (keyOf K').Ok := by
    obtain ⟨o1, o2⟩ := w.ok
    exact ⟨show ∀ x ∈ K.share.val.map ip, Refine.Glaze.Small 40 x from o1, show Refine.Glaze.Small 31 (ip K.tested.kappa) from o2⟩
  have both := And.intro pairs'.2 w.party.2
  dsimp only [keyOf] at both
  obtain ⟨apart, set⟩ := both
  refine ⟨zeros, g, A, K', prover, gr, w.made, ok, inside, proves _, fit, ⟨?_, apart⟩, w.party.1, set⟩
  show c.val = ((Finset.Icc 1 (g.row.n.val - g.row.t.val + 1)).lcm id : ℕ)
  rw [ec, gr]
end Refine.Glaze
