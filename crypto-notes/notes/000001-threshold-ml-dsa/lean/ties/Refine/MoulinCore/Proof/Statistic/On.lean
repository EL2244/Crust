import Refine.MoulinCore.Proof.Statistic.Factors
open Shared.Gauss Moulin MoulinMajority
namespace Refine.Moulin.Gate
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof
open Refine.Moulin.Steer (map_ofFn)
open Shared.Gauss (Chal conj)
variable {ch : Chal} {r : Row} {d : ℕ → Fp}

theorem first_scale {k : params.Params} (hk : RowIs k r) : k.scales.index_usize 0#usize ⦃ x => x.val = r.sc1 ⦄ :=
  spec_mono (Steer.array_get _ _ (by decide)) fun _ e => e ▸ ((map_ofFn _ _ _).1 hk.1).2 0
theorem scale_squared {k : params.Params} (hk : RowIs k r) (hs : r.sc1 ≤ 4096) :
    (do let i ← k.scales.index_usize 0#usize; let i1 ← k.scales.index_usize 0#usize; let i2 ← i * i1
        field.Fp.Insts.Moulin_coreFieldScalar.small i2) ⦃ x => x.val = ((r.sc1 : Fp) ^ 2).val ⦄ := by
  refine spec_bind (first_scale hk) fun a ea => spec_bind (first_scale hk) fun b eb => ?_
  refine spec_bind (small_mul a b (by rw [ea]; exact abs_le.2 ⟨by omega, by omega⟩) (by rw [eb]; exact abs_le.2 ⟨by omega, by omega⟩))
    fun z ez => spec_mono (Fips.small_p z) fun v ev => ?_
  rw [ev, ez, ea, eb, sq]; push_cast; rfl
theorem to_scaled_spec (g : statistic.Gram) {k : params.Params} (hk : RowIs k r) (hs : r.sc1 ≤ 4096) :
    g.to_scaled k ⦃ x => x.val = (gramScale g r).val ⦄ := by
  cases g
  · exact (spec_ok _).2 (by unfold field.Fp.ONE; rfl)
  · exact scale_squared hk hs
/-- to_scale_free gives the factor from the stored Gram values to those that the key test reads. -/
theorem to_scale_free_spec (g : statistic.Gram) {k : params.Params} (hk : RowIs k r) (hs : r.sc1 ≤ 4096) :
    g.to_scale_free k ⦃ x => x.val = (match g with | .Scaled => ((r.sc1 : Fp) ^ 2)⁻¹ | .ScaleFree => (1 : Fp)).val ⦄ := by
  cases g
  · have := spec_bind (scale_squared hk hs) fun f ef => Fips.inv_p ef
    simpa only [statistic.Gram.to_scale_free, bind_assoc] using this
  · exact (spec_ok _).2 (by unfold field.Fp.ONE; rfl)

/-- weights gives the weights of the two parts of the key in the stored Gram values. -/
theorem weights_spec (g : statistic.Gram) {k : params.Params} (hk : RowIs k r) (h0 : 0 < r.sc1) (h1 : r.sc1 ≤ 4096) (h2 : r.sc2 ≤ 4096) :
    g.weights k ⦃ w => IntsAre w.val (match g with
      | .Scaled => ![(r.sc1 : ℤ) ^ 2, (r.sc2 : ℤ) ^ 2] | .ScaleFree => ![1, ((r.sc2 / r.sc1 : ℕ) : ℤ) ^ 2]) ⦄ := by
  have second : k.scales.index_usize 1#usize ⦃ x => x.val = r.sc2 ⦄ :=
    spec_mono (Steer.array_get _ _ (by decide)) fun _ e => e ▸ ((map_ofFn _ _ _).1 hk.1).2 1
  have cast (x : I64) (n : ℕ) (e : x.val = n) : (IScalar.hcast .U64 x).val = n := by
    have := IScalar.hcast_inBounds_spec .U64 x (by scalar_tac)
    simp only [Std.lift, spec_ok] at this; omega
  unfold statistic.Gram.weights
  refine spec_bind (first_scale hk) fun a ea => spec_bind second fun b eb => ?_
  simp only [Std.lift, bind_tc_ok]
  have ca := cast a _ ea; have cb := cast b _ eb
  step as ⟨q, eq⟩
  rw [ca, cb] at eq
  have le : q.val ≤ 4096 := eq ▸ (Nat.div_le_self ..).trans h2
  have cq : (UScalar.hcast .I64 q).val = q.val := by
    simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 q (by clear eq ca cb cast second; scalar_tac)
  cases g
  · refine spec_bind (small_mul a a (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)) fun x ex => ?_
    refine spec_bind (small_mul b b (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)) fun y ey => ?_
    simp [IntsAre, ints, Array.make, ex, ey, ea, eb, sq]
  · refine spec_bind (small_mul _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)) fun x ex => ?_
    simp [IntsAre, ints, Array.make, ex, cq, eq, sq]

/-- factors_on gives the factors of the statistic, with those on the Gram values scaled to the stored form. -/
theorem factors_on_spec (g : statistic.Gram) {k : params.Params} (hk : RowIs k r) (hs : r.sc1 ≤ 4096) {c cc : Array I64 256#usize}
    (hc : IntsAre c.val ch) (h : ∀ k, |ch k| ≤ 1) (hcc : IntsAre cc.val (times ch (conj ch))) {sd : Slice U64}
    (hd : Below P sd.val fun n : Fin 2816 => slot d (n / 256) (n % 256)) :
    statistic.factors_on g k c cc sd ⦃ v => Below P v.val fun n : Fin 3201 =>
      if 3072 ≤ n.val ∧ n.val < 3200 then factor r ch d n * gramScale g r else factor r ch d n ⦄ := by
  unfold statistic.factors_on statistic.factors_on_loop
  refine spec_bind (factors_spec hk hc h hcc hd) fun out ho => spec_bind (to_scaled_spec g hk hs) fun s es => ?_
  refine spec_bind gram_spec fun a ea => spec_bind coin_spec fun b eb => ?_
  replace ho := (has_iff (f := factor r ch d)).2 ho
  simp only [← has_iff (m := 3201) (f := fun n => if 3072 ≤ n ∧ n < 3200 then factor r ch d n * gramScale g r else factor r ch d n)]
  refine Rust.range_loop _ 3200 (fun i (v : alloc.vec.Vec U64) => 3072 ≤ i ∧ Has v.val 3201 fun n =>
    if 3072 ≤ n ∧ n < i then factor r ch d n * gramScale g r else factor r ch d n) _ _ _ eb (ea.trans_le (by omega))
    ⟨ea.ge, ho.1, fun x hx => by
      dsimp only; rw [ho.2 x hx, if_neg (by rw [ea]; omega)]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lo, hv⟩
    have l : i.val < v.val.length := by rw [hv.1]; omega
    simp only [statistic.factors_on_loop.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    have ev : f.val = (factor r ch d i.val).val := by
      have := hv.2 i.val (by omega)
      dsimp only at this
      rw [if_neg (by omega), getElem!_pos v.val i.val l] at this
      rw [ef]; exact this
    refine spec_bind (Fips.mul_p ev es) fun y ey => ?_
    step as ⟨z, back, ez, eb⟩
    refine ⟨_, rfl, by omega, by simp [eb, hv.1], fun x hx => ?_⟩
    rw [eb]
    simp only [alloc.vec.Vec.set_val_eq]
    rw [Steer.set_get _ _ _ _ l]
    split
    · subst x; rw [ey, if_pos (by omega)]
    · rw [hv.2 x hx]; congr 1; refine if_congr ?_ rfl rfl; omega
  · rintro it v e ⟨-, hv⟩
    simp only [statistic.factors_on_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
/-- On scaled Gram values these are the factors themselves. -/
theorem factors_scaled_spec {k : params.Params} (hk : RowIs k r) (hs : r.sc1 ≤ 4096) {c cc : Array I64 256#usize}
    (hc : IntsAre c.val ch) (h : ∀ k, |ch k| ≤ 1) (hcc : IntsAre cc.val (times ch (conj ch))) {sd : Slice U64}
    (hd : Below P sd.val fun n : Fin 2816 => slot d (n / 256) (n % 256)) :
    statistic.factors_on .Scaled k c cc sd ⦃ v => Below P v.val fun n : Fin 3201 => factor r ch d n ⦄ :=
  spec_mono (factors_on_spec .Scaled hk hs hc h hcc hd) fun _ e => by simpa only [gramScale, mul_one, ite_self] using e
end Refine.Moulin.Gate
