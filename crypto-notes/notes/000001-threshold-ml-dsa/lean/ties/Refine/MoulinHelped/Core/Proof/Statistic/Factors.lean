import Refine.MoulinCore.Proof.Pick.Auto
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Out
open Refine.Moulin Shared.Gauss Moulin MoulinHelped
namespace Refine.Helped.Gate
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_core
open Refine.Moulin.Steer (map_ofFn)
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {ch : Chal} {r : Row} {d : ℕ → Fp}

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val ..
theorem extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun x _ => hc x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i s' heq
    have : ok s = ok s' := e.symm.trans (Result.match.isOk.1 heq)
    simp only [Result.ok.injEq] at this
    simp [this]
  all_goals simp_all
theorem flip {β : Type} (k : Usize) (hk : k.val < 256) (f : Usize → Result β) (P : β → Prop)
    (h : ∀ i : Usize, i.val = 255 - k.val → f i ⦃ P ⦄) : (do let i ← ntt.N - 1#usize; let i1 ← i - k; f i1) ⦃ P ⦄ := by
  have := n_val
  step as ⟨i, e⟩
  step as ⟨j, e'⟩
  exact h j (by omega)

theorem on_cross_spec {c : Array I64 256#usize} (hc : IntsAre c.val ch) : statistic.on_cross c ⦃ v => Has v.val 256 (onCross ch) ⦄ := by
  have get := (map_ofFn _ _ _).1 hc
  unfold statistic.on_cross statistic.on_cross_loop statistic.turned statistic.turned_loop
  refine spec_bind (grow (m := 0) (f := nth fun j => (ch j : Fp)) _ _ _ (has_nil _) (by simp)
    (fun i => do let x ← c.index_usize i; field.Fp.Insts.Moulin_coreFieldScalar.small x)
    (fun i it it' v e => by simp [statistic.on_cross_loop.body, e]) (fun it v e => by simp [statistic.on_cross_loop.body, e]) ?_) fun v hv => ?_
  · intro i hi
    rw [n_val] at hi
    refine spec_bind (Steer.array_get c i hi) fun x ex => spec_mono (Fips.small_p x) fun y ey => ?_
    rw [ey, ex, Nat.zero_add, nth, dif_pos hi, show (c.val[i.val]!).val = _ from get.2 ⟨i, hi⟩]
  rw [n_val, Nat.zero_add, has_iff] at hv
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Fips.forward_p (a := v.slice) hv) fun s hs => ?_
  refine spec_bind (Fips.small_p _) fun w ew => spec_bind (Fips.small_p _) fun n en => ?_
  refine spec_bind (Fips.inv_p en) fun n' en' => spec_bind (Fips.mul_p ew en') fun a ea => ?_
  have e : (UScalar.hcast .I64 ntt.N).val = 256 := by
    simpa only [Std.lift, spec_ok, n_val, Nat.cast_ofNat] using UScalar.hcast_inBounds_spec .I64 ntt.N (by rw [n_val]; simp [I64.max_eq])
  rw [weight_val, e, Int.cast_neg, Int.cast_ofNat, Int.cast_ofNat] at ea
  have hs' : Has (alloc.vec.Vec.deref ⟨s⟩).val 256 (slot (nth fun j => (ch j : Fp)) 0) := by
    rw [deref_val, has_iff]
    refine (congrArg (Below Moulin.P s.val) (funext fun k => ?_)).mp hs
    simp only [slot, Nat.mul_zero, Nat.zero_add, Fin.ofNat_val_eq_self]
  refine spec_mono (grow (m := 0) (f := onCross ch) _ _ _ (has_nil _) (by simp)
    (fun k => do
      let i ← ntt.N - 1#usize; let i1 ← i - k
      let f ← (alloc.vec.Vec.deref ⟨s⟩).index_usize i1; field.Fp.Insts.CoreOpsArithMulFpFp.mul a f)
    (fun i it it' v e => by simp [statistic.turned_loop.body, e]) (fun it v e => by simp [statistic.turned_loop.body, e]) ?_)
    fun v hv => by rwa [n_val] at hv
  intro k hk
  rw [n_val] at hk
  refine flip k hk _ _ fun i ei => spec_bind (hs'.read i (by omega)) fun x ex => spec_mono (Fips.mul_p ea ex) fun y ey => ?_
  rw [ey, ei, Nat.zero_add, onCross]

theorem on_nonce_spec {b : ℕ} (hb : b < 11) {out : alloc.vec.Vec U64} (ho : Has out.val (256 * b) (factor r ch d))
    {u : Slice U64} (hu : Has u.val 256 (onCross ch)) {s : U64} (hs : s.val = (scaleOf r b).val) {sd : Slice U64}
    (hd : Has sd.val 256 (slot d b)) : statistic.on_nonce out u s sd ⦃ v => Has v.val (256 * (b + 1)) (factor r ch d) ⦄ := by
  unfold statistic.on_nonce statistic.on_nonce_loop
  refine spec_mono (grow _ _ _ ho (by rw [n_val]; omega)
    (fun k => do
      let f ← u.index_usize k; let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f s
      let i ← ntt.N - 1#usize; let i1 ← i - k
      let f2 ← sd.index_usize i1; field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2)
    (fun i it it' v e => by simp [statistic.on_nonce_loop.body, e]) (fun it v e => by simp [statistic.on_nonce_loop.body, e]) ?_)
    fun v hv => by rwa [n_val] at hv
  intro k hk
  rw [n_val] at hk
  refine spec_bind (hu.read k hk) fun f ef => spec_bind (Fips.mul_p ef hs) fun g eg => ?_
  refine flip k hk _ _ fun i ei => spec_bind (hd.read i (by omega)) fun x ex => spec_mono (Fips.mul_p eg ex) fun y ey => ?_
  rw [ey, ei, factor, if_pos (by omega), show (256 * b + k.val) % 256 = k.val by omega, show (256 * b + k.val) / 256 = b by omega]

theorem times_abs (h : ∀ k, |ch k| ≤ 1) (k : Fin 256) : |times ch (conj ch) k| ≤ 256 := by
  rw [Steer.times_conj]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_one₀ (h i) (abs_nonneg _) ?_
  split
  · exact h _
  · rw [abs_neg]; exact h _
theorem small_mul (a b : I64) (ha : |a.val| ≤ 4096) (hb : |b.val| ≤ 4096) : a * b ⦃ r => r.val = a.val * b.val ⦄ := by
  have := abs_le.1 ((abs_mul a.val b.val).trans_le (mul_le_mul ha hb (abs_nonneg _) (by decide)))
  exact I64.mul_spec (by scalar_tac) (by scalar_tac)
theorem gram_weight_spec (h : ∀ k, |ch k| ≤ 1) {cc : Array I64 256#usize} (hc : IntsAre cc.val (times ch (conj ch)))
    (i : Usize) (hi : i.val < 256) : statistic.gram_weight cc i ⦃ x => x.val = (onGram ch i.val).val ⦄ := by
  have w := weight_val
  have bound := abs_le.1 (times_abs h ⟨i, hi⟩)
  unfold statistic.gram_weight
  refine spec_bind (Steer.array_get cc i hi) fun x ex => ?_
  replace ex : x.val = times ch (conj ch) ⟨i, hi⟩ := ex ▸ ((map_ofFn _ _ _).1 hc).2 ⟨i, hi⟩
  rw [onGram, nth, dif_pos hi, ← ex]
  rw [← ex] at bound
  clear ex
  refine spec_bind (small_mul _ x (by rw [w]; decide) (abs_le.2 (by omega))) fun a ea => ?_
  rw [w] at ea
  refine spec_bind (Pₘ := fun y : I64 => y.val = if i.val = 0 then 1 else 2) ?_ fun y ey => ?_
  · split <;> rename_i c
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  refine spec_bind (small_mul a y (abs_le.2 (by omega)) (by rw [ey]; split <;> decide)) fun z ez => spec_mono (Fips.small_p z) fun v ev => ?_
  rw [ev, ez, ea, ey, mul_right_comm]

/-- factors gives the factors for a challenge, its autocorrelation and the slots of the key less its mask. -/
theorem factors_spec {k : params.Params} (hk : RowIs k r) {c cc : Array I64 256#usize} (hc : IntsAre c.val ch)
    (h : ∀ k, |ch k| ≤ 1) (hcc : IntsAre cc.val (times ch (conj ch))) {sd : Slice U64}
    (hd : Below Moulin.P sd.val fun n : Fin 2816 => slot d (n / 256) (n % 256)) :
    statistic.factors k c cc sd ⦃ v => Below Moulin.P v.val fun n : Fin 3201 => factor r ch d n ⦄ := by
  replace hd := (has_iff (f := fun n => slot d (n / 256) (n % 256))).2 hd
  have hN := n_val
  unfold statistic.factors statistic.factors_loop statistic.on_gram statistic.on_gram_loop
  have len : sd.len = dist.COORDINATES := UScalar.eq_of_val_eq (by unfold dist.COORDINATES; exact hd.1)
  simp only [massert, len, if_true, bind_tc_ok]
  refine spec_bind (on_cross_spec hc) fun u hu => spec_bind coin_spec fun n en => ?_
  rw [← deref_val] at hu
  step as ⟨n1, e1⟩
  refine spec_bind (Rust.range_loop _ 11 (fun b (v : alloc.vec.Vec U64) => Has v.val (256 * b) (factor r ch d))
    (fun v => Has v.val 2816 (factor r ch d)) _ _ (by unfold params.POLYNOMIALS; rfl) (by simp) (has_nil _) ?_ ?_) fun v hv => ?_
  · intro b it it' v hb e hv
    simp only [statistic.factors_loop.body, e, bind_tc_ok]
    refine spec_bind (scale_spec hk b) fun x ex => spec_bind (Fips.small_p x) fun f ef => ?_
    have l : sd.length = 2816 := hd.1
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, e4, e5⟩
    refine spec_bind (on_nonce_spec hb hv hu (ex ▸ ef) ⟨by scalar_tac, fun j hj => ?_⟩) fun v' h' => (spec_ok _).2 ⟨v', rfl, h'⟩
    rw [e4, List.getElem!_slice _ _ _ _ (by scalar_tac), hd.2 _ (by scalar_tac), e1, hN]
    simp only [show (256 * b.val + j) % 256 = j by omega, show (256 * b.val + j) / 256 = b.val by omega]
  · intro it v e hv
    simp only [statistic.factors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
  refine spec_bind (extend_spec _ (fun _ => rfl) v u.deref (by have := hv.1; have := hu.1; scalar_tac)) fun w ew => ?_
  have hw : Has w.val 3072 (factor r ch d) := by
    refine ⟨by rw [ew, List.length_append, hv.1, hu.1], fun j hj => ?_⟩
    rw [ew]
    by_cases lt : j < 2816
    · rw [List.getElem!_append_left _ _ _ (hv.1 ▸ lt), hv.2 j lt]
    · rw [List.getElem!_append_right _ _ _ (hv.1 ▸ not_lt.1 lt), hv.1, hu.2 _ (by omega), factor, if_neg lt, if_pos hj]
  step as ⟨m, em⟩
  refine spec_bind (grow _ m _ hw (by omega) (statistic.gram_weight cc)
    (fun i it it' v e => by simp [statistic.on_gram_loop.body, e]) (fun it v e => by simp [statistic.on_gram_loop.body, e]) ?_) fun x hx => ?_
  · intro i hi
    refine spec_mono (gram_weight_spec h hcc i (by omega)) fun y ey => ?_
    rw [ey, factor, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [show 3072 + m.val = 3200 by omega] at hx
  refine spec_mono (alloc.vec.Vec.push_spec x _ (by have := hx.1; scalar_tac)) fun y ey => has_iff.1 (ey ▸ hx.push ?_)
  unfold field.Fp.ONE; rfl
end Refine.Helped.Gate
