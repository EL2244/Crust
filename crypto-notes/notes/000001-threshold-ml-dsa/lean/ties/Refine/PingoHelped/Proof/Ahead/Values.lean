import Refine.PingoHelped.Proof.Ahead.Planes
import Refine.PingoHelped.Proof.Ahead.Masks
import Refine.PingoHelped.Proof.Ahead.Sums
import Refine.PingoHelped.Proof.Ahead.Fold
/-! # Helpers ahead: the values at the places of deposits -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

theorem signing_length (hn : Γ.row.active ≤ Γ.row.T) : (signing Γ).length = Γ.row.active := by simp [signing, hn]
theorem signing_take (hn : Γ.row.active ≤ Γ.row.T) (k : ℕ) (hk : k < Γ.row.active) :
    (signing Γ).take (k + 1) = (signing Γ).take k ++ [⟨k, by omega⟩] := by
  rw [List.take_succ_eq_append_getElem (by rw [signing_length hn]; exact hk)]; simp [signing]
theorem each_length {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  simp [List.length_flatMap, h, mul_comm]
theorem prover_length (R : Rig Γ) (Z : Form) (pid μ s a) : (ofProver R Z pid μ s a).length = Z.places := by
  unfold ofProver Form.places; split <;> simp
theorem lengths_of (R : Rig Γ) (hn : Γ.row.active ≤ Γ.row.T) (Z : Form) (pid μ) (s b n : ℕ) : (ofPool R pid).1.length = 1 + 128 * Γ.row.active ∧ (ofPool R pid).2.length = 1 ∧
    (screens R pid s).1.length = 1 + Γ.row.active ∧ (screens R pid s).2.length = 1 + Γ.row.active ∧
    (ofSeries R Z pid μ s).1.length = Z.ofSeries Γ ∧ (ofSeries R Z pid μ s).2.length = 1 + Γ.row.active ∧ (ofBlock R pid b n).length = n := by
  refine ⟨?_, by simp [ofPool, handedL], by simp [screens, common, add_comm], by simp [screens, commonL, add_comm], ?_, by simp [ofSeries, handedL, screens, commonL, add_comm],
    by simp [ofBlock, handedL]⟩
  · simp only [ofPool, handed, List.length_mapIdx, List.length_cons]
    rw [each_length _ _ 128 (by simp), signing_length hn, add_comm]
  · simp only [ofSeries, handed, List.length_mapIdx, List.length_append]
    rw [each_length _ _ _ (prover_length R Z pid μ s), signing_length hn]
    simp [screens, common, Form.ofSeries]; ring

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem small_weight : binary.lagrange p.set.len p.place ⦃ r => R.τ.byte r.val = R.π.weight R.K.j ⦄ := by
  have l : p.set.len.val = Γ.row.T := by simpa using c.set.1
  exact spec_mono (lagrange_spec R c.facts.2.2.2.1 _ _ l.le c.place) fun r hr => by rw [hr, weight_eq, l]
theorem new_spec (pid : Digest) (m) {μ} (hm : Holds m.val.val μ) (hl : μ.length = if Z.coin then 31 * Z.series else 0) :
    values.Held.new p pid z m ⦃ h => Keeps R p Z z h (bytes pid.val) μ ⦄ := by
  unfold values.Held.new
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with small_spec c as ⟨w, hw⟩
  step with commonL_spec c (labelled "pingo/helped-blind-l" (by simp)) w.deref (by simpa using hw) pid.to_slice (by simp) 1#usize (by simp) as ⟨y, hy⟩
  have ly : y.val.val.length = 1 := by rw [hy.length]; simp [commonL]
  step as ⟨t, ht⟩
  step with Vl.phi_spec c as ⟨φ, hφ⟩
  step with basis_spec c.words z.coin as ⟨b, hb⟩
  step with blind_spec c pid as ⟨f, hf⟩
  step with small_weight c as ⟨u, hu⟩
  step with scale_spec R.τ t u as ⟨t', ht'⟩
  refine ⟨rfl, rfl, hφ, hw, fun e => hb (c.sizes.1.trans e), ⟨hf, ?_⟩, hm, hl⟩
  rw [to_slice_val] at hy
  have := (eachL_of hy).2 0 (by omega)
  rw [ht', hu, twin, ht, show bigVal R.τ _ = _ from this]
  simp [commonL]
variable {h pid μ} (k : Keeps R p Z z h pid μ)
include k
theorem of_pool_spec : values.Held.of_pool h p ⦃ r => HoldBoth R.τ r (ofPool R pid) ⦄ := by
  have fc := c.facts; have en := c.signers; have ez := k.sizes; have := @usize_big; subst ez
  unfold values.Held.of_pool
  simp only [show params.KAPPA = 128#usize by simp [params.KAPPA]]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
  refine Vl.term_spec c _ fun w hw => ?_
  step with mul_is hw k.blinds.1 as ⟨one, h1⟩
  step with Cl.push_is (v := alloc.vec.Vec.with_capacity field.Fe i1) (l := []) ⟨by simp, rfl⟩ (by simp) h1 as ⟨v, hv⟩
  let u (a : Place Γ) := (range 128).map fun t => term R pid * pointOf R a fun U => R.K.kappaPieces pid 0 a t U
  refine spec_bind (Pₘ := fun y : zeroize.Zeroizing (alloc.vec.Vec field.Fe) => Holds y.val.val (term R pid :: (signing Γ).flatMap u)) ?_ fun y hy => ?_
  · unfold values.Held.of_pool_loop
    refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) => Holds y.val.val (term R pid :: ((signing Γ).take n).flatMap u))
      _ _ _ _ (by simp) (by simpa [term] using hv) ?_ ?_
    · intro a it it' y ha e g
      simp only [values.Held.of_pool_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      have aT : a.val < Γ.row.T := by omega
      refine spec_bind (Vl.kappa_points_spec c h.pid ⟨a.val, aT⟩ a rfl) fun q hq => ?_
      have hq' : Holds q.ints.deref.val _ := deref_val q.ints ▸ hq
      have ll : (((signing Γ).take a.val).flatMap u).length ≤ 128 * 17 := by
        rw [each_length _ _ 128 fun _ => by simp [u], List.length_take]; omega
      refine spec_bind (Vl.add_times_spec h1 q.ints.deref hq' y.val g (by rw [List.length_cons, List.length_map, List.length_range]; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [signing_take fc.2.1 _ (by omega), List.flatMap_append]
      simpa [u, k.pool, term, Function.comp_def] using hv'
    · intro it it' y e g
      simp only [values.Held.of_pool_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [signing_length fc.2.1, en])] at g⟩
  step with handed_spec c h.pid values.kind.POOL 0#usize _ (by exact hy) as ⟨s1, g1⟩
  refine spec_bind (handed_big_spec c h.pid values.kind.POOL 0#usize _ (v := [twin R pid])
    (by simp [HoldsL, k.blinds.2, alloc.slice.Slice.into_vec])) fun s2 g2 => (spec_ok _).2 ?_
  rw [k.pool, show values.kind.POOL.val = 0 by simp [values.kind.POOL]] at g1 g2
  exact ⟨g1, g2⟩
theorem screens_spec (s : Usize) : values.Held.screens h p s ⦃ a => HoldBoth R.τ (a.prime, a.binary) (screens R pid s.val) ⦄ := by
  have fc := c.facts; have en := c.signers; have ez := k.sizes; have := @usize_big; subst ez
  unfold values.Held.screens
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, lift,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with input_one c.words h.pid s as ⟨x, hx, lx⟩
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have sm : SmallIs R p.seeds h.small.deref.val := by simpa using k.small
  step with common_spec c (labelled "pingo/helped-screen-p" (by simp)) x.deref (by simp [lx]) 1#usize (by simp) as ⟨a, ha⟩
  have la : a.val.val.length = 1 := by rw [ha.length]; simp [common]
  step with extend_spec' field.Fe.Insts.CoreCloneClone (fun _ => rfl) (alloc.vec.Vec.with_capacity _ i) a.val.deref (by simp [la]; omega) as ⟨v1, h1⟩
  step with common_spec c (labelled "pingo/helped-factor-p" (by simp)) x.deref (by simp [lx]) h.sizes.signers (by omega) as ⟨b, hb⟩
  have lb : b.val.val.length = h.sizes.signers.val := by rw [hb.length]; simp [common]
  step with extend_spec' field.Fe.Insts.CoreCloneClone (fun _ => rfl) v1 b.val.deref (by simp [h1, la, lb]; omega) as ⟨v2, h2⟩
  step with commonL_spec c (labelled "pingo/helped-screen-l" (by simp)) _ sm x.deref (by simp [lx]) 1#usize (by simp) as ⟨d, hd⟩
  have ld : d.val.val.length = 1 := by rw [hd.length]; simp [commonL]
  step with extend_spec' binary.Big.Insts.CoreCloneClone (fun _ => rfl) (alloc.vec.Vec.with_capacity _ i1) d.val.deref (by simp [ld]; omega) as ⟨v3, h3⟩
  step with commonL_spec c (labelled "pingo/helped-factor-l" (by simp)) _ sm x.deref (by simp [lx]) h.sizes.signers (by omega) as ⟨e, he⟩
  have le : e.val.val.length = h.sizes.signers.val := by rw [he.length]; simp [commonL]
  step with extend_spec' binary.Big.Insts.CoreCloneClone (fun _ => rfl) v3 e.val.deref (by simp [h3, ld, le]; omega) as ⟨v4, h4⟩
  rw [deref_val, hx, k.pool] at ha hb hd he
  rw [en] at hb he
  exact ⟨by simpa [h2, h1, screens] using holds_append ha hb, by simpa [h4, h3, screens] using hd.append he⟩
theorem bits_spec (s : Usize) (points : Bool) : values.Held.bits h p s points ⦃ r =>
    nats r.own.val = (ofFn fun l => if Signs R then Coin.bitSum R.K.j (seriesBit R pid s.val R.K.j l) else 0) ∧ (points = true →
      Holds r.points.val ((signing Γ).flatMap fun a => ofFn fun l => pointOf R a fun U => (seriesBit R pid s.val a l U).toNat)) ⦄ := Vl.bits_spec c k s points
theorem first_spec' (s : Usize) (hs : s.val < Z.series) {w v} (hw : Is w v) : values.Held.first h s w ⦃ r =>
    Z.coin = true → Upto r.val.val 47 fun i => v * (onPowers (μ.drop (31 * s.val)))[i]! ⦄ := by
  unfold values.Held.first
  have ec : h.sizes.coin = Z.coin := k.sizes ▸ c.sizes.1
  have := c.sizes.2.2.2.2.2.2.1; have := @usize_big
  split
  swap
  · rename_i d
    exact (spec_ok _).2 fun e => absurd (ec.trans e) d
  rename_i d
  have d : Z.coin = true := ec ▸ d
  have lm : μ.length = 31 * Z.series := by simpa [d] using k.powers.2
  have lp := k.powers.1.length
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show powers.TOP = 30#usize by simp [powers.TOP]]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  rw [hi] at h1; rw [h2, h3] at h4
  step as ⟨x, hx, lx⟩
  have hx' : Holds x.val ((μ.drop (31 * s.val)).take 31) := by
    refine ⟨fun y hy => k.powers.1.1 y ?_, ?_⟩
    · rw [hx] at hy; exact List.mem_of_mem_drop (List.mem_of_mem_take hy)
    · rw [hx, List.slice, List.map_take, List.map_drop, k.powers.1.2, h1, show i4.val - (30 + 1) * s.val = 31 by omega]
  step with at_spec c.words (k.basis d) x hx' (by simp; omega) as ⟨y, hy⟩
  have e : onPowers ((μ.drop (31 * s.val)).take 31) = onPowers (μ.drop (31 * s.val)) :=
    List.map_congr_left fun i _ => Finset.sum_congr rfl fun u hu => by simp [List.getElem?_take_of_lt (Finset.mem_range.1 hu)]
  rw [e] at hy
  have ly : y.val.val.length = 47 := by simpa [onPowers] using hy.length
  obtain ⟨W, eW⟩ : ∃ W : ℕ → F, ∀ i, (onPowers (μ.drop (31 * s.val)))[i]! = W i := ⟨_, fun _ => rfl⟩
  have hW := hy.get
  simp only [eW] at hW ⊢
  unfold values.Held.first_loop
  refine index_loop _ (fun n (r : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) => Each Is r.val.val 47 fun i => if i < n then v * W i else W i)
    _ _ _ _ (by simp) ⟨ly, by simpa using hW⟩ ?_ ?_
  · intro n it it' r hn e g
    have hn : n.val < 47 := by simpa [ly] using hn
    have := g.1
    simp only [values.Held.first_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨f, hf⟩
    step with mul_is hw (show Is f (W n.val) by simpa [hf] using g.2 n.val (by omega)) as ⟨f1, k1⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (g.set _ k1).congr fun j _ => ?_
    by_cases q : j = n.val
    · subst q; simp
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' r e g
    simp only [values.Held.first_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun _ => ⟨g.1.ge, fun i hi => ?_⟩⟩
    have := g.2 i (g.1 ▸ hi)
    rw [getElem!_pos _ i (g.1 ▸ hi)]
    simpa [ly, hi] using this
theorem weigh_spec (s : Usize) (a : Place Γ) (o : Usize) (ho : o.val = a) (sums first : Slice field.Fe)
    (hs : Holds sums.val (ofFn fun l => pointOf R a fun U => (seriesBit R pid s.val a l U).toNat))
    (hf : Z.coin = true → Upto first.val 47 fun i => Γ.places.weight R.K.j * (onPowers (μ.drop (31 * s.val)))[i]!)
    (out : alloc.vec.Vec field.Fe) {u} (hu : Holds out.val u) (lu : u.length < 2 ^ 20) :
    values.Held.weigh h p s o sums first out ⦃ r => Holds r.val (u ++ ofProver R Z pid μ s.val a) ⦄ := by
  unfold values.Held.weigh
  have ec : h.sizes.coin = Z.coin := k.sizes ▸ c.sizes.1
  step with Vl.early_points_spec c h.pid s a o ho as ⟨e, he⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = if Z.coin then 41 else 19) ?_ fun n hn => ?_
  · unfold Sizes.folds
    rw [ec]
    split
    · simp only [show fold.POINTS = 30#usize by simp [fold.POINTS], show fold.SECOND = 11#usize by simp [fold.SECOND]]
      step as ⟨n, hn⟩
      omega
    · exact (spec_ok _).2 (by simp [params.FOLD])
  step with Vl.late_points_spec c h.pid s a o ho n (by rw [hn]; split <;> simp) as ⟨l, l1, l2⟩
  refine Vl.term_spec c _ fun w hw => ?_
  step with mul_is hw k.blinds.1 as ⟨one, h1⟩
  rw [k.pool] at he l1 l2
  rw [ec]
  step with Vl.add_masks_spec Z.coin h1 first e.ints.deref l.ints.deref l.fields.deref hf (by simpa using he) (by simpa using l1) (by simpa [hn] using l2)
    out hu lu as ⟨r, hr⟩
  refine spec_mono (Vl.add_times_spec h1 sums hs r hr (by simp; split <;> simp <;> omega)) fun r' h' => ?_
  rw [List.append_assoc, List.map_ofFn] at h'
  exact h'
theorem of_series_spec (s : Usize) (hs : s.val < Z.series) (a) (ha : HoldBoth R.τ (a.prime, a.binary) (screens R pid s.val)) :
    values.Held.of_series h p s a ⦃ r => HoldBoth R.τ r (ofSeries R Z pid μ s.val) ⦄ := by
  have fc := c.facts; have en := c.signers; have ez := k.sizes; have := @usize_big; subst ez
  obtain ⟨-, -, l1, l2, -⟩ := lengths_of R fc.2.1 Z pid μ s.val 0 0
  have pl : Z.places ≤ 343 := by unfold Form.places; split <;> omega
  unfold values.Held.of_series
  refine Vl.term_spec c _ fun w hw => ?_
  step with small_weight c as ⟨sm, hsm⟩
  step with first_spec' c k s hs hw as ⟨first, hf⟩
  step with bits_spec c k s true as ⟨bits, _, hb⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ fun n _ => ?_
  · unfold Sizes.of_series Sizes.places SUMMED
    simp only [show fold.ROWS_OF_A = 17#usize by simp [fold.ROWS_OF_A], show fold.SECOND = 11#usize by simp [fold.SECOND], params.ENTRIES,
      show params.DIM = 257#usize by simp [params.DIM], show params.SCORE_BITS = 13#usize by simp [params.SCORE_BITS],
      show params.FOLD = 19#usize by simp [params.FOLD], show params.LEAF = 258#usize by simp [params.LEAF], show params.LATER = 53#usize by simp [params.LATER]]
    split <;> step*
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (Pₘ := fun y : zeroize.Zeroizing (alloc.vec.Vec field.Fe) => Holds y.val.val ((signing Γ).flatMap (ofProver R Z pid μ s.val))) ?_ fun y hy => ?_
  · unfold values.Held.of_series_loop0
    let u (a : Place Γ) := ofFn fun l => pointOf R a fun U => (seriesBit R pid s.val a l U).toNat
    have lb : bits.points.val.length = 13 * Γ.row.active := by rw [hb.length, each_length _ _ 13 (by simp), signing_length fc.2.1]
    refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) => Holds y.val.val (((signing Γ).take n).flatMap (ofProver R Z pid μ s.val)))
      _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
    · intro q it it' y hq e g
      simp only [values.Held.of_series_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, show params.SCORE_BITS = 13#usize by simp [params.SCORE_BITS]]
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨x, hx, lx⟩
      have hx' : Holds x.val (u ⟨q.val, by omega⟩) := by
        refine ⟨fun y hy => hb.1 y (by rw [hx] at hy; exact List.mem_of_mem_drop (List.mem_of_mem_take hy)), ?_⟩
        have e : signing Γ = (signing Γ).take q.val ++ ⟨q.val, by omega⟩ :: (signing Γ).drop (q.val + 1) := by
          rw [← List.singleton_append, ← List.append_assoc, ← signing_take fc.2.1 _ (by omega), List.take_append_drop]
        rw [hx, List.slice, List.map_take, List.map_drop, hb.2, e, List.flatMap_append, List.flatMap_cons,
          List.drop_left' (by rw [each_length _ _ 13 (by simp)]; simp [signing_length fc.2.1]; omega), List.take_left' (by simp; omega)]
      refine spec_bind (weigh_spec c k s ⟨q.val, by omega⟩ q rfl x first.val.deref hx' (by simpa using hf) y.val g
        (by rw [each_length _ _ _ (prover_length R Z pid μ s.val)]; simp; nlinarith [min_le_left q.val (signing Γ).length])) fun v' hv' => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [signing_take fc.2.1 _ (by omega), List.flatMap_append]; simpa using hv'⟩
    · intro it it' y e g
      simp only [values.Held.of_series_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [signing_length fc.2.1, en])] at g⟩
  unfold values.Held.of_bits
  simp only [lift, bind_tc_ok, bind_assoc]
  step with input_one c.words h.pid s as ⟨x, hx, lx⟩
  step with bitsL_spec c (t := values.SERIES) (by unfold values.SERIES; exact labelled "pingo/helped-series" (by simp)) h.small.deref (by simpa using k.small)
    x.deref (by simp [lx]) 1#usize (by simp) as ⟨Y, hY⟩
  rw [deref_val, hx, k.pool] at hY
  have lY : Y.val.val.length = 1 := by simpa using hY.length
  step as ⟨i1, _⟩
  step as ⟨b, eb⟩
  step with times_spec R.τ h.twin b as ⟨b1, hb1⟩
  step as ⟨v5, h5⟩
  · simp; omega
  have vb : bigVal R.τ b = bitsL R "pingo/helped-series" (input pid [s.val]) 0 := by simpa [eb, IsL] using (eachL_of hY).2 0 (by omega)
  let A := (screens R pid s.val).1; let B := (screens R pid s.val).2
  let base := (signing Γ).flatMap (ofProver R Z pid μ s.val)
  have lbase : base.length ≤ 343 * 17 := by
    rw [each_length _ _ _ (prover_length R Z pid μ s.val), signing_length fc.2.1]; exact Nat.mul_le_mul pl (by omega)
  let top := twin R pid * bitsL R "pingo/helped-series" (input pid [s.val]) 0
  refine spec_bind (Pₘ := fun r => HoldBoth R.τ r (base ++ (A.drop 1).map (Γ.places.weight R.K.j * · * A[0]!), top :: (B.drop 1).map (R.π.weight R.K.j * · * B.headD 0))) ?_ ?_
  · unfold values.Held.of_series_loop1
    have a1 := ha.1.length; have a2 := ha.2.length
    dsimp only at a1 a2
    have lB : B.length = 1 + Γ.row.active := l2
    refine index_loop _ (fun n r => HoldBoth R.τ r (base ++ ((A.drop 1).take n).map (Γ.places.weight R.K.j * · * A[0]!),
      top :: ((B.drop 1).take n).map (R.π.weight R.K.j * · * B.headD 0))) _ _ _ _ (by simp) ⟨by simpa using hy, by simp [HoldsL, h5, hb1, vb, k.blinds.2, top]⟩ ?_ ?_
    · rintro q it it' ⟨o, t⟩ hq e ⟨g1, g2⟩
      have lt := g2.length
      dsimp only at g1 g2 lt
      simp only [values.Held.of_series_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨i, hi⟩
      step as ⟨f, ef⟩
      step with mul_is hw (ef ▸ ha.1.get _ _) as ⟨f1, k1⟩
      step as ⟨f2, ef2⟩
      step with mul_is k1 (ef2 ▸ ha.1.get _ _) as ⟨f3, k3⟩
      step with Cl.push_is g1 (by simp; omega) k3 as ⟨o', ho⟩
      step as ⟨i', hi'⟩
      step as ⟨d, ed⟩
      step as ⟨d1, ed1⟩
      step with times_spec R.τ d d1 as ⟨d2, k4⟩
      step with scale_spec R.τ d2 sm as ⟨d3, k5⟩
      step as ⟨t', ht⟩
      have e1 := (eachL_of ha.2).2 i'.val (by dsimp only; omega); have e2 := (eachL_of ha.2).2 0 (by dsimp only; omega)
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by simp [A]; omega), List.map_append, ← List.append_assoc]
        rw [getElem!_pos _ i.val (by omega)] at ho
        simpa [A, base, hi, add_comm 1 q.val] using ho
      · rw [List.take_succ_eq_append_getElem (l := B.drop 1) (by rw [List.length_drop, lB]; omega), List.map_append, ← List.cons_append]
        dsimp only
        rw [ht]
        refine g2.append ?_
        have v1 : bigVal R.τ d = (B.drop 1)[q.val]'(by rw [List.length_drop, lB]; omega) := by
          rw [ed, show bigVal R.τ _ = _ from e1, List.getElem_drop, hi']; exact List.getD_eq_getElem B _ (by omega)
        have v2 : bigVal R.τ d1 = B.headD 0 := by
          rw [ed1, show bigVal R.τ _ = _ from e2]; simp only [B]; cases (screens R pid s.val).2 <;> rfl
        simp only [HoldsL, List.map, k5, k4, hsm, v1, v2, mul_assoc]
    · rintro it it' ⟨o, t⟩ e g
      simp only [values.Held.of_series_loop1.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [A]; omega), List.take_of_length_le (by simp [B]; omega)] at g
      exact (spec_ok (done (o, t))).2 ⟨_, rfl, g⟩
  rintro ⟨o, t⟩ ⟨g1, g2⟩
  simp only [uncurry_apply_pair]
  step with handed_spec c h.pid values.kind.SERIES s _ (by exact g1) as ⟨s1, j1⟩
  step with handed_big_spec c h.pid values.kind.SERIES s _ (by exact g2) as ⟨s2, j2⟩
  rw [k.pool, show values.kind.SERIES.val = 1 by simp [values.kind.SERIES]] at j1 j2
  exact ⟨j1, j2⟩
theorem of_block_spec (b n : Usize) (hn : n.val ≤ Z.attempts) : values.Held.of_block h p b n ⦃ r => HoldsL R.τ r.val.val (ofBlock R pid b.val n.val) ⦄ := by
  have ez := k.sizes; have := c.sizes.2.2.2.2.2.2.2.2.1; subst ez
  unfold values.Held.of_block values.Held.of_scores
  simp only [lift, bind_tc_ok, bind_assoc, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  step with input_one c.words h.pid b as ⟨x, hx, lx⟩
  step with bitsL_spec c (t := seeds.BIT) (by unfold seeds.BIT; exact labelled "pingo/bit" (by simp)) h.small.deref (by simpa using k.small)
    x.deref (by simp [lx]) n (by omega) as ⟨Y, hY⟩
  rw [deref_val, hx, k.pool] at hY
  let W := bitsL R "pingo/bit" (input pid [b.val])
  refine spec_bind (Pₘ := fun r : zeroize.Zeroizing (alloc.vec.Vec binary.Big) => Each (IsL R.τ) r.val.val n.val fun i => twin R pid * W i) ?_ fun y hy => ?_
  · unfold values.Held.of_block_loop
    have lY : Y.val.val.length = n.val := by simpa using hY.length
    refine index_loop _ (fun m (r : zeroize.Zeroizing (alloc.vec.Vec binary.Big)) => Each (IsL R.τ) r.val.val n.val fun i => if i < m then twin R pid * W i else W i)
      _ _ _ _ (by simp) ⟨lY, fun i hi => by simpa [lY ▸ hi] using (eachL_of hY).2 i hi⟩ ?_ ?_
    · intro m it it' r hm e g
      have := g.1
      simp only [values.Held.of_block_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨f, hf⟩
      step with times_spec R.τ h.twin f as ⟨f1, k1⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, ?_⟩
      dsimp only
      rw [hb, alloc.vec.Vec.set_val_eq]
      have old : bigVal R.τ f = W m.val := by simpa [hf, IsL] using g.2 m.val (by omega)
      refine (g.set _ (show IsL R.τ f1 (twin R pid * W m.val) by rw [IsL, k1, old, k.blinds.2])).congr fun j _ => ?_
      by_cases q : j = m.val
      · subst q; simp
      · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
    · intro it it' r e g
      simp only [values.Held.of_block_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g.congr fun i hi => if_pos hi⟩
  step with handed_big_spec c h.pid values.kind.BLOCK b _ (by exact hy.holdsL) as ⟨s, j⟩
  rwa [k.pool, show values.kind.BLOCK.val = 2 by simp [values.kind.BLOCK]] at j
theorem gap_spec (s : Usize) (hs : s.val < Z.series) (hc : Z.coin = true) {x v} (hx : Is x v) :
    values.Held.gap h s x ⦃ r => Is r (μ[31 * s.val + 1]! - v * blind R pid) ⦄ := by
  unfold values.Held.gap
  have := c.sizes.2.2.2.2.2.2.1; have := @usize_big
  have lm : μ.length = 31 * Z.series := by simpa [hc] using k.powers.2
  have lp := k.powers.1.length
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show powers.TOP = 30#usize by simp [powers.TOP]]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  rw [hi] at h1
  step as ⟨i2, h2⟩
  step as ⟨f, hf⟩
  step with mul_is hx k.blinds.1 as ⟨f1, k1⟩
  exact spec_mono (sub_is (hf ▸ k.powers.1.get _ _) k1) fun r hr => by rwa [show i2.val = 31 * s.val + 1 by omega] at hr
omit c k in
theorem heldValues : Values := fun hw _ R p turns Z z hp hc hz => have c : Rigged R p Z z := ⟨hw, ⟨turns, hp⟩, hc, hz⟩
  ⟨Keeps R p Z z, fun pid m _ => new_spec c pid m, fun _ _ _ k => ⟨of_pool_spec c k, fun s hs =>
    ⟨spec_mono (screens_spec c k s) fun a ha => ⟨ha, of_series_spec c k s hs a ha⟩, spec_mono (bits_spec c k s false) fun _ h => h.1⟩, of_block_spec c k⟩⟩

end Refine.PingoHelped.Ahead
