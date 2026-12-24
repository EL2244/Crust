import Refine.Nunatak.Proof.Check.Prover
import Refine.Nunatak.Proof.Check.Congr
/-! # A verifier's side -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (pt sum_Icc_one takeAt_congr width_pos claimAt shares₀ sharesL Sent posOf pairOf)

variable {pr : List ℕ} {C : Coins R} {first : Bool} {t l : List B} {g : ℕ → ℕ → R.E} {k : ℕ}
/-- The side once level k is open. -/
structure Opened (S : nunatak.proof.Side F B) (first : Bool) (pr : List ℕ) (t l : List B) (C : Coins R) (g : ℕ → ℕ → R.E)
    (k : ℕ) : Prop where
  fixed : nats S.products.val = pr ∧ S.slots.val = pr.sum ∧ S.weighted = first ∧ nats S.blocks.val = widths pr.sum ∧
    S.done.val = k ∧ Capped pr
  omega : Held R S.omega.val pr.length C.w
  table : k + 1 ≤ (if first then 1 else 2) → Wide (R := R) S.table.val t pr.sum
  sums : k = 0 → Held R S.vector.val 16 fun x => shares₀ R.φ pr (tab R l) C.w (g 0) (x + 1)
  lanes : k = 1 → Held R S.lanes.val 16 (lanesAt (C.pts 0)) ∧ (first → Held R S.vector.val (stride pr.sum) (vec true pr t C 1).1)
  eta : 1 ≤ k → R.wf S.eta ∧ R.val S.eta = claimAt R.φ R.nd pr (tab R l) C.w g C.pts k
  vector : 2 ≤ k → Padded S.vector.val (vec first pr t C k) (width pr.sum k)
theorem SideAt.ended {S : nunatak.proof.Side F B} (h : SideAt S first pr t l C g k) {i : Usize} (hi : i.val = 6) :
    SideAt { S with done := i } first pr t l C g 6 := by
  obtain ⟨a, b, c, d, -, cap, -⟩ := h
  refine ⟨a, b, c, d, hi, cap, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (split <;> omega)

variable (L : Laws fi R)
include L
theorem claim_spec (S : nunatak.proof.Side F B) (h : SideAt S first pr t l C g k) (a : 1 ≤ k) (b : k ≤ 4) (ρ : F) (w : R.wf ρ)
    (e : R.val ρ = pt C.pts (k - 1)) : nunatak.proof.Side.claim fi S ρ ⦃ x => R.wf x ∧
      R.val x = claimAt R.φ R.nd pr (tab R l) C.w g C.pts k ⦄ := by
  obtain ⟨-, -, -, -, hd, cap, -, -, -, -, h1, -, hs, -⟩ := h
  unfold nunatak.proof.Side.claim
  rw [if_neg (fun x => by have : S.done.val = 5 := by rw [x, levels_val]
                          omega), bind_tc_ok]
  obtain rfl | ⟨j, rfl⟩ : k = 1 ∨ ∃ j, k = j + 2 := by
    by_cases x : k = 1
    exacts [.inl x, .inr ⟨k - 2, by omega⟩]
  · have h := h1 rfl
    refine spec_mono (evaluate_spec L 1#u32 _ ρ (by simp [h.1]) (by simp [h.1]) (by simpa using h.2.1) w) fun x hx => ⟨hx.1, ?_⟩
    rw [hx.2, e, deref_val, h.1]
    exact takeAt_congr _ _ _ (fun y hy => by
      have := mem_Icc.1 hy
      simp at this
      simpa [show y - 1 + 1 = y by omega] using h.2.2 (y - 1) (by omega)) _
  · have h := hs (by omega) b
    have p := width_pos pr.sum (j + 1)
    have q := width_le cap.1 (k := j + 1) (by omega) (by omega)
    simp only [show j + 2 - 1 = j + 1 from rfl] at h e
    refine spec_mono (evaluate_spec L 1#u32 _ ρ (by simp [h.1]; omega) (by simp [h.1]; omega) (by simpa using h.2.1) w)
      fun x hx => ⟨hx.1, ?_⟩
    rw [hx.2, e, deref_val, h.1, show (1#u32).val + (2 * width pr.sum (j + 1) - 1) - 1 = 2 * width pr.sum (j + 1) - 1 by simp]
    exact takeAt_congr _ _ _ (fun y hy => by
      have := mem_Icc.1 hy
      simp at this
      simpa [show y - 1 + 1 = y by omega] using h.2.2 (y - 1) (by omega)) _
theorem advance_spec (S : nunatak.proof.Side F B) (h : SideAt S first pr t l C g k) (a : 1 ≤ k) (b : k ≤ 4) (ρ η : F) (w : R.wf ρ)
    (e : R.val ρ = pt C.pts (k - 1)) (wη : R.wf η) (eη : R.val η = claimAt R.φ R.nd pr (tab R l) C.w g C.pts k) :
    nunatak.proof.Side.advance fi { S with eta := η } ρ ⦃ S' => Opened S' first pr t l C g k ⦄ := by
  obtain ⟨hp, hn, hw, hb, hd, cap, -, -, ht, hω, -, h2, -, h3, h4, -⟩ := h
  have wipe := wipe_spec L; have swipe := swipe_spec L
  replace hω := hω a (by omega)
  unfold nunatak.proof.Side.advance
  dsimp only
  split
  · rename_i d
    obtain rfl : k = 1 := by rw [← hd, d]; rfl
    replace ht := ht (by split <;> omega)
    have lanes := basis_lanes L ρ w
    rw [e] at lanes
    simp only [lift, bind_tc_ok]
    step with lanes as ⟨a, ha⟩
    split
    · rename_i x
      obtain rfl : first = true := hw ▸ x
      have at' := at_lanes_spec L S.table.deref a.deref _ (by simpa using ht.1) (by simpa using ha.1)
        (by simpa using ht.2.1) (by simpa using ha.2.1)
      step with at' as ⟨x, hx⟩
      have weigh := weigh_vec L x.slice S.products.deref S.omega.deref (by simpa using hp) cap
        (by simpa using hω) ht ha (by simp only [deref_val] at hx; exact hx)
      simp only [alloc.vec.Vec.deref_mut]
      step with weigh as ⟨y, hy⟩
      step with swipe
      exact ⟨⟨hp, hn, hw, hb, hd, cap⟩, hω, by simp, by omega, fun _ => ⟨ha, fun _ => hy⟩, fun _ => ⟨wη, eη⟩, by omega⟩
    · rename_i x
      exact .ret ⟨⟨hp, hn, hw, hb, hd, cap⟩, hω, fun _ => ht, by omega, fun _ => ⟨ha, fun y => absurd (hw ▸ y) x⟩,
        fun _ => ⟨wη, eη⟩, by omega⟩
  · rename_i d
    have : k ≠ 1 := fun x => d (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have jb : j ≤ 2 := by omega
    have folded : nunatak.proof.Side.folded fi { S with eta := η } ρ ⦃ x S' =>
        Held R x.val (vec first pr t C (j + 2)).2 (vec first pr t C (j + 2)).1 ∧ { S' with table := S.table } = { S with eta := η } ⦄ := by
      unfold nunatak.proof.Side.folded
      dsimp only
      step as ⟨i, hi⟩
      have blocks := blocks_at S.blocks hb i (by omega)
      step with blocks as ⟨m, hm⟩
      rw [show i.val + 1 = j + 1 by omega] at hm
      have basis := basis_one L m (hm ▸ width_pos _ _) (hm ▸ width_le cap.1 (by omega) (by omega)) ρ w
      rw [hm, e] at basis
      simp only [lift, bind_tc_ok]
      step with basis as ⟨c, hc⟩
      have fold (x : j = 0 → first = true) := fold_vec L (pr := pr) (C := C) (first := first) (t := t) S.vector.deref c.deref j (by
        interval_cases j
        · obtain rfl := x rfl; rw [deref_val]; exact (h2 rfl).2 rfl
        · simpa using h3 rfl
        · simpa using h4 rfl) (by simpa using hc)
      split
      · rename_i d2
        obtain rfl : j = 0 := by have : S.done.val = 2 := by rw [d2]; rfl
                                 omega
        split
        · rename_i x
          have fold := fold fun _ => hw ▸ x
          step with fold as ⟨y, hy⟩
          step with wipe
          exact hy
        · rename_i x
          obtain rfl : first = false := by simpa [hw] using x
          have lanes := fold_lanes_vec L S.table.deref S.lanes.deref c.deref (by simpa using ht le_rfl) (by simpa using (h2 rfl).1)
            (by simpa using hc)
          step with lanes as ⟨y, hy⟩
          step with swipe
          step with wipe
          exact hy
      · rename_i d2
        have fold := fold fun x => absurd (UScalar.eq_of_val_eq (by rw [hd, x]; rfl)) d2
        step with fold as ⟨y, hy⟩
        step with wipe
        exact hy
    step with folded as ⟨x, S', hx, hS⟩
    obtain ⟨tb, rfl⟩ : ∃ tb, S' = { S with eta := η, table := tb } := ⟨S'.table, by cases S'; cases S; simp_all⟩
    step with wipe
    step as ⟨i, hi⟩
    have blocks := blocks_at S.blocks hb i (by omega)
    step with blocks as ⟨m, hm⟩
    rw [show i.val + 1 = j + 2 by omega] at hm
    have pos := width_pos pr.sum (j + 2)
    have top := width_le cap.1 (k := j + 2) (by omega) b
    have le := vec_le (first := first) (t := t) (C := C) cap.1 (j + 2)
    have padded := padded_spec x.len m (by simp [hx.1]; omega) (by omega) (by omega)
    step with padded as ⟨len, hlen⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, hx.1, hm] at hlen
    have pad := pad_vec L x len _ _ pos hx hlen
    step with pad as ⟨y, hy⟩
    exact ⟨⟨hp, hn, hw, hb, hd, cap⟩, hω, by split <;> omega, by omega, by omega, fun _ => ⟨wη, eη⟩, fun _ => hy⟩
theorem open_spec (S : nunatak.proof.Side F B) (h : SideAt S first pr t l C g k) (c : nunatak.proof.Coin F)
    (ag : Agrees R fi C pr.length k c) : nunatak.proof.Side.open fi S c ⦃ r S' =>
      (5 ≤ k ∧ r = .Err .Order ∨ k < 5 ∧ WrongCoin R k c ∧ r = .Err (wrongAbort k c)) ∧ S' = S ∨
      k < 5 ∧ ¬ WrongCoin R k c ∧ Opened S' first pr t l C g k ∧ ∃ n, r = .Ok n ∧ n.val = count pr.sum k ⦄ := by
  have h' := h
  obtain ⟨hp, hn, hw, hb, hd, cap, -, h0, ht, -⟩ := h'
  have swipe := swipe_spec L
  have sent := sent_spec S.slots (hn ▸ cap.1)
  rw [hn] at sent
  unfold nunatak.proof.Side.open
  split
  · rename_i d
    exact .ret (.inl ⟨.inl ⟨hd ▸ levels_val ▸ d, rfl⟩, rfl⟩)
  rename_i d
  have lt : k < 5 := by have : ¬ 5 ≤ S.done.val := levels_val ▸ d; omega
  split
  · rename_i d0
    obtain rfl : k = 0 := by rw [← hd, d0]; rfl
    have len : S.products.len.val = pr.length := by rw [← hp]; simp [nats]
    have wo := weights_of_spec c S.products.len ag len
    step with wo as ⟨r, hr⟩
    rcases hr with ⟨x, rfl⟩ | ⟨x, ω, rfl, hω⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, x, lt]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨el, ll, wl⟩ := h0 rfl
    have sums := lane_sums_spec L S.linear.deref ω.deref (by simp [el, ll, hω.1]) (by simpa [el] using wl) (by simpa using hω.2.1)
    step with sums as ⟨z, hz⟩
    step with swipe
    step with sent as ⟨v, hv⟩
    have at' := sent_at v hv S.done (by omega)
    step with at' as ⟨n, e⟩
    refine .inr ⟨lt, x, ⟨⟨hp, hn, hw, hb, hd, cap⟩, hω, fun _ => ht (by omega), fun _ => ?_, by omega, by omega, by omega⟩, n, rfl,
      hd ▸ e⟩
    simp only [deref_val, hω.1, el] at hz
    refine hz.congr fun y hy => ?_
    rw [shares₀, if_pos (by omega)]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [hω.2.2 j (mem_range.1 hj)]; rfl)
  · rename_i d0
    have pos : 1 ≤ k := Nat.pos_of_ne_zero fun x => d0 (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
    have po := point_of_spec L c pos (by omega) ag
    step with po as ⟨r, hr⟩
    rcases hr with ⟨x, rfl⟩ | ⟨x, ρ, rfl, w, e⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, x, lt]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have claim := claim_spec L S h pos (by omega) ρ w e
    step with claim as ⟨η, wη, eη⟩
    have adv := advance_spec L S h pos (by omega) ρ η w e wη eη
    step with adv as ⟨S', o⟩
    have sent := sent_spec S'.slots (o.fixed.2.1 ▸ cap.1)
    rw [o.fixed.2.1] at sent
    step with sent as ⟨v, hv⟩
    have at' := sent_at v hv S'.done (by rw [o.fixed.2.2.2.2.1]; omega)
    step with at' as ⟨n, e⟩
    exact .inr ⟨lt, x, o, n, rfl, o.fixed.2.2.2.2.1 ▸ e⟩
theorem close_spec (S : nunatak.proof.Side F B) (o : Opened S first pr t l C g k) (lt : k < 5) (x : Slice F) (z : F) {r : ℕ → R.E}
    (hx : Held R x.val (count pr.sum k) r) (hg : ∀ y, Sent pr.sum k y → g k y = r (posOf pr.sum k y)) (wz : R.wf z)
    (ez : k = 4 → R.val z = if first then C.u0 else C.v0) :
    nunatak.proof.Side.close fi S x z ⦃ S' => SideAt S' first pr t l C g (k + 1) ⦄ := by
  obtain ⟨hp, hn, hw, hb, hd, cap⟩ := o.fixed
  have wipe := wipe_spec L
  have := usize_big
  have top := count_le cap.1 lt
  have done : nunatak.proof.Side.completed fi S x z ⦃ y S' => { S' with vector := S.vector } = S ∧
      (k = 0 → Held R y.val 31 fun y => shares₀ R.φ pr (tab R l) C.w (g 0) (y + 1)) ∧
      (1 ≤ k → k ≤ 3 → S' = S ∧ Held R y.val (2 * width pr.sum k - 1) fun y =>
        sharesL (width pr.sum k) (claimAt R.φ R.nd pr (tab R l) C.w g C.pts k) (g k) (y + 1)) ∧
      (k = 4 → Held R S'.vector.val (width pr.sum 4 + 1) (ext (if first then C.u0 else C.v0) (vec first pr t C 4).1) ∧
        Held R y.val (2 * width pr.sum 4 + 1) fun y =>
          sharesL (width pr.sum 4) (claimAt R.φ R.nd pr (tab R l) C.w g C.pts 4) (g 4) y) ⦄ := by
    unfold nunatak.proof.Side.completed
    split
    · rename_i d
      obtain rfl : k = 0 := by rw [← hd, d]; rfl
      have hv := o.sums rfl
      have nodes : nunatak.proof.PSI_NODES ⦃ _ => True ⦄ := by
        have : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
        unfold nunatak.proof.PSI_NODES
        step*
      step with nodes as ⟨i⟩
      have e₁ := extend_values L (alloc.vec.Vec.with_capacity F i) S.vector.deref (by simp [hv.1, alloc.vec.Vec.with_capacity]; omega)
      step with e₁ as ⟨a, ha⟩
      simp only [alloc.vec.Vec.with_capacity, deref_val] at ha
      have ha : a.val = S.vector.val := by simpa using ha
      have e₂ := extend_values L a x (by rw [ha, hv.1, hx.1]; omega)
      step with e₂ as ⟨b, hb'⟩
      step with wipe
      refine ⟨⟨by simp [hb', ha, hv.1, hx.1, count], by rw [hb', ha]; exact hv.2.1.append hx.2.1, fun y hy => ?_⟩, by omega, by omega⟩
      rw [hb', ha, rd_append, hv.1]
      split
      · exact hv.2.2 y ‹_›
      · simp only [shares₀]
        rw [hx.2.2 _ (by simp [count]; omega), if_neg (by omega), hg _ (by simp [Sent]; omega)]
        simp [posOf]
    rename_i d
    have pos : 1 ≤ k := Nat.pos_of_ne_zero fun x => d (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
    obtain ⟨wη, eη⟩ := o.eta pos
    step as ⟨i, hi⟩
    have blocks := blocks_at S.blocks hb i (by omega)
    step with blocks as ⟨m, hm⟩
    rw [show i.val + 1 = k by omega] at hm
    have p := width_pos pr.sum k
    step as ⟨n, hn⟩
    split
    · rename_i d'
      have lt' : k < 4 := by have : n.val < 5 := levels_val ▸ d'; omega
      have cnt : count pr.sum k = 2 * width pr.sum k - 2 := by rw [count, if_neg (by omega), if_neg (by omega)]
      have gv (y : ℕ) (a : 1 ≤ y) (b : y ≤ 2 * width pr.sum k - 1) (c : y ≠ width pr.sum k) :
          g k y = rd R x.val (if y < width pr.sum k then y - 1 else y - 2) := by
        rw [hg y (by simp only [Sent, if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 4 by omega)]; exact ⟨a, b, c⟩), posOf,
          if_neg (by omega), if_neg (by omega), hx.2.2 _ (by split <;> omega)]
      step as ⟨j, hj⟩
      have comp := complete_spec L x j 0#usize S.eta (by simp) (by rw [hx.1]; omega) (by rw [hx.1]; omega) hx.2.1 wη
      step with comp as ⟨y, hy⟩
      rw [hx.1, cnt, show 2 * width pr.sum k - 2 + 1 = 2 * width pr.sum k - 1 by omega, hj, hm] at hy
      refine ⟨by omega, fun _ _ => hy.congr fun q hq => ?_, by omega⟩
      unfold sharesL
      split_ifs with a b b c <;> try omega
      · rw [gv _ (by omega) (by omega) b, if_pos (by omega)]; rfl
      · rw [eη, sum_Icc_one]
        simp only [show (0#usize).val = 0 from rfl, Nat.Ico_zero_eq_range]
        exact congrArg _ (sum_congr rfl fun i hi => by
          have := mem_range.1 hi
          rw [gv _ (by omega) (by omega) (by omega), if_pos (by omega)]; rfl)
      · rw [gv _ (by omega) (by omega) (by omega), if_neg (by omega)]; rfl
    · rename_i d'
      obtain rfl : k = 4 := by have : ¬ n.val < 5 := levels_val ▸ d'; omega
      have cnt : count pr.sum 4 = 2 * width pr.sum 4 := by simp [count]
      have gv (y : ℕ) (b : y ≤ 2 * width pr.sum 4) (c : y ≠ width pr.sum 4) :
          g 4 y = rd R x.val (if y < width pr.sum 4 then y else y - 1) := by
        rw [hg y (by simp only [Sent]; exact ⟨b, c⟩), posOf, if_neg (by omega), if_pos rfl, hx.2.2 _ (by split <;> omega)]
      have hv := o.vector (by omega)
      simp only [Padded, blocks_last, mul_one] at hv
      have pre := prepend_spec L z S.vector.deref (by simp [hv.1]; omega)
      step with pre as ⟨w, hw'⟩
      step with wipe
      have comp := complete_spec L x m 1#usize S.eta (by simp; omega) (by rw [hx.1]; omega) (by rw [hx.1]; omega) hx.2.1 wη
      step with comp as ⟨y, hy⟩
      rw [hx.1, cnt, hm] at hy
      refine ⟨by omega, by omega, ?_, hy.congr fun q hq => ?_⟩
      · rw [hw', deref_val, ← ez rfl]; exact hv.cons wz
      unfold sharesL
      split_ifs with a b b <;> try omega
      · rw [gv _ (by omega) b, if_pos a]
      · rw [eη, show Icc 1 (width pr.sum 4 - 1) = Ico (1#usize).val (width pr.sum 4) by ext; simp; omega]
        exact congrArg _ (sum_congr rfl fun i hi => by
          have := (mem_Ico.1 hi).2
          rw [gv _ (by omega) (by omega), if_pos this])
      · rw [gv _ (by omega) b, if_neg a]
  unfold nunatak.proof.Side.close
  step with done as ⟨y, S', e, h0, hm, h4⟩
  obtain ⟨w, rfl⟩ : ∃ w, S' = { S with vector := w } := ⟨S'.vector, by cases S'; cases S; simp_all⟩
  have clear : ∀ x, zeroize.Zeroize.Blanket.zeroize fi.zeroizeDefaultIsZeroesInst x ⦃ _ => True ⦄ := fun _ => L.wipe.1
  step with clear as ⟨η⟩
  step with wipe
  step as ⟨i, hi⟩
  have same (a : 1 ≤ k) (b : k ≤ 3) : w = S.vector := congrArg (·.vector) (hm a b).1
  refine ⟨hp, hn, hw, hb, by rw [hi, hd], cap, by omega, by omega, o.table, fun _ _ => o.omega, fun a => h0 (by omega), fun a => ?_,
    fun a b => (hm (by omega) (by omega)).2, fun a => ?_, fun a => ?_, fun a => h4 (by omega)⟩
  · rw [same (by omega) (by omega)]; exact o.lanes (by omega)
  · obtain rfl : k = 2 := by omega
    rw [same (by omega) (by omega)]; exact o.vector le_rfl
  · obtain rfl : k = 3 := by omega
    rw [same (by omega) (by omega)]; exact o.vector (by omega)
theorem finish_spec (S : nunatak.proof.Side F B) (h : SideAt S first pr t l C g k) (ρ : F) (w : R.wf ρ) (e : R.val ρ = C.pts 4) :
    nunatak.proof.Side.finish fi S ρ ⦃ r => match r with
      | .Ok p => k = 5 ∧ ¬ IsNode R.nd (R.val ρ) ∧ R.wf p.1 ∧ R.wf p.2 ∧ (R.val p.1, R.val p.2) = pairOf R.φ R.nd pr
          (if first then fun s => C.w (rel pr s) else fun _ => 1) (tab R t) (tab R l) C.w g (if first then C.u0 else C.v0) C.pts
      | .Err e => k ≠ 5 ∧ e = .Order ∨ k = 5 ∧ e = .Malformed ∧ IsNode R.nd (R.val ρ) ⦄ := by
  obtain ⟨-, -, -, -, hd, cap, -, -, -, -, -, -, -, -, -, h5⟩ := h
  unfold nunatak.proof.Side.finish
  split
  · rename_i d
    exact .ret (.inl ⟨fun x => by simp [← UScalar.eq_equiv, levels_val, hd, x] at d, rfl⟩)
  rename_i d
  have d : S.done = nunatak.params.LEVELS := UScalar.eq_of_val_eq (by simpa using d)
  obtain rfl : k = 5 := by rw [← hd, d, levels_val]
  obtain ⟨hv, hs⟩ := h5 rfl
  have top := width_le cap.1 (k := 4) (by omega) le_rfl
  have ch := checked_spec L ρ w
  step with ch as ⟨r, hr⟩
  rcases hr with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, x]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, nunatak.proof.Side.claim, if_pos d]
  have e₁ := evaluate_spec L 0#u32 S.vector.deref ρ (by simp [hv.1]) (by simp [hv.1]; omega) (by simpa using hv.2.1) w
  have e₂ := evaluate_spec L 0#u32 S.shares.deref ρ (by simp [hs.1]) (by simp [hs.1]; omega) (by simpa using hs.2.1) w
  step with e₁ as ⟨a, wa, ea⟩
  step with e₂ as ⟨b, wb, eb⟩
  simp only [deref_val, hv.1, hs.1, show (0#u32).val = 0 from rfl, zero_add, Nat.add_sub_cancel, Nat.sub_zero, e] at ea eb
  refine ⟨x, wa, wb, ?_⟩
  rw [ea, eb, takeAt_congr _ 0 _ (fun y hy => hv.2.2 y (by simp at hy; omega)),
    takeAt_congr _ 0 (2 * width pr.sum 4) (fun y hy => hs.2.2 y (by simp at hy; omega))]
  rfl
theorem side_new (shape : nunatak.proof.Shape) (u m : Slice B) (first : Bool) (C : Coins R) (g) (cap : Capped (products shape))
    (wu : SWf R u.val) (wm : SWf R m.val) : nunatak.proof.Side.new fi shape u m first ⦃ r => match r with
    | .Ok S => u.val.length = 16 * (products shape).sum ∧ SideAt S first (products shape) u.val m.val C g 0
    | .Err e => e = .Malformed ∧ (u.val.length ≠ 16 * (products shape).sum ∨ m.val.length ≠ 16 * (products shape).length) ⦄ := by
  have slots := slots_spec shape cap.1
  have lanes : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
  have := usize_big; have := cap.1; have := cap.2
  have len : (products shape).length = shape.products.val.length := by simp [products, nats]
  have zero := L.zero
  unfold nunatak.proof.Side.new nunatak.proof.Shape.relations
  step with slots as ⟨n, hn⟩
  step as ⟨i, hi⟩
  split
  · exact .ret ⟨rfl, .inl (by scalar_tac)⟩
  step as ⟨j, hj⟩
  split
  · exact .ret ⟨rfl, .inr (by scalar_tac)⟩
  have copy := copy_spec core.clone.CloneU32 (fun _ => rfl) shape.products.deref
  step with copy as ⟨p, hp⟩
  have plan := plan_spec n (by omega)
  step with plan as ⟨b, hb⟩
  have at' := blocks_at b hb 0#usize (by simp)
  step with at' as ⟨l, hl⟩
  have padded := padded_spec n l (by omega) (hl ▸ width_pos _ _) (hl ▸ width_le (by omega) (by simp) (by simp))
  step with padded as ⟨s, hs⟩
  have lu : u.val.length = 16 * n.val := by scalar_tac
  have wu := wide_spec L u n s lu (by omega) (by rw [hs, hl]; rfl) wu
  step with wu as ⟨x, hx⟩
  have copy := copy_spec _ L.copy.2 m
  step with copy as ⟨y, hy⟩
  step with zero
  rw [hn] at hx hb lu
  exact ⟨lu, by rw [hp, deref_val]; rfl, hn, rfl, hb, rfl, cap, by omega, fun _ => ⟨hy, by scalar_tac, wm⟩, fun _ => hx, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

end Refine.Nunatak.Check
