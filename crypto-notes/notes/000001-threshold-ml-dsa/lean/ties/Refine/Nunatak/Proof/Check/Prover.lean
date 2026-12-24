import Refine.Nunatak.Proof.Check.Fold
/-! # The prover -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (fold₁ pt lanes value nodeAt sum_Icc_one takeAt_congr width_pos level)

variable {pr : List ℕ} {C : Coins R} {u v : List B} {st : ℕ → R.E}
/-- The value of level k at the node of place p. -/
abbrev valueAt (pr : List ℕ) (u v : List B) (C : Coins R) (st : ℕ → R.E) (k y : ℕ) : R.E :=
  value R.φ R.nd pr (tab R u) (tab R v) C.w st C.v0 C.pts k (R.nd y)
theorem message_eq (k : Fin 5) {a : ℕ} {g : ℕ → R.E} (ha : a = offset pr.sum k + if k.val = 4 then 1 else 0)
    (h : ∀ q < count pr.sum k, g q = valueAt pr u v C st k (nodeAt pr.sum k q)) :
    ((List.range (count pr.sum k)).flatMap fun q => R.enc (g q - st (a + q))) =
      message pr.sum (levelVals R pr u v C st k) k := by
  refine List.flatMap_congr fun q hq => ?_
  have := List.mem_range.1 hq
  rw [levelVals, level, if_pos this, h q this, ha]
theorem psi_eq {U V : List B} {ω c : List F} (wu : Wide (R := R) U u pr.sum) (wv : Wide (R := R) V v pr.sum)
    (le : pr.sum ≤ stride pr.sum) (hω : Held R ω pr.length C.w) (hc : Held R c 256 fun k => ∑ t ∈ range pr.sum,
      rd R ω (rel pr t) * R.φ (tab R U (k / 16 * stride pr.sum + t) * tab R V (k % 16 * stride pr.sum + t))) (y : ℕ) :
    ∑ x ∈ range 16, lag R.nd 1 16 (x + 1) (R.nd y) * ∑ x' ∈ range 16, lag R.nd 1 16 (x' + 1) (R.nd y) * rd R c (x * 16 + x') =
      valueAt pr u v C st 0 y := by
  have e (x x' : ℕ) (hx : x ∈ range 16) (hx' : x' ∈ range 16) : rd R c (x * 16 + x') =
      ∑ t ∈ range pr.sum, C.w (rel pr t) * (R.φ (tab R u (x * pr.sum + t)) * R.φ (tab R v (x' * pr.sum + t))) := by
    have a := mem_range.1 hx; have b := mem_range.1 hx'
    rw [hc.2.2 _ (by omega)]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [show (x * 16 + x') / 16 = x by omega, show (x * 16 + x') % 16 = x' by omega, wide_at wu a (by omega),
      wide_at wv b (by omega), if_pos this, if_pos this, hω.2.2 _ (rel_lt this), map_mul]
  rw [sum_congr rfl fun x hx => by rw [sum_congr rfl fun x' hx' => by rw [e x x' hx hx']]]
  simp only [value, if_true, takeAt, sum_Icc_one, lanes, Nat.add_sub_cancel, mul_sum, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun t _ => sum_comm.trans (sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring)
theorem middle_eq {k : ℕ} (a : k ≠ 0) (b : k ≠ 4) {g h : ℕ → R.E} {W n : ℕ} (hW : W = width pr.sum k)
    (hn : n = blocks (vec true pr u C k).2 W) (hg : ∀ j < W * n, g j = (vec true pr u C k).1 j)
    (hh : ∀ j < W * n, h j = (vec false pr v C k).1 j) (y : ℕ) :
    ∑ e ∈ range n, takeAt R.nd 1 W (block g n e) (R.nd y) * takeAt R.nd 1 W (block h n e) (R.nd y) = valueAt pr u v C st k y := by
  rw [sum_congr rfl fun e he => by rw [block_congr hg (mem_range.1 he), block_congr hh (mem_range.1 he)]]
  subst hW hn
  simp only [value, if_neg a, if_neg b]
  rfl
theorem middle_at {k : ℕ} (a : k ≠ 0) (b : k ≠ 4) {l : List F} {g : ℕ → R.E} (h : Held R l (2 * width pr.sum k - 1) fun j => g (j + 1))
    {q : ℕ} (hq : q < count pr.sum k) : rd R l (if q < width pr.sum k - 1 then q else q + 1) = g (nodeAt pr.sum k q) := by
  have := width_pos pr.sum k
  simp only [count, if_neg a, if_neg b] at hq
  simp only [nodeAt, if_neg a, if_neg b]
  split_ifs <;> first | omega | exact h.2.2 _ (by omega)
theorem used_step {n k : ℕ} (h : k < 4) : offset n k + count n k = used n (k + 1) := by
  rw [used, if_pos (by omega)]; rfl
theorem used_five (n : ℕ) : used n 5 = offset n 4 + 1 + count n 4 := rfl
theorem used_le {n k : ℕ} (h : k < 4) : offset n k + count n k ≤ used n 5 := by
  have a : offset n 1 = offset n 0 + count n 0 := rfl
  have b : offset n 2 = offset n 1 + count n 1 := rfl
  have c : offset n 3 = offset n 2 + count n 2 := rfl
  have d : offset n 4 = offset n 3 + count n 3 := rfl
  rw [used_five]
  interval_cases k <;> omega

variable (L : Laws fi R)
include L
omit L in
/-- The weights of level 0, from the first coin. -/
theorem weights_of_spec (c : nunatak.proof.Coin F) (n : Usize) {m : ℕ} (h : Agrees R fi C m 0 c) (e : n.val = m) :
    nunatak.proof.weights_of fi c n ⦃ r => WrongCoin R 0 c ∧ r = .Err (wrongAbort 0 c) ∨ ¬ WrongCoin R 0 c ∧
      ∃ ω, r = .Ok ω ∧ Held R ω.val m C.w ⦄ := by
  unfold nunatak.proof.weights_of
  cases c with
  | Weights seed =>
    have a : fi.weights seed n ⦃ v => Held R v.val m C.w ⦄ := h rfl n e
    step with a as ⟨ω, g⟩
    exact .inr ⟨by simp [WrongCoin], ω, rfl, g⟩
  | Oracle sid first =>
    have a : fi.oracle_weights sid first n ⦃ v => Held R v.val m C.w ⦄ := h rfl n e
    step with a as ⟨ω, g⟩
    exact .inr ⟨by simp [WrongCoin], ω, rfl, g⟩
  | Point x => exact .ret (.inl ⟨.inl rfl, rfl⟩)
theorem point_of_spec (c : nunatak.proof.Coin F) {n k : ℕ} (a : 1 ≤ k) (b : k ≤ 4) (h : Agrees R fi C n k c) :
    nunatak.proof.point_of fi c ⦃ r => WrongCoin R k c ∧ r = .Err (wrongAbort k c) ∨ ¬ WrongCoin R k c ∧
      ∃ x, r = .Ok x ∧ R.wf x ∧ R.val x = pt C.pts (k - 1) ⦄ := by
  unfold nunatak.proof.point_of
  cases c with
  | Weights seed => exact .ret (.inl ⟨by simp [WrongCoin]; omega, rfl⟩)
  | Oracle sid first => exact .ret (.inl ⟨by simp [WrongCoin]; omega, rfl⟩)
  | Point x =>
    obtain ⟨w, e⟩ := h a (by omega)
    refine spec_mono (checked_spec L x w) ?_
    rintro r (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact .inl ⟨.inr y, by simp [wrongAbort, show k ≠ 0 by omega]⟩
    · exact .inr ⟨fun o => o.elim (by omega) y, x, rfl, w, by rw [e, pt, dif_pos (by omega)]⟩

/-- The prover once level k - 1 is folded. -/
def Folded (P : nunatak.proof.Prover F B) (pr : List ℕ) (u v : List B) (C : Coins R) (k : ℕ) : Prop :=
  (k = 1 → Wide (R := R) P.v.val v pr.sum ∧ Held R P.lanes.val 16 (lanesAt (C.pts 0)) ∧
    Held R P.us.val (stride pr.sum) (vec true pr u C 1).1) ∧
  (2 ≤ k → Held R P.us.val (vec true pr u C k).2 (vec true pr u C k).1 ∧ Held R P.vs.val (vec false pr v C k).2 (vec false pr v C k).1)
theorem prover_fold {k : ℕ} (P : nunatak.proof.Prover F B) (h : ProverAt P pr u v C k) (a : 1 ≤ k) (b : k ≤ 4) (ρ : F) (w : R.wf ρ)
    (e : R.val ρ = pt C.pts (k - 1)) : nunatak.proof.Prover.fold fi P ρ ⦃ P' => Folded P' pr u v C k ∧
      P'.products = P.products ∧ P'.blocks = P.blocks ∧ P'.done = P.done ∧ P'.omega = P.omega ⦄ := by
  obtain ⟨hp, hb, hd, cap, -, hu, hv, hω, h2, h3, h4, -⟩ := h
  have wipe := wipe_spec L; have swipe := swipe_spec L
  unfold nunatak.proof.Prover.fold
  split
  · rename_i d
    obtain rfl : k = 1 := by rw [← hd, d]; rfl
    have lanes := basis_lanes L ρ w
    rw [e] at lanes
    simp only [lift, bind_tc_ok]
    step with lanes as ⟨a, ha⟩
    have at' := at_lanes_spec L P.u.deref a.deref _ (by simpa using (hu le_rfl).1) (by simpa using ha.1)
      (by simpa using (hu le_rfl).2.1) (by simpa using ha.2.1)
    step with at' as ⟨x, hx⟩
    have weigh := weigh_vec L x.slice P.products.deref P.omega.deref (by simpa using hp) cap
      (by simpa using hω le_rfl (by omega)) (hu le_rfl) ha (by simp only [deref_val] at hx; exact hx)
    simp only [alloc.vec.Vec.deref_mut]
    step with weigh as ⟨y, hy⟩
    step with swipe
    exact ⟨fun _ => ⟨hv (by omega), ha, hy⟩, by omega⟩
  · rename_i d
    have : k ≠ 1 := fun x => d (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have jb : j ≤ 2 := by omega
    step as ⟨i, hi⟩
    have blocks := blocks_at P.blocks hb i (by omega)
    step with blocks as ⟨l, hl⟩
    rw [show i.val + 1 = j + 1 by omega] at hl
    have basis := basis_one L l (hl ▸ width_pos _ _) (hl ▸ width_le cap.1 (by omega) (by omega)) ρ w
    rw [hl, e] at basis
    simp only [lift, bind_tc_ok]
    step with basis as ⟨c, hc⟩
    have pu : Padded P.us.val (vec true pr u C (j + 1)) (width pr.sum (j + 1)) := by
      interval_cases j
      exacts [(h2 rfl).2, (h3 rfl).1, (h4 rfl).1]
    have fold := fold_vec L P.us.deref c.deref j (by simpa using pu) (by simpa using hc)
    step with fold as ⟨us, hus⟩
    step with wipe
    have fv : nunatak.proof.Prover.folded_v fi { P with us := us } c.deref ⦃ r =>
        Held R r.val (vec false pr v C (j + 2)).2 (vec false pr v C (j + 2)).1 ⦄ := by
      unfold nunatak.proof.Prover.folded_v
      split
      · rename_i d2
        obtain rfl : j = 0 := by have : P.done.val = 2 := by rw [show P.done = _ from d2]; rfl
                                 omega
        exact fold_lanes_vec L _ _ _ (by simpa using hv le_rfl) (by simpa using (h2 rfl).1) (by simpa using hc)
      · rename_i d2
        have : j ≠ 0 := fun x => d2 (UScalar.eq_of_val_eq (by show P.done.val = _; rw [hd, x]; rfl))
        refine fold_vec L _ _ j ?_ (by simpa using hc)
        interval_cases j
        exacts [absurd rfl this, by simpa using (h3 rfl).2, by simpa using (h4 rfl).2]
    step with fv as ⟨vs, hvs⟩
    step with wipe
    step with swipe
    step with wipe
    exact ⟨by omega, fun _ => ⟨hus, hvs⟩⟩
theorem prover_later {k : ℕ} {f₁ f₂ i₀ j₀} (P : nunatak.proof.Prover F B) (hb : nats P.blocks.val = widths pr.sum)
    (hd : P.done.val = k) (cap : Capped pr) (a : 1 ≤ k) (b : k < 5) (h : Folded P pr u v C k) (s₁ s₂ : mldsa.keccak.Stream)
    (p₁ : Plenty R f₁ i₀ (used pr.sum 5)) (p₂ : Plenty R f₂ j₀ 1) (g₁ : Gives s₁ f₁ (place R f₁ i₀ (offset pr.sum k)))
    (g₂ : Gives s₂ f₂ (place R f₂ j₀ 0)) (u0 : C.u0 = drawn R f₁ i₀ (offset pr.sum 4)) (v0 : C.v0 = drawn R f₂ j₀ 0) :
    nunatak.proof.Prover.later fi P s₁ s₂ ⦃ m P' s₁' s₂' =>
      bytes m.val = message pr.sum (levelVals R pr u v C (drawn R f₁ i₀) ⟨k, b⟩) k ∧
      Gives s₁' f₁ (place R f₁ i₀ (used pr.sum (k + 1))) ∧ Gives s₂' f₂ (place R f₂ j₀ (if k + 1 = 5 then 1 else 0)) ∧
      P'.products = P.products ∧ P'.blocks = P.blocks ∧ P'.done = P.done ∧ P'.omega = P.omega ∧ (k = 1 → P' = P) ∧
      (2 ≤ k → k ≤ 3 → Padded P'.us.val (vec true pr u C k) (width pr.sum k) ∧ Padded P'.vs.val (vec false pr v C k) (width pr.sum k)) ∧
      (k = 4 → Held R P'.us.val (width pr.sum 4 + 1) (ext C.u0 (vec true pr u C 4).1) ∧
        Held R P'.vs.val (width pr.sum 4 + 1) (ext C.v0 (vec false pr v C 4).1)) ⦄ := by
  have wipe := wipe_spec L
  unfold nunatak.proof.Prover.later
  step as ⟨i, hi⟩
  have blocks' := blocks_at P.blocks hb i (by omega)
  step with blocks' as ⟨l, hl⟩
  rw [show i.val + 1 = k by omega] at hl
  have pos := width_pos pr.sum k
  have top := width_le cap.1 a (by omega)
  have mid (x : alloc.vec.Vec F) (n : k ≠ 4) (j : Usize) (hj : j.val = l.val - 1)
      (hx : Held R x.val (2 * width pr.sum k - 1) fun j => valueAt pr u v C (drawn R f₁ i₀) k (j + 1)) :
      nunatak.proof.share fi x.deref j s₁ ⦃ m s => bytes m.val = message pr.sum (levelVals R pr u v C (drawn R f₁ i₀) ⟨k, b⟩) k ∧
        Gives s f₁ (place R f₁ i₀ (used pr.sum (k + 1))) ⦄ := by
    refine spec_mono (share_spec L _ x.deref j s₁ (count pr.sum k) (by simp [hx.1]; omega)
      (by simp only [deref_val, hx.1, count, if_neg n, if_neg (show k ≠ 0 by omega)]; split <;> omega) (by simpa using hx.2.1) g₁ p₁
      (used_le (by omega))) ?_
    rintro ⟨m, s⟩ ⟨e, g⟩
    refine ⟨e.trans (message_eq ⟨k, b⟩ (by simp [n]) fun q hq => ?_), used_step (show k < 4 by omega) ▸ g⟩
    rw [deref_val, hj, hl]; exact middle_at (by omega) n hx hq
  split
  · rename_i d
    obtain rfl : k = 1 := by rw [← hd, d]; rfl
    obtain ⟨hv, ha, hu⟩ := h.1 rfl
    have lanes := middle_lanes_spec L P.us.deref P.v.deref P.lanes.deref l (blocks pr.sum l.val) (by omega) (by omega)
      (by rw [hl, deref_val]; exact hu.1) (by rw [hl, deref_val]; exact hv.1) (by simpa using ha.1) (by simpa using hu.2.1)
      (by simpa using hv.2.1) (by simpa using ha.2.1)
    step with lanes as ⟨x, hx⟩
    step as ⟨j, hj⟩
    simp only [deref_val, hl] at hx
    have share := mid x (by omega) j hj (hx.congr fun y _ => middle_eq (by omega) (by omega) rfl rfl hu.2.2
      (fun j hj => laneForm_eq hv ha hj) _)
    step with share as ⟨m, s, e, g⟩
    step with wipe
    exact ⟨e, g, g₂, by omega, by omega⟩
  · rename_i d
    have : k ≠ 1 := fun x => d (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
    obtain ⟨hu, hv⟩ := h.2 (by omega)
    have le := vec_le (first := true) (t := u) (C := C) cap.1 k
    step as ⟨n, hn⟩
    split
    · rename_i d'
      have : k < 4 := by have : n.val < 5 := levels_val ▸ d'; omega
      have padded := padded_spec P.us.len l (by simp [hu.1]; omega) (by omega) (by omega)
      step with padded as ⟨len, hlen⟩
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, hu.1, hl] at hlen
      have pu := pad_vec L P.us len k _ pos hu hlen
      have pv := pad_vec L P.vs len k _ pos hv (by rw [hlen, vec_len true false v])
      step with pu as ⟨x, hx⟩
      step with pv as ⟨y, hy⟩
      have hy' := hy
      unfold Padded at hy'
      rw [vec_len false true u] at hy'
      have vals := middle_values_spec L x.deref y.deref l (blocks (vec true pr u C k).2 l.val) (by omega) (by omega)
        (by rw [hl]; simpa using hx.1) (by rw [hl]; simpa using hy'.1) (by simpa using hx.2.1) (by simpa using hy.2.1)
      step with vals as ⟨w, hw⟩
      step as ⟨j, hj⟩
      simp only [deref_val, hl] at hw
      have share := mid w (by omega) j hj (hw.congr fun y _ => middle_eq (by omega) (by omega) rfl rfl hx.2.2 hy'.2.2 _)
      step with share as ⟨m, s, e, g⟩
      step with wipe
      exact ⟨e, g, by rw [if_neg (by omega)]; exact g₂, by omega, fun _ _ => ⟨hx, hy⟩, by omega⟩
    · rename_i d'
      obtain rfl : k = 4 := by have : ¬ n.val < 5 := levels_val ▸ d'; omega
      have pu := pad_vec L P.us l 4 _ pos hu (by rw [blocks_last, hl, mul_one])
      have pv := pad_vec L P.vs l 4 _ pos hv (by rw [blocks_last, hl, mul_one])
      step with pu as ⟨x, hx⟩
      step with pv as ⟨y, hy⟩
      simp only [Padded, blocks_last, mul_one] at hx hy
      have d₁ := draw_spec L _ s₁ g₁ p₁ (by rw [used_five]; omega)
      have d₂ := draw_spec L _ s₂ g₂ p₂ Nat.one_pos
      step with d₁ as ⟨x₀, t₁, wx, ex, g₁'⟩
      have q₁ := prepend_spec L x₀ x.deref (by have := usize_big; simp [hx.1]; omega)
      step with q₁ as ⟨us, hus⟩
      step with d₂ as ⟨y₀, t₂, wy, ey, g₂'⟩
      have q₂ := prepend_spec L y₀ y.deref (by have := usize_big; simp [hy.1]; omega)
      step with q₂ as ⟨vs, hvs⟩
      step with wipe
      step with wipe
      have Hu : Held R us.val (width pr.sum 4 + 1) (ext C.u0 (vec true pr u C 4).1) := by
        rw [hus, deref_val, u0, ← ex]; exact hx.cons wx
      have Hv : Held R vs.val (width pr.sum 4 + 1) (ext C.v0 (vec false pr v C 4).1) := by
        rw [hvs, deref_val, v0, ← ey]; exact hy.cons wy
      have last := last_values_spec L us.deref vs.deref _ top (by simpa using Hu.1) (by simpa using Hv.1) (by simpa using Hu.2.1)
        (by simpa using Hv.2.1)
      step with last as ⟨w, hw⟩
      have share := share_spec L _ w.deref l t₁ (count pr.sum 4) (by simp [hw.1]; omega)
        (by simp only [deref_val, hw.1, count, hl]; split <;> simp <;> omega) (by simpa using hw.2.1) g₁' p₁ (used_five _).ge
      step with share as ⟨m, s, e, g⟩
      step with wipe
      refine ⟨e.trans (message_eq ⟨4, b⟩ (by simp) fun q hq => ?_), g, g₂', by omega, by omega, Hu, Hv⟩
      have hq : q < 2 * width pr.sum 4 := by simpa [count] using hq
      rw [deref_val, hw.2.2 _ (by split <;> omega), deref_val, deref_val, hl]
      dsimp only
      rw [takeAt_congr _ 0 (width pr.sum 4) (fun y hy => Hu.2.2 y (by simp at hy; omega)),
        takeAt_congr _ 0 (width pr.sum 4) (fun y hy => Hv.2.2 y (by simp at hy; omega)), u0]
      simp [value, nodeAt, vec]
theorem prover_level {f₁ f₂ i₀ j₀} {k : ℕ} (P : nunatak.proof.Prover F B) (c : nunatak.proof.Coin F)
    (s₁ s₂ : mldsa.keccak.Stream) (h : ProverAt P pr u v C k) (ag : Agrees R fi C pr.length k c) (p₁ : Plenty R f₁ i₀ (used pr.sum 5))
    (p₂ : Plenty R f₂ j₀ 1) (g₁ : Gives s₁ f₁ (place R f₁ i₀ (used pr.sum k)))
    (g₂ : Gives s₂ f₂ (place R f₂ j₀ (if k = 5 then 1 else 0))) (u0 : C.u0 = drawn R f₁ i₀ (offset pr.sum 4))
    (v0 : C.v0 = drawn R f₂ j₀ 0) : nunatak.proof.Prover.level fi P c s₁ s₂ ⦃ r => match r.1 with
      | .Ok m => ∃ h : k < 5, ¬ WrongCoin R k c ∧ ProverAt r.2.1 pr u v C (k + 1) ∧
          bytes m.val = message pr.sum (levelVals R pr u v C (drawn R f₁ i₀) ⟨k, h⟩) k ∧
          Gives r.2.2.1 f₁ (place R f₁ i₀ (used pr.sum (k + 1))) ∧
          Gives r.2.2.2 f₂ (place R f₂ j₀ (if k + 1 = 5 then 1 else 0))
      | .Err e => 5 ≤ k ∧ e = .Order ∧ r.2 = (P, s₁, s₂) ∨
          k < 5 ∧ WrongCoin R k c ∧ e = wrongAbort k c ∧ ProverAt r.2.1 pr u v C 6 ∧ r.2.2 = (s₁, s₂) ⦄ := by
  have h' := h
  obtain ⟨hp, hb, hd, cap, -, hu, hv, hω, -⟩ := h'
  have wipe := wipe_spec L
  have ended := ended_spec
  unfold nunatak.proof.Prover.level
  split
  · rename_i d
    exact .ret (.inl ⟨hd ▸ levels_val ▸ d, rfl, rfl⟩)
  rename_i d
  have lt : k < 5 := by have : ¬ 5 ≤ P.done.val := levels_val ▸ d; omega
  rw [if_neg (by omega)] at g₂
  rw [used, if_pos (by omega)] at g₁
  have msg : nunatak.proof.Prover.message fi P c s₁ s₂ ⦃ r P' s₁' s₂' =>
      WrongCoin R k c ∧ r = .Err (wrongAbort k c) ∧ P' = P ∧ s₁' = s₁ ∧ s₂' = s₂ ∨ ¬ WrongCoin R k c ∧ P'.done = P.done ∧
      (∀ i : Usize, i.val = k + 1 → ProverAt { P' with done := i } pr u v C (k + 1)) ∧ ∃ m, r = .Ok m ∧
        bytes m.val = message pr.sum (levelVals R pr u v C (drawn R f₁ i₀) ⟨k, lt⟩) k ∧
        Gives s₁' f₁ (place R f₁ i₀ (used pr.sum (k + 1))) ∧ Gives s₂' f₂ (place R f₂ j₀ (if k + 1 = 5 then 1 else 0)) ⦄ := by
    unfold nunatak.proof.Prover.message
    split
    · rename_i d0
      obtain rfl : k = 0 := by rw [← hd, d0]; rfl
      have len : P.products.len.val = pr.length := by rw [← hp]; simp [nats]
      have wo := weights_of_spec c P.products.len ag len
      step with wo as ⟨r, hr⟩
      rcases hr with ⟨x, rfl⟩ | ⟨x, ω, rfl, hω⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, x]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have hu := hu (by omega); have hv := hv (by omega)
      have cross := cross_spec L P.products.deref P.u.deref P.v.deref ω.deref (stride pr.sum) (by simpa using hu.1)
        (by simpa using hv.1) (by simpa [hp] using (stride_le cap.1).1) (by simpa [hω.1] using len.symm) (by simpa using hu.2.1)
        (by simpa using hv.2.1) (by simpa using hω.2.1)
      step with cross as ⟨x', hx⟩
      have psi := psi_values_spec L x'.deref (by simpa using hx.1) (by simpa using hx.2.1)
      step with psi as ⟨y, hy⟩
      have share := share_spec L _ y.deref nunatak.params.LANES s₁ 15 (by simp [hy.1]) (by simp [hy.1, nunatak.params.LANES])
        (by simpa using hy.2.1) g₁ p₁ (used_le (k := 0) (by omega))
      step with share as ⟨m, s', e, g⟩
      step with wipe
      step with wipe
      simp only [deref_val, hp] at hx hy e
      refine .inr ⟨x, fun i hi => ⟨hp, hb, hi, cap, by omega, fun _ => hu, fun _ => hv, fun _ _ => hω, by omega, by omega,
        by omega, by omega⟩, m, rfl, e.trans (message_eq (pr := pr) ⟨0, lt⟩ rfl fun q hq => ?_), g, g₂⟩
      have hq : q < 15 := hq
      rw [if_pos (by simp [nunatak.params.LANES]; omega), hy.2.2 q hq]
      exact psi_eq hu hv (stride_le cap.1).1 hω hx _
    · rename_i d0
      have pos : 1 ≤ k := Nat.pos_of_ne_zero fun x => d0 (UScalar.eq_of_val_eq (by rw [hd, x]; rfl))
      have po := point_of_spec L c pos (by omega) ag
      step with po as ⟨r, hr⟩
      rcases hr with ⟨x, rfl⟩ | ⟨x, ρ, rfl, w, e⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, x]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have fold := prover_fold L P h pos (by omega) ρ w e
      step with fold as ⟨Q, q, q₁, q₂, q₃, q₄⟩
      have later := prover_later L Q (q₂ ▸ hb) (q₃ ▸ hd) cap pos lt q s₁ s₂ p₁ p₂ g₁ g₂ u0 v0
      step with later as ⟨m, T, t₁, t₂, e, a, b, r₁, r₂, r₃, r₄, k1, k2, k4⟩
      refine .inr ⟨x, r₃.trans q₃, fun i hi => ⟨(r₁.trans q₁) ▸ hp, (r₂.trans q₂) ▸ hb, hi, cap, by omega, by omega, fun y => ?_,
        fun _ _ => (r₄.trans q₄) ▸ hω pos (by omega), fun y => ?_, fun y => ?_, fun y => ?_, fun y => k4 (by omega)⟩, m, rfl, e, a, b⟩
      · rw [k1 (by omega)]; exact (q.1 (by omega)).1
      · rw [k1 (by omega)]; exact (q.1 (by omega)).2
      · obtain rfl : k = 2 := by omega
        exact k2 le_rfl (by omega)
      · obtain rfl : k = 3 := by omega
        exact k2 (by omega) le_rfl
  step with msg as ⟨r, P', t₁, t₂, hr⟩
  rcases hr with ⟨x, rfl, rfl, rfl, rfl⟩ | ⟨x, e, q, m, rfl, a, b, d⟩
  · step with ended as ⟨i, hi⟩
    refine .inr ⟨lt, x, hp, hb, hi, cap, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · step as ⟨i, hi⟩
    exact ⟨lt, x, q i (by rw [hi, e, hd]), a, b, d⟩
/-- The widened table of a new role. -/
theorem wide_spec (t : Slice B) (n s : Usize) (h : t.val.length = 16 * n.val) (cap : n.val ≤ 2 ^ 24) (e : s.val = stride n.val)
    (w : SWf R t.val) : nunatak.proof.widen fi.ScalarInst t n s ⦃ r => Wide (R := R) r.val t.val n.val ⦄ := by
  have := widen_spec fi.ScalarInst L.szero t n s h (e ▸ (stride_le cap).1) (e ▸ (stride_le cap).2) w
  rw [e] at this; exact this
omit L in
theorem copy_spec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec inst s fun x _ => h x) fun _ e => by rw [e]; rfl
theorem prover_new (shape : nunatak.proof.Shape) (u v : Slice B) (C : Coins R) (cap : Capped (products shape)) (wu : SWf R u.val)
    (wv : SWf R v.val) : nunatak.proof.Prover.new fi shape u v ⦃ r => match r with
    | .Ok P => u.val.length = 16 * (products shape).sum ∧ v.val.length = 16 * (products shape).sum ∧
        ProverAt P (products shape) u.val v.val C 0
    | .Err e => e = .Malformed ∧ (u.val.length ≠ 16 * (products shape).sum ∨ v.val.length ≠ 16 * (products shape).sum) ⦄ := by
  have slots := slots_spec shape cap.1
  have lanes : nunatak.params.LANES.val = 16 := by simp [nunatak.params.LANES]
  have := usize_big; have := cap.1
  unfold nunatak.proof.Prover.new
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
  have e : s.val = stride n.val := by rw [hs, hl]; rfl
  have lu : u.val.length = 16 * n.val := by scalar_tac
  have lv : v.val.length = 16 * n.val := by scalar_tac
  have wu := wide_spec L u n s lu (by omega) e wu
  have wv := wide_spec L v n s lv (by omega) e wv
  step with wu as ⟨x, hx⟩
  step with wv as ⟨y, hy⟩
  rw [hn] at hx hy hb lu lv
  exact ⟨lu, lv, by rw [hp, deref_val]; rfl, hb, rfl, cap, by omega, fun _ => hx, fun _ => hy, by omega, by omega, by omega, by omega,
    by omega⟩

end Refine.Nunatak.Check
