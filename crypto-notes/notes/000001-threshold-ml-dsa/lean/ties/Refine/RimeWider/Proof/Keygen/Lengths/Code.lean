import Refine.RimeWider.Proof.Keygen.Setup
import Refine.RimeWider.Proof.Keygen.Lengths.Math
/-! # The code's dealers and lengths -/
noncomputable section
namespace Refine.RimeWider.Lengths
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index)

theorem mem_setOf {n i : ℕ} : i ∈ setOf n ↔ (1 ≤ i ∧ i ≤ 64) ∧ n.testBit (i - 1) := by simp [setOf]
theorem range_take_succ (p : ℕ → Bool) (k : ℕ) : (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]; by_cases c : p k <;> simp [c]

theorem least_spec (s : U64) (h : (setOf s.val).Nonempty) :
    keygen.least s ⦃ j => (members (setOf s.val)).head? = some j.val ⦄ := by
  obtain ⟨i, hi⟩ := h
  have ⟨⟨i1, i2⟩, i3⟩ := mem_setOf.1 hi
  have hk : (List.range 64).findIdx s.val.testBit < (List.range 64).length :=
    List.findIdx_lt_length.2 ⟨i - 1, List.mem_range.2 (by omega), i3⟩
  have hp := List.findIdx_getElem (w := hk)
  have hn : ∀ j < (List.range 64).findIdx s.val.testBit, s.val.testBit j = false := fun j hj => by
    simpa using List.not_of_lt_findIdx hj
  rw [List.getElem_range] at hp
  rw [List.length_range] at hk
  unfold keygen.least
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  have hc : (UScalar.cast .U16 a).val = a.val := by scalar_tac
  step as ⟨b, hb⟩
  refine head_members.2 ⟨mem_setOf.2 ⟨by omega, by rw [hb, hc, ha]; exact hp⟩, fun j hj => ?_⟩
  have ⟨⟨j1, _⟩, j3⟩ := mem_setOf.1 hj
  by_contra c
  rw [hn (j - 1) (by omega)] at j3
  exact absurd j3 (by simp)
section
variable {φ : Fns} {x : keygen.Setup} {d : Description} (h : IsPlaced φ x d)
include h
theorem holders_get {m : ℕ} (hm : m < (d.ρ.holders φ).length) : x.holders.val.length = (d.ρ.holders φ).length ∧
    setOf (x.holders.val[m]!).val = (d.ρ.holders φ)[m]! ∧ ((d.ρ.holders φ)[m]!).Nonempty := by
  have t := tame h.row.listed
  have ⟨k1, k2⟩ := h.holders.get (fun S hS => (holders_mem h.fills h.row.listed hS).2.trans
    (Finset.Icc_subset_Icc_right t.sizes.2.2.1)) hm
  refine ⟨k1, k2, Finset.card_pos.1 ?_⟩
  rw [getElem!_pos (d.ρ.holders φ) m hm, (holders_mem h.fills h.row.listed (List.getElem_mem hm)).1]
  have := t.sizes; omega
theorem holders_len : x.holders.val.length = (d.ρ.holders φ).length := by simpa using congrArg List.length h.holders
/-- The test whether party i deals the piece at place m. -/
theorem deals_spec (m : Usize) (hm : m.val < (d.ρ.holders φ).length) :
    keygen.least x.holders.val[m.val]! ⦃ j => ∀ i, d.ρ.Deals φ i m.val ↔ j.val = i ⦄ := by
  have ⟨_, k2, k3⟩ := holders_get h hm
  refine spec_mono (least_spec _ (k2 ▸ k3)) fun j hj i => ?_
  unfold Row.Deals; rw [← k2, hj]; simp
theorem setup_deal_spec (i l : U16) : keygen.Setup.deal x i l ⦃ v => nats v.val = d.ρ.dealt φ i.val l.val ⦄ := by
  have hl := holders_len h
  have hn := holders_length (φ := φ) h.row.listed
  have big := usize_big
  let p (m : ℕ) : Bool := l.val ∈ (d.ρ.holders φ)[m]! ∧ l.val ≠ i.val ∧ d.ρ.Deals φ i.val m
  have goal : d.ρ.dealt φ i.val l.val = (List.range (d.ρ.holders φ).length).filter p := by
    simp only [Row.dealt, Row.held, holding, List.filter_filter, p]
    exact List.filter_congr fun m _ => by simp [Bool.and_comm]
  unfold keygen.Setup.deal keygen.Setup.deal_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).filter p) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro m it it' o hm e ho
    have hm : m.val < (d.ρ.holders φ).length := by rw [← hl]; simpa using hm
    have ⟨_, k2, _⟩ := holders_get h hm
    have len : o.val.length ≤ m.val := by
      rw [← nats_length, ho]; exact (List.length_filter_le _ _).trans (by simp)
    simp only [keygen.Setup.deal_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index _ _ (by omega)) fun u hu => ?_
    subst hu
    refine spec_bind (deals_spec h m hm) fun j hj => ?_
    have skip (c : ¬ (l.val ∈ (d.ρ.holders φ)[m.val]! ∧ l.val ≠ i.val ∧ d.ρ.Deals φ i.val m.val)) :
        nats o.val = (List.range (m.val + 1)).filter p := by
      rw [range_take_succ, if_neg (by simpa only [p, decide_eq_true_eq] using c), List.append_nil, ho]
    by_cases c1 : j = i
    · rw [if_pos c1]
      step as ⟨b, hb⟩
      rw [k2] at hb
      by_cases c2 : b = true
      · rw [if_pos c2]
        by_cases c3 : (l != i) = true
        · rw [if_pos c3]
          step as ⟨o', ho'⟩
          refine ⟨_, rfl, ?_⟩
          rw [range_take_succ, if_pos (by
            simp only [p, decide_eq_true_eq]
            exact ⟨hb.1 c2, fun c => by simp [UScalar.eq_of_val_eq c] at c3, (hj _).2 (by rw [c1])⟩), ho', nats_append, ho]
          rfl
        · rw [if_neg c3]
          exact (spec_ok _).2 ⟨_, rfl, skip fun c => c.2.1 (by simp at c3; rw [c3])⟩
      · rw [if_neg c2]
        exact (spec_ok _).2 ⟨_, rfl, skip fun c => c2 (hb.2 c.1)⟩
    · rw [if_neg c1]
      exact (spec_ok _).2 ⟨_, rfl, skip fun c => c1 (UScalar.eq_of_val_eq ((hj _).1 c.2.2))⟩
  · intro it it' o e ho
    simp only [keygen.Setup.deal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, goal, ← hl]; simp⟩
theorem dealt_below_spec (j stop : U16) (hj : j.val ∈ d.ρ.parties) (hs : 1 ≤ stop.val ∧ stop.val ≤ d.ρ.N + 1) :
    keygen.Setup.dealt_below x j stop ⦃ n => n.val = d.ρ.sent φ j.val stop.val ⦄ := by
  have big := usize_big
  have most : 32 * d.ρ.sent φ j.val (d.ρ.N + 1) + 4627 < 2 ^ 31 := bodyLen_lt h.row.listed 2 hj
  unfold keygen.Setup.dealt_below keygen.Setup.dealt_below_loop
  refine span_loop steps16 _ (fun k (c : Usize) => c.val = d.ρ.sent φ j.val k) _ _ _ _ (by simp [Row.sent]) ?_ ?_
  · intro l it it' c h1 h2 e hc
    have h1 : 1 ≤ l.val := h1
    have k1 := sent_succ (φ := φ) (ρ := d.ρ) j.val h1
    have k2 := sent_mono (φ := φ) (ρ := d.ρ) j.val (show l.val + 1 ≤ d.ρ.N + 1 by omega)
    simp only [keygen.Setup.dealt_below_loop.body, e, bind_tc_ok]
    refine spec_bind (setup_deal_spec h j l) fun v hv => ?_
    have hv : v.val.length = (d.ρ.dealt φ j.val l.val).length := by rw [← hv, nats_length]
    step as ⟨c', hc'⟩
    exact .inl ⟨_, rfl, by rw [hc', vec_len_val]; omega⟩
  · intro it it' c e hc
    simp only [keygen.Setup.dealt_below_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, max_eq_right (show (1#u16).val ≤ stop.val from hs.1)]⟩
theorem dealt_by_spec (j : U16) (hj : j.val ∈ d.ρ.parties) :
    keygen.Setup.dealt_by x j ⦃ n => n.val = d.ρ.sent φ j.val (d.ρ.N + 1) ⦄ := by
  have hl := holders_len h
  have hn := holders_length (φ := φ) h.row.listed
  have big := usize_big
  rw [sent_all fun S hS => (holders_mem h.fills h.row.listed hS).2]
  unfold keygen.Setup.dealt_by keygen.Setup.dealt_by_loop
  refine index_loop _ (fun k (c : Usize) => c.val ≤ 64 * k ∧ c.val = ((List.range k).map fun m =>
    if d.ρ.Deals φ j.val m then ((d.ρ.holders φ)[m]!).card - 1 else 0).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' c hm e ⟨le, hc⟩
    have hm : m.val < (d.ρ.holders φ).length := by rw [← hl]; simpa using hm
    have ⟨_, k2, k3⟩ := holders_get h hm
    simp only [keygen.Setup.dealt_by_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index _ _ (by omega)) fun u hu => ?_
    subst hu
    refine spec_bind (deals_spec h m hm) fun a ha => ?_
    rw [List.range_succ, List.map_append, List.sum_append, ← hc]
    split_ifs with c1
    · have one := Finset.card_pos.2 k3
      have few : ((d.ρ.holders φ)[m.val]!).card ≤ 64 := k2 ▸ (Finset.card_filter_le _ _).trans (by simp)
      refine spec_bind (vec_index _ _ (by omega)) fun u hu => spec_bind (size_spec _) fun s es => ?_
      rw [hu, k2] at es
      step as ⟨t, et⟩
      step as ⟨c', hc'⟩
      exact ⟨_, rfl, by omega, by
        rw [List.map_singleton, List.sum_singleton, if_pos ((ha _).2 (congrArg UScalar.val c1))]; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [mt (ha _).1 fun k => c1 (UScalar.eq_of_val_eq k)]⟩
  · rintro it it' c e ⟨-, hc⟩
    simp only [keygen.Setup.dealt_by_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, vec_len_val, hl]⟩
theorem setup_held_spec (j : U16) : keygen.Setup.held x j ⦃ n => n.val = (d.ρ.held φ j.val).length ⦄ := by
  have hl := holders_len h
  have hn := holders_length (φ := φ) h.row.listed
  have big := usize_big
  let p (m : ℕ) : Bool := ({j.val} : Parties) ⊆ (d.ρ.holders φ)[m]!
  unfold keygen.Setup.held keygen.Setup.held_loop
  refine index_loop _ (fun k (c : Usize) => c.val = ((List.range k).filter p).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro m it it' c hm e hc
    have hm : m.val < (d.ρ.holders φ).length := by rw [← hl]; simpa using hm
    have ⟨_, k2, _⟩ := holders_get h hm
    have len : c.val ≤ m.val := by rw [hc]; exact (List.length_filter_le _ _).trans (by simp)
    simp only [keygen.Setup.held_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index _ _ (by omega)) fun u hu => ?_
    subst hu
    step as ⟨b, hb⟩
    rw [k2] at hb
    simp only [lift, bind_tc_ok]
    have hv : (core.convert.num.FromUsizeBool.from b).val = if p m.val then 1 else 0 := by
      cases b <;> simp [p, core.convert.num.FromUsizeBool.from] at hb ⊢ <;> exact hb
    have hv' : (core.convert.num.FromUsizeBool.from b).val ≤ 1 := by rw [hv]; split_ifs <;> omega
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hc', hv, hc, range_take_succ, List.length_append]; split_ifs <;> rfl
  · intro it it' c e hc
    simp only [keygen.Setup.held_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, vec_len_val, hl]; rfl⟩
theorem counted_spec : keygen.Setup.counted x ⦃ y => y.val.length = d.ρ.N ∧ ∀ j ∈ d.ρ.parties,
    (y.val[j - 1]!).1.val = d.ρ.sent φ j (d.ρ.N + 1) ∧ (y.val[j - 1]!).2.val = (d.ρ.held φ j).length ⦄ := by
  have big := usize_big
  have hN := (tame h.row.listed).sizes.2.2.1
  have hn : x.row.n.val = d.ρ.N := h.row.sizes.2.2.1
  unfold keygen.Setup.counted keygen.Setup.counted_loop
  step as ⟨stop, hs⟩
  rw [hn] at hs
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec (Usize × Usize)) => y.val.length = k - 1 ∧ ∀ j, 1 ≤ j → j < k →
    (y.val[j - 1]!).1.val = d.ρ.sent φ j (d.ρ.N + 1) ∧ (y.val[j - 1]!).2.val = (d.ρ.held φ j).length)
    _ _ _ _ ⟨by simp, fun j h1 h2 => by simp at h2; omega⟩ ?_ ?_
  · rintro j it it' y j1 j2 e ⟨h1, h2⟩
    have j1 : 1 ≤ j.val := j1
    simp only [keygen.Setup.counted_loop.body, e, bind_tc_ok]
    refine spec_bind (dealt_by_spec h j (mem_parties.2 ⟨j1, by omega⟩)) fun b hb => ?_
    refine spec_bind (setup_held_spec h j) fun c hc => ?_
    step as ⟨y', hy⟩
    refine .inl ⟨_, rfl, by rw [hy, List.length_append, h1]; simp; omega, fun l l1 l2 => ?_⟩
    by_cases k : l = j.val
    · have : y'.val[l - 1]! = (b, c) := by
        rw [hy, k, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), h1]; simp
      rw [this, k]; exact ⟨hb, hc⟩
    · have : y'.val[l - 1]! = y.val[l - 1]! := by
        rw [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      rw [this]; exact h2 l l1 (by omega)
  · rintro it it' y e ⟨h1, h2⟩
    simp only [keygen.Setup.counted_loop.body, e, bind_tc_ok]
    rw [show max (1#u16 : U16).val stop.val = d.ρ.N + 1 by rw [hs]; simp] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by omega, fun j hj => have := mem_parties.1 hj; h2 j this.1 (by omega)⟩
end
theorem listed_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.Setup} {d : Description} (h : IsKeys φ x d) :
    keygen.Setup.listed x ⦃ y => IsSetup φ y d ∧ y.row = x.row ⦄ := by
  unfold keygen.Setup.listed
  refine spec_bind (holders_spec hX h.fills h.row) fun v hv => ?_
  refine spec_bind (Describing.places_spec h.fills h.row.listed _ (by rw [deref_val]; exact hv) _ h.row.sizes.2.2.1) fun p hp => ?_
  have keys (c) : IsKeys φ { x with holders := v, places := p, counts := c } d :=
    ⟨h.row, h.read, h.fills, h.did, h.description⟩
  exact spec_bind (counted_spec ⟨keys x.counts, hv, hp⟩) fun c hc => (spec_ok _).2 ⟨⟨⟨keys c, hv, hp⟩, hc⟩, rfl⟩
theorem setup_read_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (b : Slice U8) (hF : Served φ (bytes b.val)) :
    keygen.Setup.read b ⦃ (Gives (IsSetup φ) · (Description.read φ (bytes b.val))) ⦄ := by
  unfold keygen.Setup.read
  refine spec_bind (setup_keys_spec hX b hF) fun r hr => ?_
  obtain ⟨x, d, rfl, e, h⟩ | ⟨w, rfl, e⟩ := hr.cases
  · rw [e, Describing.branch_ok, bind_tc_ok]
    exact spec_bind (listed_spec hX h) fun y hy => (spec_ok _).2 hy.1
  · rw [e, Describing.branch_err, bind_tc_ok]
    dsimp only
    rw [Describing.from_err]
    exact (spec_ok _).2 rfl
section
variable {φ : Fns} {x : keygen.Setup} {d : Description} (h : IsSetup φ x d)
include h
theorem body_len_spec (r : U8) (j : U16) (hj : j.val ∈ d.ρ.parties) :
    keygen.Setup.body_len x r j ⦃ n => n.val = d.ρ.bodyLen φ r.val j.val ⦄ := by
  have big := usize_big
  have t := tame h.row.listed
  have ⟨_, _, hN, _⟩ := t.sizes
  have hn : x.row.n.val = d.ρ.N := h.row.sizes.2.2.1
  have hg : d.ρ.grid ≤ 10 := by rcases t.grid with c | c <;> omega
  have most := bodyLen_lt (φ := φ) h.row.listed r.val hj
  have ⟨j1, j2⟩ := mem_parties.1 hj
  have at' (u : Unit) : (do
      let i ← lift (core.convert.num.FromUsizeU16.from j)
      let i1 ← i - 1#usize
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize)) x.counts i1) ⦃ y =>
      y.1.val = d.ρ.sent φ j.val (d.ρ.N + 1) ∧ y.2.val = (d.ρ.held φ j.val).length ⦄ := by
    simp only [lift, bind_tc_ok]
    have := Describing.from16 j
    step as ⟨a, ha⟩
    refine spec_mono (vec_index x.counts a (by rw [h.counts.1]; omega)) fun y hy => ?_
    rw [hy, show a.val = j.val - 1 by omega]; exact h.counts.2 _ hj
  unfold keygen.Setup.body_len
  refine spec_bind (parties_spec h.row) fun n hn' => ?_
  split
  · rw [KEM_val]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    show _ = 64 + 1568 * (d.ρ.N - 1)
    omega
  · have most : 32 * d.ρ.sent φ j.val (d.ρ.N + 1) + 4627 < 2 ^ 31 := most
    rw [← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc]
    refine spec_bind (by rw [LawfulMonad.bind_assoc]; exact at' ()) ?_
    rintro ⟨b, _⟩ ⟨hb, -⟩
    dsimp only at hb ⊢
    step as ⟨c, hc⟩
    show _ = 32 * d.ρ.sent φ j.val (d.ρ.N + 1)
    omega
  · have most : 64 * (d.ρ.held φ j.val).length + 4627 < 2 ^ 31 := most
    rw [← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc]
    refine spec_bind (by rw [LawfulMonad.bind_assoc]; exact at' ()) ?_
    rintro ⟨_, b⟩ ⟨-, hb⟩
    dsimp only at hb ⊢
    rw [SEED_DIGEST_val]
    step as ⟨c, hc⟩
    show _ = 64 * (d.ρ.held φ j.val).length
    omega
  · exact (spec_ok _).2 rfl
  · refine spec_bind (fraction_len_spec h.row) fun a ha => ?_
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨e, he⟩
    show _ = 64 + 352 * d.ρ.grid + 4416
    omega
  · exact (spec_ok _).2 rfl
  · rename_i c1 c2 c3 c4 c5 c7
    have ne : ∀ (k : ℕ) (hk : k < 256), (r = ⟨BitVec.ofNat 8 k⟩ → False) → r.val ≠ k := fun k hk c e =>
      c (UScalar.eq_of_val_eq (by rw [e]; exact (Nat.mod_eq_of_lt hk).symm))
    refine (spec_ok _).2 ?_
    have := ne 1 (by omega) c1; have := ne 2 (by omega) c2; have := ne 3 (by omega) c3
    have := ne 4 (by omega) c4; have := ne 5 (by omega) c5; have := ne 7 (by omega) c7
    unfold Row.bodyLen; split <;> first | rfl | omega
end
end Refine.RimeWider.Lengths
