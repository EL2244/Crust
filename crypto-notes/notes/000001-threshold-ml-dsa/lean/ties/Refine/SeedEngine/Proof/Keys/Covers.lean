import Refine.SeedEngine.Proof.Keys.Sets
import Refine.SeedEngine.Proof.Keys.Anchors
import Refine.SeedEngine.Proof.Keys.Sort
/-! # The sets that have a key for covers -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

namespace Covers
theorem bit_of (x : U32) (j : ℕ) (y : U32) (h : y.val = x.val >>> j) : (y &&& 1#u32).val = (x.val.testBit j).toNat := by
  rw [Rust.Scalar.and_low (k := 1) rfl, h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ j) with e | e <;> simp [e]
theorem nats_push {x y : alloc.vec.Vec U32} {a : U32} (h : y.val = x.val ++ [a]) (z : ℕ) : z ∈ nats y.val ↔ z ∈ nats x.val ∨ z = a.val := by
  simp [h, nats, eq_comm]

theorem spread_spec (g first size i : Usize) (picks : alloc.vec.Vec U32) (hi : i.val < picks.val.length) (hs : size.val ≤ 32)
    (hb : ∀ b < size.val, first.val + g.val * b < 32) : keys.Terms.covers_beside_loop0_loop0_loop0 ⟨0#usize, size⟩ g first picks i 0#u32
      ⦃ r => Spread g.val first.val size.val (picks.val[i.val]'hi).val r.val ⦄ := by
  have := @usize_big
  unfold keys.Terms.covers_beside_loop0_loop0_loop0
  refine index_loop _ (fun k (r : U32) => Spread g.val first.val k (picks.val[i.val]'hi).val r.val) _ _ _ _ (by simp)
    (fun j => by simp) ?_ ?_
  · intro b it it' x lt e h
    have := hb _ lt
    simp only [keys.Terms.covers_beside_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨y, hy⟩
    step as ⟨m, hm⟩
    step as ⟨s, es⟩
    step as ⟨z, hz⟩
    have bit := bit_of p b.val y hy
    have pw : 2 ^ s.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have ez : z.val = if p.val.testBit b.val then 2 ^ s.val else 0 := by
      rw [hz, bit, Nat.shiftLeft_eq]
      cases p.val.testBit b.val
      · simp
      · simp only [Bool.toNat_true, Nat.one_mul, if_true]
        exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h j, ez, ← hp, es, hm]
    constructor
    · rintro (⟨c, h1, h2⟩ | h1)
      · exact ⟨c, by omega, h2⟩
      · split at h1
        · exact ⟨b.val, by omega, ‹_›, (by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using h1 : _ = j).symm⟩
        · simp at h1
    · rintro ⟨c, h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with c' | rfl
      · exact .inl ⟨c, c', h2, h3⟩
      · exact .inr (by simp [h2, h3])
  · intro it it' x e h
    simp only [keys.Terms.covers_beside_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem more_spec (n : Usize) (out : alloc.vec.Vec U32) (A : U32) (hn : n.val ≤ 31) (ho : out.val.length + 31 ≤ Usize.max) :
    keys.Terms.covers_beside_loop0_loop0_loop1 ⟨0#usize, n⟩ out A ⦃ r => r.val.length ≤ out.val.length + 31 ∧
      ∀ x, x ∈ nats r.val ↔ x ∈ nats out.val ∨ ∃ j < n.val, A.val.testBit j = false ∧ x = A.val ||| 2 ^ j ⦄ := by
  unfold keys.Terms.covers_beside_loop0_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length ≤ out.val.length + k ∧
    ∀ x, x ∈ nats r.val ↔ x ∈ nats out.val ∨ ∃ j < k, A.val.testBit j = false ∧ x = A.val ||| 2 ^ j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' v lt e ⟨h1, h2⟩
    simp only [keys.Terms.covers_beside_loop0_loop0_loop1.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    have bit := bit_of A j.val y hy
    split
    · have off : A.val.testBit j.val = false := by
        have : (y &&& 1#u32).val = 0 := congrArg UScalar.val ‹_›
        rw [this] at bit
        cases c : A.val.testBit j.val <;> simp_all
      have pw : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      step as ⟨z, hz⟩
      have ez : z.val = 2 ^ j.val := by
        rw [hz, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by rw [hw, List.length_append, List.length_singleton]; omega, fun x => ?_⟩
      rw [nats_push hw, h2, UScalar.val_or, ez, or_assoc, Nat.exists_lt_succ_right]
      simp only [off, true_and]
    · have on : ¬ A.val.testBit j.val = false := fun c => by
        rw [c] at bit
        exact ‹¬ _› (UScalar.eq_of_val_eq bit)
      refine (spec_ok _).2 ⟨_, rfl, by omega, fun x => ?_⟩
      rw [h2, Nat.exists_lt_succ_right]
      simp only [eq_false on, false_and, or_false]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keys.Terms.covers_beside_loop0_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, h2⟩

theorem group_spec (n g first size : Usize) (out picks : alloc.vec.Vec U32) (hn : n.val ≤ 31) (hs : size.val ≤ 32)
    (hb : ∀ b < size.val, first.val + g.val * b < 32) (ho : out.val.length + 31 * picks.val.length ≤ Usize.max) :
    keys.Terms.covers_beside_loop0_loop0 ⟨0#usize, picks.len⟩ n out g first size picks
      ⦃ r => r.val.length ≤ out.val.length + 31 * picks.val.length ∧
        ∀ x, x ∈ nats r.val ↔ x ∈ nats out.val ∨ ∃ p ∈ nats picks.val, Made n.val g.val first.val size.val p x ⦄ := by
  unfold keys.Terms.covers_beside_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length ≤ out.val.length + 31 * k ∧
    ∀ x, x ∈ nats r.val ↔ x ∈ nats out.val ∨ ∃ p ∈ nats (picks.val.take k), Made n.val g.val first.val size.val p x) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' v lt e ⟨h1, h2⟩
    have lt : i.val < picks.val.length := by simpa using lt
    simp only [keys.Terms.covers_beside_loop0_loop0.body, e, bind_tc_ok]
    step with spread_spec g first size i picks lt hs hb as ⟨A, hA⟩
    step with more_spec n v A hn (by omega) as ⟨w, w1, w2⟩
    refine ⟨_, rfl, by omega, fun x => ?_⟩
    rw [w2, h2, List.take_succ_eq_append_getElem lt, nats_append, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨p, hp, m⟩ | m)
      exacts [⟨p, List.mem_append_left _ hp, m⟩, ⟨_, List.mem_append_right _ List.mem_cons_self, A.val, hA, m⟩]
    · rintro ⟨p, hp, m⟩
      rcases List.mem_append.1 hp with c | c
      · exact .inl ⟨p, c, m⟩
      · obtain rfl := List.mem_singleton.1 c
        obtain ⟨B, hB, m⟩ := m
        exact .inr (hB.unique hA ▸ m)
  · rintro it it' x e ⟨h1, h2⟩
    simp only [keys.Terms.covers_beside_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by rwa [List.take_of_length_le (by simp)] at h2⟩

theorem groups_spec (W : Words64) (t₀ t : keys.Terms) (e0 : t₀.slots = t.slots) (h : Roomy t) (h2 : 2 ≤ t.slots.val) (g : Usize)
    (hg : g.val = groups t) :
    keys.Terms.covers_beside_loop0 t₀ ⟨0#usize, g⟩ t.n t.f (alloc.vec.Vec.new U32) g ⦃ r => ∀ x, x ∈ nats r.val ↔ x ∈ covers t ⦄ := by
  have big := usize_max W
  obtain ⟨g0, g1, g2⟩ := groups_facts h h2
  have ⟨h3, h4⟩ := h
  have h5 : 1 ≤ t.slots.val := by omega
  unfold keys.Terms.covers_beside_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length ≤ 31 * 2 ^ 31 * k ∧ ∀ x, x ∈ nats r.val ↔
    ∃ first < k, ∃ p ∈ sets (groupSize t first) t.slots.val 0, Made t.n.val (groups t) first (groupSize t first) p x) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro first it it' v lt e ⟨v1, v2⟩
    simp only [keys.Terms.covers_beside_loop0.body, e, bind_tc_ok, e0]
    have all : grouped t = t.f.val + g.val * (t.slots.val - 1) + 1 := by rw [hg]; rfl
    step as ⟨a, ha⟩
    have : g.val * a.val ≤ 31 := by rw [ha]; omega
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have ed : d.val = grouped t := by rw [hd, hc, hb, ha, all]
    step as ⟨u, hu⟩
    step as ⟨size, hsize⟩
    have es : size.val = groupSize t first.val := by rw [hsize, hu, ed, hg]; rfl
    have small := groupSize_le g0 (show first.val < grouped t by omega)
    refine spec_bind (Pₘ := fun picks : alloc.vec.Vec U32 => nats picks.val = sets size.val t.slots.val 0) ?_ fun picks hp => ?_
    · split
      · refine (spec_ok _).2 (List.eq_nil_iff_forall_not_mem.2 fun U hU => ?_).symm
        obtain ⟨u1, u2, -⟩ := mem_sets.1 hU
        have := Finset.card_le_card (members_subset u1)
        rw [Finset.card_range] at this
        scalar_tac
      · exact sets_spec W size t.slots 0#u32 h5 (by omega) (by omega)
    · have few : picks.val.length ≤ 2 ^ 31 := by
        rw [← nats_length, hp]
        exact (sets_le ..).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      step with group_spec t.n g first size v picks h4 (by omega) (fun b hb => by
        have := (lt_groupSize g0 (show first.val < grouped t by omega)).1 (es ▸ hb)
        rw [hg]; omega) (by omega) as ⟨w, w1, w2⟩
      refine ⟨_, rfl, by omega, fun x => ?_⟩
      rw [w2, v2, Nat.exists_lt_succ_right, hp, es, hg]
  · rintro it it' x e ⟨-, v2⟩
    simp only [keys.Terms.covers_beside_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun y => by rw [v2, hg, covers_made h h2]⟩
end Covers
open Covers

theorem covers_beside_spec (W : Words64) (t : keys.Terms) (f : Usize) (h : Roomy { t with f := f }) :
    keys.Terms.covers_beside t f ⦃ r => nats r.val = covers { t with f := f } ⦄ := by
  have ⟨h3, h4⟩ := h
  dsimp only at h3 h4
  unfold keys.Terms.covers_beside
  split
  · refine (spec_ok _).2 (List.eq_nil_iff_forall_not_mem.2 fun U hU => ?_).symm
    have := (mem_covers.1 hU).2.1
    dsimp only at this
    scalar_tac
  · have h2 : 2 ≤ t.slots.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨g, hg⟩
    step with groups_spec W t { t with f := f } rfl h h2 g (by rw [hg, hb, ha, hc]; rfl) as ⟨out, ho⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with sort_spec out.slice as ⟨s, s1, s2⟩
    refine spec_mono (dedup_spec ⟨s⟩ s1) fun r hr => hr.1.eq_of_mem_iff (covers_sorted _) fun x => ?_
    exact (hr.2 x).trans ((s2 x).trans (ho x))
@[step] theorem covers_spec (W : Words64) (t : keys.Terms) (h : Valid t) : keys.Terms.covers t ⦃ r => nats r.val = covers t ⦄ :=
  covers_beside_spec W t t.f (roomy h)

theorem with_spec' (all : Slice U32) (j : Usize) (hj : j.val < 32) :
    keys.with all j ⦃ r => nats r.val = (nats all.val).filter (·.testBit j.val) ⦄ := by
  unfold keys.with keys.with_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => nats r.val = ((nats all.val).take k).filter (·.testBit j.val)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro i it it' v lt e hv
    have lt : i.val < all.val.length := by simpa using lt
    have len : v.val.length ≤ i.val := by
      rw [← nats_length, hv]
      exact (List.length_filter_le ..).trans (List.length_take_le ..)
    have next : ((nats all.val).take (i.val + 1)).filter (·.testBit j.val) =
        nats v.val ++ if (all.val[i.val]'lt).val.testBit j.val then [(all.val[i.val]'lt).val] else [] := by
      rw [List.take_succ_eq_append_getElem (by simpa using lt), List.filter_append, ← hv]
      simp [nats, List.filter_cons]
    simp only [keys.with_loop.body, e, bind_tc_ok, lift]
    step as ⟨p, hp⟩
    step as ⟨y, hy⟩
    have bit := bit_of p j.val y hy
    rw [next, ← hp]
    split
    · have on : p.val.testBit j.val = true := by
        have : (y &&& 1#u32).val = 1 := congrArg UScalar.val ‹_›
        rw [this] at bit
        cases c : p.val.testBit j.val <;> simp_all
      step as ⟨p', hp'⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, hp', ← hp, if_pos on, nats_append]; rfl⟩
    · have off : ¬ p.val.testBit j.val = true := fun c => by
        rw [c] at bit
        exact ‹¬ _› (UScalar.eq_of_val_eq bit)
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg off, List.append_nil]⟩
  · intro it it' x e hx
    simp only [keys.with_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
@[step] theorem covers_of_spec (W : Words64) (t : keys.Terms) (j : Usize) (h : Valid t) (hj : j.val < 32) :
    keys.Terms.covers_of t j ⦃ r => nats r.val = coversOf t j.val ⦄ := by
  unfold keys.Terms.covers_of
  step with covers_spec W t h as ⟨all, ha⟩
  refine spec_mono (with_spec' all.deref j hj) fun r hr => ?_
  rw [hr, deref_val, ha, coversOf]

end Refine.SeedEngine.Proof
