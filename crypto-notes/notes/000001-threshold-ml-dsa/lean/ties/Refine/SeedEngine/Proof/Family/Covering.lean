import Refine.SeedEngine.Proof.Family.Covered
/-! # Coverings -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
namespace Kin

theorem choose_spec (W : Words64) (n f : Usize) (hf : f.val ≤ n.val) (hn : n.val ≤ 26) : family.choose n f ⦃ r => r.val = n.val.choose f.val ⦄ := by
  have big : ∀ i, n.val.choose i ≤ 2 ^ 26 := fun i => (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) hn)
  unfold family.choose family.choose_loop
  step as ⟨b, hb⟩
  have eb : b.val = f.val := by rw [hb, usize_cast_u64]
  refine spec_bind (span_loop core.iter.range.IteratorRange.next_U64_spec _ (fun k (x : U64) => x.val = n.val.choose k)
    (fun x : U64 => x.val = n.val.choose f.val) _ _ _ (by simp) ?_ ?_) fun x hx => ?_
  · intro i it it' x _ hi e hx
    simp only [family.choose_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a.val = n.val := by rw [ha, usize_cast_u64]
    step as ⟨d, hd⟩
    have : x.val * d.val ≤ 2 ^ 26 * 26 := Nat.mul_le_mul (hx ▸ big _) (by omega)
    step as ⟨p, hp⟩
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [hy, hp, hj, hd, ea, hx, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · intro it it' x e hx
    simp only [family.choose_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [eb] using hx⟩
  · have := big f.val
    rw [spec_ok, UScalar.cast_val_eq, hx]
    refine Nat.mod_eq_of_lt ?_
    simp only [UScalarTy.numBits, show System.Platform.numBits = 64 from W]
    omega

theorem rising_spec (W : Words64) (n d : Usize) (l : Slice U32) (hn : n.val < 32) : family.rising n d l ⦃ r =>
    (r = true ↔ (nats l.val).Pairwise (· < ·) ∧ ∀ V ∈ nats l.val, V < 2 ^ n.val ∧ (members V).card = d.val) ⦄ := by
  unfold family.rising family.rising_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ (∀ i < k, 0 < i → (nats l.val)[i - 1]! < (nats l.val)[i]!) ∧
    ∀ i < k, (nats l.val)[i]! < 2 ^ n.val ∧ (members (nats l.val)[i]!).card = d.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' g lt e hg
    have lt : i.val < l.val.length := by simpa using lt
    have at' : ∀ j (h : j < l.val.length), (nats l.val)[j]! = (l.val[j]).val := fun j h => by simp [nats, h]
    simp only [family.rising_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : (nats l.val)[i.val]! = x.val := by rw [at' _ lt, hx]
    have small : y = 0#u32 ↔ x.val < 2 ^ n.val := by
      rw [Nat.shiftRight_eq_div_pow] at hy
      rw [← Nat.div_eq_zero_iff_lt (by positivity), ← hy]
      exact ⟨fun c => by rw [c]; rfl, fun c => UScalar.eq_of_val_eq c⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ x.val < 2 ^ n.val ∧ (members x.val).card = d.val) ?_ fun b hb => ?_
    · split
      · step as ⟨x', hx'⟩
        step with count_members_spec x' as ⟨c, hc⟩
        rw [decide_eq_true_iff, hx, ← hx', ← hc, ← U32.cast_Usize_val_eq c]
        rw [hx, ← hx'] at small
        exact ⟨fun g => ⟨small.1 ‹_›, by rw [g]⟩, fun g => UScalar.eq_of_val_eq g.2⟩
      · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (small.2 c.1) ‹_›⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (0 < i.val → (nats l.val)[i.val - 1]! < x.val)) ?_ fun b' hb' => ?_
    · split
      · exact (spec_ok _).2 ⟨fun _ c => by scalar_tac, fun _ => rfl⟩
      · have : 0 < i.val := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        rw [decide_eq_true_iff, ← hj, at' _ (by omega), ← hu, hx, ← hv]
        simp [this]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, hg, hb, hb', Nat.forall_lt_succ_right, ex]
      tauto
  · intro it it' g e hg
    simp only [family.rising_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hg.trans (and_congr ?_ ?_)⟩
    · rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
      constructor
      · intro h i hi
        have := h (i + 1) (by simpa using hi) (by omega)
        rwa [Nat.add_sub_cancel, getElem!_pos _ i (by omega), getElem!_pos _ (i + 1) hi] at this
      · intro h i hi p
        have hi : i < (nats l.val).length := by simpa using hi
        have := h (i - 1) (by omega)
        rw [getElem!_pos _ i hi, getElem!_pos _ (i - 1) (by omega)]
        simpa [show i - 1 + 1 = i by omega] using this
    · constructor
      · intro h V hV
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hV
        rw [← getElem!_pos (nats l.val) i hi]
        exact h i (by simpa using hi)
      · intro h i hi
        have hi : i < (nats l.val).length := by simpa using hi
        rw [getElem!_pos _ i hi]
        exact h _ (List.getElem_mem _)

theorem all_spec (W : Words64) {n : ℕ} (hn : n ≤ 26) (l : Slice U32) (c) (T : Tracks n c []) (hf : 1 ≤ c.f.val ∧ c.f.val ≤ 31)
    (h : ∀ V ∈ nats l.val, V < 2 ^ n) : family.Family.covering_loop ⟨0#usize, l.len⟩ l c ⦃ r => r.f = c.f ∧ Tracks n r (nats l.val) ⦄ := by
  unfold family.Family.covering_loop
  refine index_loop _ (fun k (r : family.Covered) => r.f = c.f ∧ Tracks n r ((nats l.val).take k)) _ _ _ _ (by simp) ⟨rfl, by simpa using T⟩ ?_ ?_
  · rintro i it it' x lt e ⟨e1, R⟩
    have lt : i.val < l.val.length := by simpa using lt
    simp only [family.Family.covering_loop.body, e, bind_tc_ok]
    step as ⟨V, hV⟩
    step with add_spec W R hn (e1 ▸ hf) V (h _ (hV ▸ List.mem_map_of_mem (List.getElem_mem _))) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, y1.trans e1, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using lt)]
    simpa [nats, hV] using y2
  · rintro it it' x e ⟨e1, R⟩
    simp only [family.Family.covering_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e1, by rwa [List.take_of_length_le (by simp)] at R⟩

/-- The count is that of all sets of f just if each lies in a set of L. -/
theorem count_iff {n f : ℕ} (hn : n ≤ 31) (L : List ℕ) : ((Finset.range (2 ^ n)).filter (Lies f L)).card = n.choose f ↔
    ∀ U < 2 ^ n, (members U).card = f → ∃ V ∈ L, members U ⊆ members V := by
  have all : ((Finset.range (2 ^ n)).filter fun U => (members U).card = f).card = n.choose f := by
    rw [← sets_length_all n f hn, ← List.toFinset_card_of_nodup ((sets_sorted n f 0).imp ne_of_lt)]
    congr 1; ext U; simp [mem_sets]
  have sub : (Finset.range (2 ^ n)).filter (Lies f L) ⊆ (Finset.range (2 ^ n)).filter fun U => (members U).card = f :=
    Finset.monotone_filter_right _ fun _ _ h => h.1
  rw [← all]
  constructor
  · intro e U hU c
    have := Finset.eq_of_subset_of_card_le sub e.ge
    exact (Finset.mem_filter.1 (this ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hU, c⟩ : U ∈ (Finset.range (2 ^ n)).filter (Lies f L))).2.2
  · intro h
    congr 1
    exact Finset.filter_congr fun U hU => ⟨fun c => c.1, fun c => ⟨c, h U (Finset.mem_range.1 hU) c⟩⟩
end Kin
open Kin

theorem coverings_holds : SeedEngine.Kin.Coverings := fun W n f d l => by
  have big := usize_max W
  have most : family.MOST.val = 26 := by simp [family.MOST]
  unfold family.Family.covering
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ n.val ≤ 26 ∧ 1 ≤ f.val ∧ f.val ≤ d.val ∧ 2 * d.val < n.val) ?_ fun b hb => ?_
  · split
    · split
      · split
        · split
          · step as ⟨i, hi⟩
            rw [decide_eq_true_iff]; scalar_tac
          · simp only [spec_ok]; scalar_tac
        · simp only [spec_ok]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    · simp only [spec_ok]; scalar_tac
  split
  swap
  · exact (spec_ok _).2 fun c => ‹¬ b = true› (hb.2 ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩)
  obtain ⟨h1, h2, h3, h4⟩ := hb.1 ‹_›
  unfold keys.MOST_SEEDS
  have w : System.Platform.numBits = 64 := W
  step as ⟨m, hm⟩
  have em : m.val = 2 ^ 22 := by
    rw [hm, Nat.shiftLeft_eq, Nat.one_mul]
    refine Nat.mod_eq_of_lt ?_
    simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]
    omega
  split
  · exact (spec_ok _).2 fun c => by have := c.2.2.2.2.1; have : l.val.length > m.val := by simpa using ‹l.len > m›
                                    omega
  have len : l.val.length ≤ 2 ^ 22 := by have : ¬ l.val.length > m.val := by simpa using ‹¬ l.len > m›
                                         omega
  step with rising_spec W n d l (by omega) as ⟨r, hr⟩
  split
  swap
  · exact (spec_ok _).2 fun c => ‹¬ r = true› (hr.2 ⟨c.2.2.2.2.2.1, c.2.2.2.2.2.2.1⟩)
  obtain ⟨r1, r2⟩ := hr.1 ‹_›
  step with new_spec W n f h1 as ⟨c, c1, T⟩
  step with all_spec W h1 l c T (by rw [c1]; omega) (fun V hV => (r2 V hV).1) as ⟨x, x1, R⟩
  step with alloc.slice.Slice.to_vec_spec as ⟨s, hs⟩
  step with choose_spec W n f (by omega) h1 as ⟨k, hk⟩
  have cnt := count_iff (f := f.val) (show n.val ≤ 31 by omega) (nats l.val)
  have := R.marks.2.2.1
  rw [x1, c1] at this
  rw [← this, ← hk] at cnt
  have es : s.val = l.val := by rw [hs]; rfl
  split
  · have cov := cnt.1 (by rw [‹x.count = k›])
    refine spec_bind (named_spec W _ (by dsimp only; omega) (by dsimp only; rw [es]; exact ⟨by omega, by decide⟩)) ?_
    rintro F ⟨e, hd⟩
    rw [e]
    refine (spec_ok _).2 ⟨h1, h2, h3, h4, len, r1, r2, cov, ?_, rfl, rfl, rfl, rfl, es⟩
    constructor <;> dsimp only
    · omega
    · rw [es]; exact ⟨r1, fun V hV => ⟨(r2 V hV).1, (r2 V hV).2.le⟩⟩
    · simp
    · exact hd
    · rw [es]; exact cov
    all_goals simp [nats]
  · exact (spec_ok _).2 fun c => ‹¬ x.count = k› (UScalar.eq_of_val_eq (cnt.2 c.2.2.2.2.2.2.2))

end Refine.SeedEngine.Proof
