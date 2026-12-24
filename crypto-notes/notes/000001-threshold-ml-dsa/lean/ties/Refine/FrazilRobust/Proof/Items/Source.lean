import Refine.FrazilRobust.Proof.Items.Order
import Refine.FrazilRobust.Proof.Profile.Facts
import Refine.Frazil.Proof.Sources.Base
import Refine.SeedEngineFirm.Proof.Tally.Names
import Refine.SeedEngine.Proof.Name
/-! Sources and panels. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Proof (all_on rising_spec arcIn_succ testBit_arcIn mem_rising rising_nodup rising_length rising_lt rising_le panels_eq)
open Refine.SeedEngineFirm (birthName birthBytes)
open frazil.key (Group)
open frazil.profile (Profile)
open seed_engine.firm.tally (Birth)
open Common (Bytes)

theorem upto_spec (n : Usize) : items.upto n ⦃ r => nats r.val = List.range n.val ⦄ := by
  unfold items.upto items.upto_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = List.range k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [items.upto_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, nats_append, hv, List.range_succ]; rfl⟩
  · intro it it' v e hv
    simpa [items.upto_loop.body, e] using hv
theorem keys_spec (W : Words64) (y j l : Usize) (hy : y.val < 2 ^ 32) (hj : j.val < 32) (hl : l.val < 32) :
    items.noise_key y j ⦃ r => r.val = noiseKey y.val j.val ⦄ ∧ items.term_key y j l ⦃ r => r.val = termKey y.val j.val l.val ⦄ := by
  have := size_max W
  have L : frazil.sources.LABELS.val = 576 := by simp [frazil.sources.LABELS]
  obtain ⟨a, e, ha⟩ := spec_imp_exists (Sources.attempt_spec W y hy)
  unfold items.noise_key items.term_key noiseKey termKey
  rw [e, ← ha]
  unfold attemptAt at ha
  constructor <;> simp only [bind_tc_ok] <;> step*

/-- No member lies outside the first n holders. -/
theorem inside_iff (S a : U32) {n : ℕ} (ha : a.val = 2 ^ n - 1) : (S &&& ~~~a) = 0#u32 ↔ S.val < 2 ^ n := by
  have pos := Nat.two_pow_pos n
  have bit : ∀ j, (S &&& ~~~a).val.testBit j = (S.val.testBit j && decide (n ≤ j)) := fun j => by
    have ex : (~~~a).val = 2 ^ 32 - (a.val + 1) := BitVec.toNat_not.trans (by simp)
    rw [UScalar.val_and, Nat.testBit_and, ex, Nat.testBit_two_pow_sub_succ (by scalar_tac), ha, Nat.testBit_two_pow_sub_one]
    by_cases j32 : j < 32
    · by_cases jn : j < n <;> simp [j32, jn]; omega
    · rw [Nat.testBit_lt_two_pow (i := j) (x := S.val) (lt_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right two_pos (by omega : 32 ≤ j)))]; simp
  rw [UScalar.eq_equiv]
  refine ⟨fun e => Nat.lt_pow_two_of_testBit _ fun j hj => ?_, fun e => Nat.eq_of_testBit_eq fun j => ?_⟩
  · have := bit j; rw [e] at this; simpa [hj] using this.symm
  · rw [bit]
    by_cases jn : n ≤ j
    · simp [Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right two_pos jn))]
    · simp [jn]
theorem count_spec (S : U32) : core.num.U32.count_ones S ⦃ r => (UScalar.cast .Usize r).val = card S.val ⦄ :=
  spec_mono (SeedEngine.Proof.count_members_spec S) fun r h => by
    have := usize_big
    rw [card, rising_length, ← h]; scalar_tac
theorem card_le {U n : ℕ} (h : U < 2 ^ n) : card U ≤ n := by
  have := (List.Nodup.subperm (rising_nodup U) fun j hj => List.mem_range.2 (rising_lt h hj)).length_le
  rwa [List.length_range] at this

variable {g : Group} {s s' : items.Source}
theorem IsSource.body_length (h : IsSource g s) : s.birth.body.val.length = 39 := by
  rw [← bytes_length, ← h.body.2, bodyOf_length]
theorem source_of_birth (h : IsSource g s) (h' : IsSource g s') (e : s.birth = s'.birth) : s = s' := by
  have o : s.order = s'.order := bodyOf_inj (small_of h.body.1) (small_of h'.body.1) (by rw [h.body.2, h'.body.2, e])
  have r : s.rid = s'.rid := array_inj (by rw [h.made.1, h'.made.1, e])
  have k : s.slots = s'.slots := UScalar.eq_of_val_eq (by rw [h.made.2, h'.made.2, crew, crew, e])
  cases s; cases s'; simp_all
theorem birth_inj {b b' : Birth} (k : b.kid = b'.kid) (u : b.setup = b'.setup) (e : birthBytes b = birthBytes b') : b = b' := by
  rw [birthBytes, birthBytes, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  obtain ⟨e3, e4⟩ := List.append_inj e (by simp)
  have a : b.preparers = b'.preparers := UScalar.eq_of_val_eq (le_inj (by scalar_tac) (by scalar_tac) e1)
  have := array_inj e2
  have := array_inj e3
  have := alloc.vec.Vec.ext _ _ (bytes_injective e4)
  cases b; cases b'; simp_all
theorem source_inj (h : IsSource g s) (h' : IsSource g s') (e : birthBytes s.birth = birthBytes s'.birth) : s = s' :=
  source_of_birth h h' (birth_inj (h.key.1.trans h'.key.1.symm) (h.key.2.trans h'.key.2.symm) e)
theorem IsSource.bytes_length (h : IsSource g s) : (birthBytes s.birth).length = 171 := by simp [birthBytes, IsSource.body_length h]
theorem sourceOf_eq (h : IsSource g s) : sourceOf g s.birth = .ok s := by
  have e : ∃ s', IsSource g s' ∧ s'.birth = s.birth := ⟨s, h, rfl⟩
  rw [sourceOf, ← h.body.2, orderIn_body h.body.1, dif_pos e, source_of_birth e.choose_spec.1 h e.choose_spec.2]; rfl
theorem sourceIn_eq (h : IsSource g s) : sourceIn g (birthBytes s.birth) = .ok s := by
  have e : ∃ s', IsSource g s' ∧ birthBytes s'.birth = birthBytes s.birth := ⟨s, h, rfl⟩
  rw [sourceIn, dif_pos e, source_inj e.choose_spec.1 h e.choose_spec.2, birthBytes, List.drop_left' (by simp), ← h.body.2, orderIn_body h.body.1]; rfl
theorem sourceIn_ok {b} (h : sourceIn g b = .ok s) : IsSource g s ∧ birthBytes s.birth = b := by
  unfold sourceIn at h
  cases e : orderIn (b.drop 132) <;> rw [e] at h
  · cases h
  · split_ifs at h with c
    · cases h; exact c.choose_spec
    · cases h
theorem sourceOf_ok {b} (h : sourceOf g b = .ok s) : IsSource g s ∧ s.birth = b := by
  unfold sourceOf at h
  cases e : orderIn (bytes b.body.val) <;> rw [e] at h
  · cases h
  · split_ifs at h with c
    · cases h; exact c.choose_spec
    · cases h
/-- A birth under the key of the group gives the source of its bytes. -/
theorem sourceIn_birth {b : Birth} (k : b.kid = g.kid) (u : b.setup = g.setup) : sourceIn g (birthBytes b) = sourceOf g b := by
  have same {s} (h : IsSource g s) : birthBytes s.birth = birthBytes b ↔ s.birth = b :=
    ⟨birth_inj (h.key.1.trans k.symm) (h.key.2.trans u.symm), congrArg _⟩
  by_cases c : ∃ s, IsSource g s ∧ s.birth = b
  · obtain ⟨s, h, rfl⟩ := c
    rw [sourceIn_eq h, sourceOf_eq h]
  · rw [sourceIn, sourceOf, dif_neg c, dif_neg fun ⟨s, h, e⟩ => c ⟨s, h, (same h).1 e⟩, birthBytes, List.drop_left' (by simp)]

theorem source_new (W : Words64) (g : Group) (hp : Robust g.profile) (b : Birth) (hb : b.body.val.length < 2 ^ 60) :
    items.Source.new g b ⦃ r => Matches (· = ·) r (sourceOf g b) ⦄ := by
  have := hp.numbers
  have := usize_big
  unfold items.Source.new
  step with count_spec as ⟨i, hi⟩
  simp only [lift, bind_tc_ok, array_ne]
  refine spec_bind (order_decode W _) fun r hr => ?_
  rw [deref_val] at hr
  cases e : orderIn (bytes b.body.val) <;> rw [e] at hr <;> cases r <;> try exact hr.elim
  · rw [sourceOf, e]
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact hr
  obtain rfl := hr
  have no : (¬ ∃ s, IsSource g s ∧ s.birth = b) → (ok (.Err .Order) : Result (core.result.Result items.Source seed_engine.Abort)) ⦃ r =>
      Matches (· = ·) r (sourceOf g b) ⦄ := fun h => by rw [sourceOf, e, dif_neg h]; exact (spec_ok _).2 rfl
  simp only [branch_ok, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c1
  · exact no fun ⟨s, h, x⟩ => c1 (x ▸ h.key.1)
  split <;> rename_i c2
  · exact no fun ⟨s, h, x⟩ => c2 (x ▸ h.key.2)
  step with all_on hp.tabled as ⟨a, ha⟩
  have key := inside_iff b.preparers a ha
  split <;> rename_i c3
  · exact no fun ⟨s, h, x⟩ => bne_iff_ne.1 c3 (key.2 (x ▸ h.crew.1))
  split <;> rename_i c4
  · exact no fun ⟨s, h, x⟩ => by have := h.crew.2; rw [crew, x] at this; scalar_tac
  step with ((SeedEngineFirm.Proof.births_holds W).2.1 b hb).2 as ⟨d, hd⟩
  step as ⟨f, hf⟩
  step as ⟨k, hk⟩
  have h : IsSource g ⟨b, _, d, k⟩ := ⟨⟨not_not.1 c1, not_not.1 c2⟩, orderIn_ok e, ⟨key.1 (not_not.1 fun x => c3 (bne_iff_ne.2 x)), by rw [crew]; scalar_tac⟩, hd, by
    rw [crew]; scalar_tac⟩
  exact (sourceOf_eq h).symm ▸ rfl

theorem IsSource.card (h : IsSource g s) : g.profile.t.val ≤ card (crew s) ∧ card (crew s) ≤ g.profile.n.val :=
  ⟨h.crew.2, card_le h.crew.1⟩
theorem IsSource.slots (h : IsSource g s) (hp : Robust g.profile) : 0 < s.slots.val ∧ s.slots.val ≤ g.profile.slots.val := by
  have := IsSource.card h; have := hp.numbers; have := h.made.2; omega
theorem arcIn_mem {U a c j : ℕ} (h : 0 < card U) (e : (arcIn U a c).testBit j) : j ∈ rising U := by
  rw [testBit_arcIn, decide_eq_true_eq] at e
  obtain ⟨i, -, rfl⟩ := e
  rw [getElem!_pos (rising U) _ (Nat.mod_lt _ h)]
  exact List.getElem_mem _
theorem and_of_bits {a b : ℕ} (h : ∀ j, a.testBit j → b.testBit j) : a &&& b = a :=
  Nat.eq_of_testBit_eq fun j => by rw [Nat.testBit_and]; cases e : a.testBit j <;> simp [h j, e]
theorem card_arcIn {U c : ℕ} (h : 0 < card U) (hc : c ≤ card U) (a : ℕ) : card (arcIn U a c) = c := by
  have e : members (arcIn U a c) = (Finset.range c).image fun i => (rising U)[(a + i) % (rising U).length]! := by
    ext j
    simp only [members, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun x => by simpa [testBit_arcIn] using x.2, fun x => ?_⟩
    have y : (arcIn U a c).testBit j := by simpa [testBit_arcIn] using x
    exact ⟨(mem_rising.1 (arcIn_mem h y)).1, y⟩
  rw [card, rising_length, e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj x
  dsimp only at x
  rw [getElem!_pos (rising U) _ (Nat.mod_lt _ h), getElem!_pos (rising U) _ (Nat.mod_lt _ h)] at x
  have := (rising_nodup U).getElem_inj_iff.1 x
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' a this) ((Finset.mem_range.1 hi).trans_le hc) ((Finset.mem_range.1 hj).trans_le hc)
theorem panel_spec (W : Words64) (h : IsSource g s) (hp : Robust g.profile) (a y : Usize) (ha : a.val < 2) (hy : y.val < 2 ^ 32) :
    items.Source.panel s g.profile a y ⦃ r => r.val = panelOf g.profile s a.val y.val ⦄ := by
  have := size_max W
  have := IsSource.card h
  have := hp.numbers
  have pos : 0 < (rising s.birth.preparers.val).length := by unfold card crew at *; omega
  unfold items.Source.panel items.Source.panel_loop items.Source.preparers panelOf crew
  simp only [bind_tc_ok]
  step with rising_spec as ⟨l, hl⟩
  step as ⟨c, hc⟩
  have ec : c.val = panelSize g.profile a.val := by simp [hc, panelSize, nats, ha]
  have le := (hp.tabled.panels_le a.val ha).2.2
  have len : l.val.length = (rising s.birth.preparers.val).length := by rw [← hl, nats_length]
  rw [← ec]
  refine index_loop _ (fun k (x : U32) => x.val = arcIn s.birth.preparers.val y.val k) _ _ _ _ (by simp) (by simp [arcIn]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [items.Source.panel_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have lt : k.val < l.val.length := by rw [hk]; exact Nat.mod_lt _ (by simp; omega)
    step as ⟨m, hm⟩
    have em : m.val = (rising s.birth.preparers.val)[(y.val + i.val) % (rising s.birth.preparers.val).length]! := by
      rw [← len, ← hj, show j.val % l.val.length = k.val by rw [hk]; simp, ← hl, hm]
      simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    have m32 : m.val < 32 := by
      rw [em, getElem!_pos (rising _) _ (Nat.mod_lt _ pos)]; exact (mem_rising.1 (List.getElem_mem _)).1
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ m.val := by
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two m32).trans_le (by simp [U32.size, U32.numBits])
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [arcIn_succ, ho, UScalar.val_or, hx, hb, em]⟩
  · intro it it' x e hx
    simp only [items.Source.panel_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem slot_spec (h : IsSource g s) (hp : Robust g.profile) (y : Usize) : items.Source.slot s y ⦃ r => r.val = slotOf s y.val ⦄ := by
  have := (IsSource.slots h hp).1
  unfold items.Source.slot slotOf
  step*

theorem sources : Sources := by
  refine fun W => ⟨by unfold items.Source.BYTES items.BODY; step*, fun n _ => upto_spec n, keys_spec W, fun g hp => ⟨source_new W g hp, fun _ _ => source_inj,
    fun s h => ⟨IsSource.bytes_length h, (IsSource.slots h hp).1, (IsSource.slots h hp).2, by simp [items.Source.preparers, crew], fun y hy => ?_⟩⟩⟩
  have := IsSource.card h
  have := hp.numbers
  have := hp.panels
  refine ⟨slot_spec h hp y, fun a ha => ⟨panel_spec W h hp a y ha hy, card_arcIn (by omega) ?_ _,
    and_of_bits fun j e => (mem_rising.1 (arcIn_mem (by omega) e)).2⟩, and_of_bits fun j e => ?_⟩
  · obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    all_goals rw [e]; omega
  · rw [panelOf, testBit_arcIn, decide_eq_true_eq] at e ⊢
    obtain ⟨i, hi, e⟩ := e
    exact ⟨i, by omega, e⟩

end Refine.FrazilRobust.Proof
