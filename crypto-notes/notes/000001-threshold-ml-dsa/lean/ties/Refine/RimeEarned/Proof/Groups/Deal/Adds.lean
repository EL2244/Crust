import Refine.RimeEarned.Proof.Groups.Deal.Shares
/-! # The test on the shares of a deal -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
namespace Deal
omit [rime_earned.Ext] in
/-- A loop that joins the bits of words, each of which is zero just if P holds. -/
theorem or_loop (body : Span × U32 → Result (ControlFlow (Span × U32) U32)) (P : ℕ → Prop) (B : ℕ) (a b : Usize) (s : U32)
    (hab : a.val ≤ b.val) (h0 : s.val < 2 ^ B)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ u : U32, u.val < 2 ^ B ∧ (u.val = 0 ↔ P i.val) ∧ r = cont (it', x ||| u) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => r.val < 2 ^ B ∧ (r.val = 0 ↔ s.val = 0 ∧ ∀ j, a.val ≤ j → j < b.val → P j) ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ x.val < 2 ^ B ∧ (x.val = 0 ↔ s.val = 0 ∧ ∀ j, a.val ≤ j → j < k → P j)) _ a b s hab
    ⟨le_rfl, h0, by simp; omega⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    refine spec_mono (hs i it it' x h1 hi e) ?_
    rintro _ ⟨u, u1, u2, rfl⟩
    refine ⟨_, rfl, by omega, by rw [UScalar.val_or]; exact Nat.or_lt_two_pow h2 u1, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h3, u2, and_assoc]
    exact and_congr_right fun _ => ⟨fun q j a b => if c : j = i.val then c ▸ q.2 else q.1 j a (by omega),
      fun q => ⟨fun j a b => q j a (by omega), q _ h1 (by omega)⟩⟩
  · rintro it it' x e ⟨-, h⟩
    exact spec_mono (hd it it' x e) fun _ q => ⟨x, q, h⟩
omit [rime_earned.Ext] in
theorem lt32 (u : U32) : u.val < 2 ^ 32 := by scalar_tac
theorem res_row {n v x} (h : Residues n v x) {l c : ℕ} (hl : l < n) (hc : c < 256) :
    ((v[l]!).val[c]!).val < prime ∧ (((v[l]!).val[c]!).val : ZMod prime) = x (256 * l + c) := res_iff.1 (h.at hl hc)
theorem apart_spec (a b : Slice Poly) {x y} (ha : Residues 7 a.val x) (hb : Residues 7 b.val y) {l : ℕ} (hl : l < 7) :
    groups.deal.apart a.val[l]! b.val[l]! ⦃ r => r.val < 2 ^ 20 ∧ (r.val = 0 ↔ ∀ c < 256, x (256 * l + c) = y (256 * l + c)) ⦄ := by
  unfold groups.deal.apart groups.deal.apart_loop
  refine spec_mono (or_loop _ (fun c => x (256 * l + c) = y (256 * l + c)) 20 _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro c it it' d _ hc en
    have hc : c.val < 256 := hc
    obtain ⟨a1, a2⟩ := res_row ha hl hc
    obtain ⟨b1, b2⟩ := res_row hb hl hc
    unfold groups.deal.apart_loop.body
    simp only [en, bind_tc_ok, lift]
    refine spec_bind (array_index _ c hc) fun u hu => spec_bind (array_index _ c hc) fun w hw => (spec_ok _).2 ⟨u ^^^ w, ?_, ?_, rfl⟩
    · rw [prime_eq] at a1 b1
      rw [UScalar.val_xor, hu, hw]; exact Nat.xor_lt_two_pow (by omega) (by omega)
    · rw [UScalar.val_xor, Nat.xor_eq_zero_iff, hu, hw, ← a2, ← b2]
      exact ⟨fun e => by rw [e], fun e => by
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] at this⟩
  · intro it it' d en
    unfold groups.deal.apart_loop.body
    simp [en]
theorem differ_spec (a b : Slice Poly) {x y} (ha : Residues 7 a.val x) (hb : Residues 7 b.val y) :
    groups.deal.differ a b ⦃ r => r.val = 0 ↔ ∀ p < 1792, x p = y p ⦄ := by
  have la : a.val.length = 7 := ha.1
  have lb : b.val.length = 7 := hb.1
  unfold groups.deal.differ groups.deal.differ_loop
  refine spec_mono (or_loop _ (fun l => ∀ c < 256, x (256 * l + c) = y (256 * l + c)) 32 _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => hr.2.trans ?_
  · intro l it it' d _ hl en
    have hl : l.val < 7 := by simpa [la] using hl
    unfold groups.deal.differ_loop.body
    simp only [en, bind_tc_ok, lift]
    refine spec_bind (slice_index a l (by omega)) fun u hu => spec_bind (slice_index b l (by omega)) fun w hw => ?_
    rw [hu, hw]
    exact spec_bind (apart_spec a b ha hb hl) fun z hz => (spec_ok _).2 ⟨z, lt32 z, hz.2, rfl⟩
  · intro it it' d en
    unfold groups.deal.differ_loop.body
    simp [en]
  · simp only [Slice.len_val, Slice.length, la]
    exact ⟨fun q p hp => by simpa [Nat.div_add_mod] using q.2 (p / 256) (by simp) (by omega) (p % 256) (by omega),
      fun q => ⟨rfl, fun l _ hl c hc => q _ (by omega)⟩⟩
theorem meet_spec (a b : Slice Poly) {x y} (ha : Residues 7 a.val x) (hb : Residues 7 b.val y) :
    groups.deal.meet a b ⦃ r => r.val = 0 ↔ ∀ l < 7, ∃ c < 256, x (256 * l + c) ≠ y (256 * l + c) ⦄ := by
  have la : a.val.length = 7 := ha.1
  have lb : b.val.length = 7 := hb.1
  unfold groups.deal.meet groups.deal.meet_loop
  refine spec_mono (or_loop _ (fun l => ∃ c < 256, x (256 * l + c) ≠ y (256 * l + c)) 32 _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => hr.2.trans ?_
  · intro l it it' d _ hl en
    have hl : l.val < 7 := by simpa [la] using hl
    unfold groups.deal.meet_loop.body
    simp only [en, bind_tc_ok, lift]
    refine spec_bind (slice_index a l (by omega)) fun u hu => spec_bind (slice_index b l (by omega)) fun w hw => ?_
    rw [hu, hw]
    refine spec_bind (apart_spec a b ha hb hl) fun z ⟨z1, z2⟩ => ?_
    step as ⟨t, ht⟩
    have ht : t.val = if z.val < 1 then 1 else 0 := ht.trans (Scalar.top_of_sub (k := 31) (y := 1#u32) rfl (by omega) (by decide))
    refine ⟨t, lt32 t, ?_, rfl⟩
    rw [ht, ← not_iff_not]
    push Not
    rw [← z2]
    split_ifs <;> omega
  · intro it it' d en
    unfold groups.deal.meet_loop.body
    simp [en]
  · simp [la]
theorem unfit_all (a : Slice Poly) {x} (ha : Residues 7 a.val x) :
    groups.deal.unfit a ⦃ r => r.val = 0 ↔ ∀ l < 7, ∃ c < 256, x (256 * l + c) ≠ 0 ⦄ := by
  have la : a.val.length = 7 := ha.1
  unfold groups.deal.unfit groups.deal.unfit_loop
  refine spec_mono (or_loop _ (fun l => ∃ c < 256, x (256 * l + c) ≠ 0) 32 _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => hr.2.trans ?_
  · intro l it it' d _ hl en
    have hl : l.val < 7 := by simpa [la] using hl
    unfold groups.deal.unfit_loop.body
    simp only [en, bind_tc_ok, lift]
    refine spec_bind (slice_index a l (by omega)) fun u hu => spec_bind (unfit_spec u fun c hc => ?_) fun z hz =>
      (spec_ok _).2 ⟨z, lt32 z, hz.trans ?_, rfl⟩
    · have := (res_row ha hl hc).1
      rw [prime_eq] at this; rw [hu]; omega
    · rw [hu, and_iff_right fun c hc => (res_row ha hl hc).1]
      refine exists_congr fun c => and_congr_right fun hc => not_congr ?_
      obtain ⟨a1, a2⟩ := res_row ha hl hc
      rw [← a2]
      exact ⟨fun e => by rw [e]; rfl, fun e => by
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a1, ZMod.val_zero] at this⟩
  · intro it it' d en
    unfold groups.deal.unfit_loop.body
    simp [en]
  · simp [la]
theorem through_spec (v : Slice groups.store.Body) {n f} (h : Shares n v.val f) (count x : Usize) (hc : 1 ≤ n ∧ count.val ≤ n ∧ n ≤ 25)
    (hx : x.val ≤ 32) : groups.deal.through v count x ⦃ r => Residues 7 r.val (through f count.val x.val) ⦄ := by
  have lv := h.1
  unfold groups.deal.through
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (all_spec count (by omega)) fun a ha => spec_bind (members_spec a) fun set hs => ?_
  rw [ha, members_all (by omega)] at hs
  refine spec_bind (slice_index v _ (by show 0 < _; omega)) fun b hb => spec_bind (copies _ (fun _ => rfl) _ _) fun o ho => ?_
  have lb : b.share.val.length = 7 := hb ▸ (h.2 0 hc.1).1
  simp only [vec_len_val, lb] at ho
  unfold groups.deal.through_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Residues 7 r.val fun p => ∑ i ∈ range k, f i p *
    (((List.range count.val).erase i).map fun j : ℕ => ((j : ZMod prime) + 1 - x.val) * ((j : ZMod prime) - i)⁻¹).prod) _ _ _ _ (by simp)
    (res_of (by simp [ho]) fun p hp => by rw [ho, cell_replicate _ _ _ hp]; simp [prime_eq]) ?_ ?_
  · rintro i it it' r hi en a1
    unfold groups.deal.through_loop.body
    simp only [en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index v i (by omega)) fun b hb => spec_bind (weight_spec _ i x (by
      rw [deref_val, hs]; exact ⟨List.nodup_range, fun u hu => by have := List.mem_range.1 hu; omega⟩) (by omega) hx) fun w ⟨w1, w2⟩ => ?_
    rw [deref_val, hs] at w2
    refine spec_bind (add_times_spec _ _ a1 (res_deref (hb ▸ h.2 i.val (by omega))) (by norm_num) w w1) fun s hs => (spec_ok _).2
      ⟨_, rfl, res_congr hs fun p _ => by rw [sum_range_succ, w2]⟩
  · rintro it it' r en a1
    unfold groups.deal.through_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1⟩
theorem adds_up_spec (h3 : Three ρ) (t : Usize) (ht : t.val = ρ.T) (v : Slice groups.store.Body) {f} (h : Shares ρ.N v.val f)
    (first : Slice Poly) {s : ℕ → ℤ} (hs : Residues 7 first.val fun p => s p) : groups.deal.adds_up t v first ⦃ r => r = true ↔ AddsUp ρ s f ⦄ := by
  have n := h3.nums
  have lv := h.1
  unfold groups.deal.adds_up
  simp only [lift, bind_tc_ok]
  refine spec_bind (through_spec v h t _ (by omega) (by simp)) fun w hw => spec_bind (differ_spec w.deref first (res_deref hw) hs) fun a ha => ?_
  have t13 : 13 ≤ t.val := by omega
  step as ⟨t1, h1⟩
  refine spec_bind (through_spec v h t1 _ (by omega) (by simp)) fun w1 hw1 => spec_bind (meet_spec w1.deref first (res_deref hw1) hs) fun b hb => ?_
  have l0 : groups.deal.adds_up_loop0 ⟨t, v.len⟩ t v (a ||| b) ⦃ r => r.val < 2 ^ 32 ∧ (r.val = 0 ↔ (a ||| b).val = 0 ∧
      ∀ i, t.val ≤ i → i < v.len.val → ∀ p < 1792, through f ρ.T (i + 1) p = f i p) ⦄ := by
    unfold groups.deal.adds_up_loop0
    refine or_loop _ _ 32 _ _ _ (by simp; omega) (lt32 _) ?_ ?_
    · intro i it it' d _ hi en
      have hi : i.val < ρ.N := by simpa [lv] using hi
      unfold groups.deal.adds_up_loop0.body
      simp only [en, bind_tc_ok, lift]
      step as ⟨i1, e1⟩
      refine spec_bind (through_spec v h t i1 (by omega) (by omega)) fun u hu => spec_bind (slice_index v i (by omega)) fun y hy => ?_
      rw [ht, e1] at hu
      exact spec_bind (differ_spec u.deref _ (res_deref hu) (res_deref (hy ▸ h.2 _ hi))) fun z hz => (spec_ok _).2 ⟨z, lt32 z, hz, rfl⟩
    · intro it it' d en
      unfold groups.deal.adds_up_loop0.body
      simp [en]
  refine spec_bind l0 fun c ⟨_, hc⟩ => ?_
  have l1 : groups.deal.adds_up_loop1 ⟨0#usize, v.len⟩ v c ⦃ r => r.val < 2 ^ 32 ∧ (r.val = 0 ↔ c.val = 0 ∧
      ∀ i, (0#usize).val ≤ i → i < v.len.val → ∀ l < 7, ∃ c < 256, f i (256 * l + c) ≠ 0) ⦄ := by
    unfold groups.deal.adds_up_loop1
    refine or_loop _ _ 32 _ _ _ (by simp) (lt32 _) ?_ ?_
    · intro i it it' d _ hi en
      have hi : i.val < ρ.N := by simpa [lv] using hi
      unfold groups.deal.adds_up_loop1.body
      simp only [en, bind_tc_ok, lift]
      exact spec_bind (slice_index v i (by omega)) fun y hy => spec_bind (unfit_all _ (res_deref (hy ▸ h.2 _ hi))) fun z hz =>
        (spec_ok _).2 ⟨z, lt32 z, hz, rfl⟩
    · intro it it' d en
      unfold groups.deal.adds_up_loop1.body
      simp [en]
  refine spec_bind l1 fun d ⟨_, hd⟩ => ?_
  simp only [core.hint.black_box, ct.open, bind_tc_ok, spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
  refine hd.trans ?_
  rw [hc, UScalar.val_or, Nat.or_eq_zero_iff, ha, hb, AddsUp, n.2.1, ht, h1, ht]
  simp [lv, and_assoc]
end Deal
end Refine.RimeEarned.Groups
