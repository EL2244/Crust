import Refine.SeedEngine.Proof.Lam.Lists
/-! # Entries of eight lanes -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

abbrev LanesI (I : lam.Word W) := lam.eight.Lanes.Insts.Seed_engineLamWord I

theorem sm_sum (d k : ℕ) (f : ℕ → ℕ → R) : sm x d (fun i => ∑ l ∈ range k, f l i) = ∑ l ∈ range k, sm x d (f l) := by
  simp only [sm, sum_mul]; exact sum_comm

section
variable (L : Laws I φ)
include L
theorem lanes_default : lam.eight.Lanes.Insts.CoreDefaultDefault.default I.coredefaultDefaultInst ⦃ r => ∀ l, cell φ l r = 0 ⦄ := by
  unfold lam.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  exact spec_bind (spec_bind L.zero fun _ hz => (spec_ok _).2 (rd_repeat 8#usize hz)) fun _ h => (spec_ok _).2 h
theorem lanes_clone (a : lam.eight.Lanes W) : (lam.eight.Lanes.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst).clone a = ok a := by
  show lam.eight.Lanes.Insts.CoreCloneClone.clone _ a = _
  rw [lam.eight.Lanes.Insts.CoreCloneClone.clone, clone_array L.clone, bind_tc_ok]
theorem lanes_wipe : ∃ z, (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes I).coredefaultDefaultInst.default = ok z := by
  obtain ⟨z, e, -⟩ := spec_imp_exists (lanes_default L)
  exact ⟨z, e⟩
theorem wipes_lanes : Wipes (zeroize.Zeroize.Blanket (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes I)) := wipes_blanket (lanes_wipe L)
theorem lanes_of (a : U64) : lam.eight.Lanes.Insts.Seed_engineLamWord.of I a ⦃ r => ∀ l < 8, cell φ l r = (a.val : R) ⦄ := by
  unfold lam.eight.Lanes.Insts.Seed_engineLamWord.of
  refine spec_bind (L.of a) fun t ht => (spec_ok _).2 fun l hl => ?_
  rw [cell, Array.repeat_val, rd_replicate', if_pos (by simpa using hl), ht]
theorem lanes_add (a b : lam.eight.Lanes W) :
    lam.eight.Lanes.Insts.Seed_engineLamWord.add I a b ⦃ r => ∀ l < 8, cell φ l r = cell φ l a + cell φ l b ⦄ := by
  unfold lam.eight.Lanes.Insts.Seed_engineLamWord.add lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop
  refine spec_bind (put_loop' φ (fun s : lam.eight.Lanes W × Array W 8#usize => s.2.val) (·.val) (·.1 = b) _ 0
    (fun i => rd φ a.val i + rd φ b.val i) _ _ _ (by simp) (by simp) rfl ?_ ?_) fun r h => (spec_ok _).2 fun l hl => ?_
  · rintro i it it' ⟨b', t⟩ _ hi e rfl _ h
    simp only [lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.add L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hu, hv, h _ (by omega)], rfl⟩
  · rintro it it' ⟨b', t⟩ e
    simp [lam.eight.Lanes.Insts.Seed_engineLamWord.add_loop.body, e]
  · rw [cell, h.2, if_pos (by simpa using hl)]; rfl
theorem lanes_sub (a b : lam.eight.Lanes W) :
    lam.eight.Lanes.Insts.Seed_engineLamWord.sub I a b ⦃ r => ∀ l < 8, cell φ l r = cell φ l a - cell φ l b ⦄ := by
  unfold lam.eight.Lanes.Insts.Seed_engineLamWord.sub lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop
  refine spec_bind (put_loop' φ (fun s : lam.eight.Lanes W × Array W 8#usize => s.2.val) (·.val) (·.1 = b) _ 0
    (fun i => rd φ a.val i - rd φ b.val i) _ _ _ (by simp) (by simp) rfl ?_ ?_) fun r h => (spec_ok _).2 fun l hl => ?_
  · rintro i it it' ⟨b', t⟩ _ hi e rfl _ h
    simp only [lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.sub L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hu, hv, h _ (by omega)], rfl⟩
  · rintro it it' ⟨b', t⟩ e
    simp [lam.eight.Lanes.Insts.Seed_engineLamWord.sub_loop.body, e]
  · rw [cell, h.2, if_pos (by simpa using hl)]; rfl
theorem lanes_mul (a b : lam.eight.Lanes W) :
    lam.eight.Lanes.Insts.Seed_engineLamWord.mul I a b ⦃ r => ∀ l < 8, cell φ l r = cell φ l a * cell φ l b ⦄ := by
  unfold lam.eight.Lanes.Insts.Seed_engineLamWord.mul lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop
  refine spec_bind (put_loop' φ (fun s : lam.eight.Lanes W × Array W 8#usize => s.2.val) (·.val) (·.1 = b) _ 0
    (fun i => rd φ a.val i * rd φ b.val i) _ _ _ (by simp) (by simp) rfl ?_ ?_) fun r h => (spec_ok _).2 fun l hl => ?_
  · rintro i it it' ⟨b', t⟩ _ hi e rfl _ h
    simp only [lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    step with Laws.mul L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hu, hv, h _ (by omega)], rfl⟩
  · rintro it it' ⟨b', t⟩ e
    simp [lam.eight.Lanes.Insts.Seed_engineLamWord.mul_loop.body, e]
  · rw [cell, h.2, if_pos (by simpa using hl)]; rfl
/-- Each lane of an entry computes as a word does. -/
theorem Laws.lane {l : ℕ} (hl : l < 8) : Laws (LanesI I) (cell φ l) :=
  ⟨lanes_clone L, spec_mono (lanes_default L) fun _ h => h l, lanes_wipe L, fun a => spec_mono (lanes_of L a) fun _ h => h l hl,
    fun a b => spec_mono (lanes_add L a b) fun _ h => h l hl, fun a b => spec_mono (lanes_sub L a b) fun _ h => h l hl,
    fun a b => spec_mono (lanes_mul L a b) fun _ h => h l hl⟩
omit L in
theorem put_spec (t : Array (lam.eight.Lanes W) 256#usize) (lane : Usize) (a : Array W 256#usize) :
    lam.eight.put I t lane a ⦃ r => ∀ l < 8, ∀ i, rd (cell φ l) r.val i = if l = lane.val % 8 then rd φ a.val i else rd (cell φ l) t.val i ⦄ := by
  refine spec_all (by norm_num) fun l hl => ?_
  unfold lam.eight.put lam.eight.put_loop
  refine spec_mono (put_loop (cell φ l) (·.val) _ 0 (fun i => if l = lane.val % 8 then rd φ a.val i else rd (cell φ l) t.val i) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h i => ?_
  · intro i it it' s _ hi e _ h
    simp only [lam.eight.put_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨c, back, hc, hb⟩
    step as ⟨y, hy⟩
    refine ⟨_, y, rfl, by simp [hb], ?_⟩
    rw [hy, cell, Array.set_val_eq, rd_set, len_array, hj, hu, ← h _ (by omega), ← rd_get (φ := cell φ l) (by scalar_tac), hc]
    have : lane.val % 8 < (8#usize).val := Nat.mod_lt _ (by norm_num)
    simp only [this, and_true]; rfl
  · intro it it' t e
    simp [lam.eight.put_loop.body, e]
  · rw [h.2]
    split
    · simp
    · split
      · rw [rd_past (by simp at *; omega), rd_past (by simp at *; omega)]
      · rfl
theorem take_spec (t : Array (lam.eight.Lanes W) 256#usize) (lane : Usize) :
    lam.eight.take I t lane ⦃ r => ∀ i, rd φ r.val i = rd (cell φ (lane.val % 8)) t.val i ⦄ := by
  unfold lam.eight.take lam.eight.take_loop
  step with Laws.zero L as ⟨z, hz⟩
  refine spec_mono (put_loop φ (·.val) _ 0 (rd (cell φ (lane.val % 8)) t.val) _ _ _ (by simp) (by rw [len_array, Nat.zero_add]) ?_ ?_) fun r h i => ?_
  · intro i it it' s _ hi e _ h
    simp only [lam.eight.take_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step with get_array (cell φ (lane.val % 8)) as ⟨c, hc⟩
    step with get_array φ as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, u, rfl, by simp [hy], by rw [hu, hj, ← hc]; rfl⟩
  · intro it it' t e
    simp [lam.eight.take_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [rd_repeat _ hz, rd_past (by rw [len_array]; scalar_tac)]
theorem spread_spec (a : Array W 256#usize) : lam.eight.spread I a ⦃ r => ∀ l < 8, ∀ i, rd (cell φ l) r.val i = rd φ a.val i ⦄ := by
  refine spec_all (by norm_num) fun l hl => ?_
  unfold lam.eight.spread lam.eight.spread_loop
  step with lanes_default L as ⟨z, hz⟩
  refine spec_mono (put_loop (cell φ l) (·.val) _ 0 (rd φ a.val) _ _ _ (by simp) (by rw [len_array, Nat.zero_add]) ?_ ?_) fun r h i => ?_
  · intro i it it' s _ hi e _ h
    simp only [lam.eight.spread_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, Array.repeat 8#usize u, rfl, by simp [hy], by rw [cell, Array.repeat_val, rd_replicate', if_pos (by simpa using hl), hu]⟩
  · intro it it' t e
    simp [lam.eight.spread_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [rd_repeat _ (hz l), rd_past (by rw [len_array]; scalar_tac)]
theorem across_spec (a : lam.eight.Lanes W) : lam.eight.across I a ⦃ r => φ r = ∑ l ∈ range 8, cell φ l a ⦄ := by
  unfold lam.eight.across lam.eight.across_loop
  step with Laws.zero L as ⟨z, hz⟩
  refine index_loop _ (fun k (s : lam.eight.Lanes W × W) => s.1 = a ∧ φ s.2 = ∑ l ∈ range k, cell φ l a) _ _ _ _ (by simp)
    ⟨rfl, by simpa using hz⟩ ?_ ?_
  · rintro i it it' ⟨b, t⟩ hi e ⟨rfl, h⟩
    simp only [lam.eight.across_loop.body, e, bind_tc_ok]
    step with get_array φ as ⟨u, hu⟩
    step with Laws.add L as ⟨w, hw⟩
    exact ⟨_, rfl, rfl, by rw [sum_range_succ, ← h, hw, hu]; rfl⟩
  · rintro it it' ⟨b, t⟩ e ⟨-, h⟩
    simp only [lam.eight.across_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem total_spec (root : modulusK x = 0) (t : Array (lam.eight.Lanes W) 512#usize) :
    lam.eight.total I t ⦃ r => ev φ x r = ∑ l ∈ range 8, ev (cell φ l) x t ⦄ := by
  unfold lam.eight.total lam.eight.total_loop
  step with Laws.zero L as ⟨z, hz⟩
  refine spec_bind (put_loop φ (·.val) _ 0 (fun i => ∑ l ∈ range 8, rd (cell φ l) t.val i) _ _ _ (by simp) (by rw [len_array, Nat.zero_add]) ?_ ?_)
    fun r h => spec_mono (reduce_spec L root r) fun _ e => ?_
  · intro i it it' s _ hi e _ h
    simp only [lam.eight.total_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    step with across_spec L as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, u, rfl, by simp [hy], by rw [hu, hc]; exact sum_congr rfl fun l _ => rd_get _⟩
  · intro it it' t e
    simp [lam.eight.total_loop.body, e]
  · rw [e, ev_congr fun i hi => by rw [h.2, if_pos (by simpa using hi), Nat.sub_zero], sm_sum]; rfl
end

end Refine.SeedEngine.Polys
