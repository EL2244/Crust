import Refine.LargeEngine.Proof.Setup.Start
/-! # The coordinator of the run of pair keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs
set_option linter.unusedSimpArgs false

/-- What message j adds to the reply to v. -/
def added (r len v j : ℕ) (x : Bytes) : Bytes := if r = 1 then x.take len else if v = j then [] else part j (fun _ => len) x v
theorem added_length (r len v j x) : (added r len v j x).length ≤ len := by unfold added part; split_ifs <;> simp

variable [W : Fact Words64]
theorem sizes_spec (t : Terms) (round len : Usize) (m : Messages) (hn : 1 ≤ t.n.val ∧ t.n.val ≤ 256) (hl : len.val ≤ 1568)
    (lm : m.val.length = t.n.val) : setup.relay_loop0 t ⟨0#usize, t.n⟩ round m len true ⦃ r =>
      (r = true ↔ ∀ x ∈ owned m.val, x.length = if round.val = 1 then len.val else len.val * (t.n.val - 1)) ⦄ := by
  have big := umax
  unfold setup.relay_loop0
  refine spec_mono (all_loop _ (fun j => (owned m.val)[j]!.length = if round.val = 1 then len.val else len.val * (t.n.val - 1))
    _ _ _ (by simp) ?_ ?_) fun r h => h.trans (by rw [all_get, owned_length, lm]; simp)
  · intro j it it' x _ hj e
    have hj : j.val < m.val.length := lm ▸ hj
    simp only [setup.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    refine spec_bind (Pₘ := fun (k : Usize) => k.val = if round.val = 1 then len.val else len.val * (t.n.val - 1)) ?_ fun k hk => ?_
    · by_cases r1 : round = 1#usize
      · rw [if_pos r1, if_pos (by rw [r1]; rfl)]; exact (spec_ok _).2 rfl
      · rw [if_neg r1, if_neg fun c : round.val = 1 => r1 (UScalar.eq_of_val_eq c)]
        step as ⟨i, hi⟩
        have : len.val * i.val ≤ 1568 * 256 := Nat.mul_le_mul hl (by omega)
        step as ⟨k, hk⟩
        rw [hk, hi]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [owned_get _ hj, ← hv, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, hk, vec_len_val, bytes_length]
  · intro it it' x e
    simp [setup.relay_loop0.body, e]
theorem row_spec (round n len v : Usize) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) {G : ℕ → Bytes} (hn : n.val ≤ 256)
    (hl : len.val ≤ 1568) (hv : v.val < n.val) (lm : m.val.length = n.val)
    (hm : ∀ x ∈ owned m.val, x.length = if round.val = 1 then len.val else len.val * (n.val - 1))
    (e : owned out.val = (List.range n.val).map G) (hG : G v.val = []) :
    setup.relay_loop1_loop0 ⟨0#usize, n⟩ round m len out v ⦃ r => owned r.val = (List.range n.val).map
      (Function.update G v.val ((List.range n.val).flatMap fun j => added round.val len.val v.val j (owned m.val)[j]!)) ⦄ := by
  have big := umax
  unfold setup.relay_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (List.range n.val).map
    (Function.update G v.val ((List.range k).flatMap fun j => added round.val len.val v.val j (owned m.val)[j]!))) _ _ _ _ (by simp)
    (by simpa [← hG] using e) ?_ ?_
  · intro j it it' x hj e hx
    have hj : j.val < n.val := hj
    have hj' : j.val < m.val.length := lm ▸ hj
    have lx : x.val.length = n.val := by simpa [owned] using congrArg List.length hx
    have lj : m.val[j.val].val.length = _ := (bytes_length _).symm.trans (hm _ (List.mem_map_of_mem (List.getElem_mem hj')))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, owned_get _ hj']
    have ls : ((List.range j.val).flatMap fun j => added round.val len.val v.val j (owned m.val)[j]!).length ≤ 256 * 1568 := by
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 1568 fun a ha => ?_).trans (by simp; omega)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact (added_length ..).trans hl
    generalize ((List.range j.val).flatMap fun j => added round.val len.val v.val j (owned m.val)[j]!) = y at *
    have copy : ∀ a : Usize, a.val + len.val ≤ m.val[j.val].val.length →
        ((bytes m.val[j.val].val).drop a.val).take len.val = added round.val len.val v.val j.val (bytes m.val[j.val].val) → (do
          let (v1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) x v
          let v2 ← Slice.index_usize m j
          let i ← a + len
          let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v2 { start := a, «end» := i }
          let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
          let out1 := back v3
          ok (ControlFlow.cont (it', out1) : ControlFlow _ (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ r => ∃ s', r = .cont (it', s') ∧
            owned s'.val = (List.range n.val).map
              (Function.update G v.val (y ++ added round.val len.val v.val j.val (bytes m.val[j.val].val))) ⦄ := by
      intro a ha eb
      have := m.val[j.val].property
      step as ⟨u, back, hu, hb⟩
      have eu : bytes u.val = y := by rw [hu, owned_at hx, Function.update_self]
      rw [← eu, bytes_length] at ls
      step as ⟨w, hw⟩
      step as ⟨i, hi⟩
      step as ⟨t, ht, lt⟩
      step with extend_spec u t (by simp only [Slice.length] at lt; omega) as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, owned_set hx, Function.update_idem, hz, bytes_append, eu, ht, bytes_slice, hi, hw, Nat.add_sub_cancel_left, eb]
    simp only [setup.relay_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    by_cases r1 : round = 1#usize
    · have r1' : round.val = 1 := by rw [r1]; rfl
      rw [if_pos r1, bind_tc_ok, if_pos r1]
      exact copy 0#usize (by rw [lj, if_pos r1']; simp) (by rw [added, if_pos r1']; rfl)
    have r1' : round.val ≠ 1 := fun c => r1 (UScalar.eq_of_val_eq c)
    rw [if_neg r1'] at lj
    have flag := flag_val v j
    simp only [if_neg r1]
    refine spec_bind (Pₘ := fun (a : Usize) => a.val = len.val * (v.val - if j.val < v.val then 1 else 0)) ?_ fun a ha => ?_
    · step as ⟨i1, hi1⟩
      · rw [flag]; split <;> omega
      rw [flag] at hi1
      have : len.val * i1.val ≤ 1568 * 256 := Nat.mul_le_mul hl (by omega)
      step as ⟨a, ha⟩
      rw [ha, hi1]
    by_cases c : (v != j) = true <;> [rw [if_pos c]; rw [if_neg c]]
    · have c : v.val ≠ j.val := fun e => by simp [UScalar.eq_of_val_eq e] at c
      refine copy a ?_ ?_
      · rw [lj, ha, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by split <;> omega)
      · rw [added, if_neg r1', if_neg c, part, total_const, ha]; split <;> rfl
    · have c : v.val = j.val := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, by rw [added, if_neg r1', if_pos c, List.append_nil]; exact hx⟩
  · intro it it' x e hx
    simp only [setup.relay_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem rows_spec (t : Terms) (round len : Usize) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (hn : t.n.val ≤ 256)
    (hl : len.val ≤ 1568) (lm : m.val.length = t.n.val)
    (hm : ∀ x ∈ owned m.val, x.length = if round.val = 1 then len.val else len.val * (t.n.val - 1))
    (e : owned out.val = (List.range t.n.val).map fun _ => []) :
    setup.relay_loop1 t ⟨0#usize, t.n⟩ round m len out ⦃ r => owned r.val = (List.range t.n.val).map fun v =>
      (List.range t.n.val).flatMap fun j => added round.val len.val v j (owned m.val)[j]! ⦄ := by
  unfold setup.relay_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (List.range t.n.val).map fun v =>
    if v < k then (List.range t.n.val).flatMap fun j => added round.val len.val v j (owned m.val)[j]! else []) _ _ _ _ (by simp)
    (by simpa using e) ?_ ?_
  · intro v it it' x hv e hx
    simp only [setup.relay_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with row_spec round t.n len v m x hn hl hv lm hm hx (if_neg (lt_irrefl _)) as ⟨y, hy⟩
    refine ⟨_, rfl, hy.trans (List.map_congr_left fun u _ => ?_)⟩
    by_cases c : u = v.val
    · rw [c, Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [setup.relay_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi))⟩
theorem relay_spec (t : Terms) (round : Usize) (m : Messages) (ht : t.base.val < 2 ^ 63) :
    setup.relay t round m ⦃ r => Matches (fun a b => owned a.val = b) r (pairRelayed t round.val (owned m.val)) ⦄ := by
  have big := umax; have kb := kem_val
  have three : setup.ROUNDS.val = 3 := by simp [setup.ROUNDS]
  have lo := owned_length m.val
  unfold setup.relay pairRelayed
  dsimp only
  step as ⟨b, hb⟩
  split
  swap; · rw [spec_ok, if_pos fun c => ‹¬ _› (hb.2 c.1)]; rfl
  have valid := hb.1 ‹_›
  have := valid.small
  step as ⟨b1, hb1⟩
  split
  swap; · rw [spec_ok, if_pos fun c => ‹¬ _› (hb1.2 c.2.1)]; rfl
  have whole := hb1.1 ‹_›
  split
  · rw [spec_ok, if_pos fun c => by have := c.2.2.1; scalar_tac]; rfl
  split
  · rw [spec_ok, if_pos fun c => by have := c.2.2.2.1; scalar_tac]; rfl
  split
  · rw [spec_ok, if_pos fun c => by have := c.2.2.2.2; scalar_tac]; rfl
  have lm : m.val.length = t.n.val := by scalar_tac
  have r : 1 ≤ round.val ∧ round.val ≤ 3 := by scalar_tac
  rw [if_neg (not_not.2 ⟨valid, whole, by omega, r⟩)]
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun (k : Usize) => k.val = if round.val = 1 then 64 else if round.val = 2 then 1568 else 32) ?_ fun k hk => ?_
  · step as ⟨k, hk⟩
    rw [hk]
    have : i.val = 0 ∧ round.val = 1 ∨ i.val = 1 ∧ round.val = 2 ∨ i.val = 2 ∧ round.val = 3 := by omega
    rcases this with c | c | c <;> simp [c.1, c.2, kb]
  have hl : k.val ≤ 1568 := by split_ifs at hk <;> omega
  step with sizes_spec t round k m (by omega) hl lm as ⟨g, hg⟩
  split
  swap
  · rw [spec_ok]
    by_cases r1 : round.val = 1 <;> simp only [r1, if_true, if_false] at hk hg ⊢ <;> rw [if_neg fun c => ‹¬ _ = true› (hg.2 (hk ▸ c))] <;> rfl
  have hg := hg.1 ‹_›
  have : k.val * t.n.val ≤ 1568 * 256 := Nat.mul_le_mul hl (by omega)
  step as ⟨c, hc⟩
  refine spec_bind (strings_spec ..) fun out ho => ?_
  step with rows_spec t round k m out (by omega) hl lm hg (by simp [ho, owned]) as ⟨y, hy⟩
  by_cases r1 : round.val = 1 <;> simp only [r1, if_true, if_false] at hk hg ⊢ <;> rw [if_pos (hk ▸ hg)] <;> refine hy.trans ?_
  · rw [← flat_range, lo, lm, List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
    refine List.flatMap_congr fun j hj => ?_
    rw [added, if_pos r1, List.take_of_length_le (all_get.1 hg j (by simpa [lo, lm] using hj)).le]
  · refine List.map_congr_left fun v _ => flatMap_others _ v (by simp [added, r1]) fun j _ c => ?_
    rw [added, if_neg r1, if_neg (Ne.symm c), hk]

end Refine.LargeEngine.Proof.Setup
