import Refine.OutsideTables.Proof.Pairs.Stored
import Refine.OutsideTables.Proof.Pairs.Start
import Refine.OutsideTables.Proof.Keys.Macs
/-! # The coordinator of a run for pair keys -/
noncomputable section
namespace Refine.OutsideTables.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.pairs (Pairing)
open Refine.SeedEngine.Proof.Setup
set_option linter.unusedSimpArgs false

/-- What message j adds to the reply to v. -/
def bit (r len j v : ℕ) (x : Bytes) : Bytes := if r = 1 then x.take len else if v = j then [] else part j (fun _ => len) x v
theorem bit_length (r len j v x) : (bit r len j v x).length ≤ len := by unfold bit part; split_ifs <;> simp
theorem one_spec (W : Words64) (round n len j : Usize) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) {G : ℕ → Bytes} (hn : n.val ≤ 89)
    (hl : len.val ≤ 1568) (hj : j.val < m.val.length) (hj' : j.val < n.val) (lm : m.val[j.val].val.length = if round.val = 1 then len.val else len.val * (n.val - 1))
    (e : owned out.val = (List.range n.val).map G) (hG : ∀ v, (G v).length < 2 ^ 30) :
    pairs.relay_loop0_loop0 ⟨0#usize, n⟩ round m len out j ⦃ r =>
      owned r.val = (List.range n.val).map fun v => G v ++ bit round.val len.val j.val v (bytes m.val[j.val].val) ⦄ := by
  have big := umax W
  unfold pairs.relay_loop0_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (List.range n.val).map fun v =>
    if v < k then G v ++ bit round.val len.val j.val v (bytes m.val[j.val].val) else G v) _ _ _ _ (by simp) (by simpa using e) ?_ ?_
  · intro v it it' x hv e hx
    have hv : v.val < n.val := hv
    have lx : x.val.length = n.val := by simpa [owned] using congrArg List.length hx
    have copy : ∀ a : Usize, a.val + len.val ≤ m.val[j.val].val.length →
        ((bytes m.val[j.val].val).drop a.val).take len.val = bit round.val len.val j.val v.val (bytes m.val[j.val].val) → (do
          let (v1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) x v
          let v2 ← Slice.index_usize m j
          let i ← a + len
          let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v2 { start := a, «end» := i }
          let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
          let out1 := back v3
          ok (ControlFlow.cont (it', out1) : ControlFlow _ (alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ r => ∃ s', r = .cont (it', s') ∧
            owned s'.val = (List.range n.val).map fun u =>
              if u < v.val + 1 then G u ++ bit round.val len.val j.val u (bytes m.val[j.val].val) else G u ⦄ := by
      intro a ha eb
      have := m.val[j.val].property
      step as ⟨u, back, hu, hb⟩
      have eu : bytes u.val = G v.val := by rw [hu, Proof.owned_at hx, if_neg (lt_irrefl _)]
      have lu := hG v.val
      rw [← eu, bytes_length] at lu
      step as ⟨w, hw⟩
      step as ⟨i, hi⟩
      step as ⟨t, ht, lt⟩
      step with extend_spec u t (by simp only [Slice.length] at lt; omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, owned_set hx]
      refine List.map_congr_left fun k _ => ?_
      by_cases c : k = v.val
      · rw [c, Function.update_self, if_pos (by omega), hy, bytes_append, eu, ht, bytes_slice, hi, hw, Nat.add_sub_cancel_left, eb]
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
    simp only [pairs.relay_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    by_cases r1 : round = 1#usize
    · have r1' : round.val = 1 := by rw [r1]; rfl
      rw [if_pos r1, bind_tc_ok, if_pos r1]
      exact copy 0#usize (by rw [lm, if_pos r1']; simp) (by rw [bit, if_pos r1']; rfl)
    have r1' : round.val ≠ 1 := fun c => r1 (UScalar.eq_of_val_eq c)
    rw [if_neg r1'] at lm
    have flag : (UScalar.cast_fromBool .Usize (decide (v > j))).val = if j.val < v.val then 1 else 0 := by
      by_cases c : j.val < v.val <;> simp [c]
    simp only [if_neg r1]
    refine spec_bind (Pₘ := fun (a : Usize) => a.val = len.val * (v.val - if j.val < v.val then 1 else 0)) ?_ fun a ha => ?_
    · step as ⟨i1, hi1⟩
      · rw [flag]; split <;> omega
      rw [flag] at hi1
      have : len.val * i1.val ≤ 1568 * 89 := Nat.mul_le_mul hl (by omega)
      step as ⟨a, ha⟩
      rw [ha, hi1]
    by_cases c : (v != j) = true <;> [rw [if_pos c]; rw [if_neg c]]
    · have c : v.val ≠ j.val := fun e => by simp [UScalar.eq_of_val_eq e] at c
      refine copy a ?_ ?_
      · rw [lm, ha, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by split <;> omega)
      · rw [bit, if_neg r1', if_neg c, part, total_const, ha]; split <;> rfl
    · have c : v.val = j.val := by simpa using c
      refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun u _ => ?_)⟩
      by_cases d : u = v.val
      · rw [d, if_neg (lt_irrefl _), if_pos (by omega), bit, if_neg r1', if_pos c, List.append_nil]
      · exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [pairs.relay_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi))⟩
theorem all_spec (W : Words64) (round n len : Usize) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (hn : n.val ≤ 89) (h0 : 0 < n.val)
    (hl : len.val ≤ 1568) (lm : m.val.length = n.val) (e : owned out.val = (List.range n.val).map fun _ => []) :
    pairs.relay_loop0 ⟨0#usize, n⟩ round m n len out ⦃ r => Matches (fun a b => owned a.val = b) r
      (if ∀ x ∈ owned m.val, x.length = if round.val = 1 then len.val else len.val * (n.val - 1) then
        .ok ((List.range n.val).map fun v => (List.range n.val).flatMap fun j => bit round.val len.val j v (owned m.val)[j]!) else .error .Malformed) ⦄ := by
  have big := umax W
  have lo : (owned m.val).length = n.val := by simpa [owned] using lm
  unfold pairs.relay_loop0
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) =>
    (∀ j < k, (owned m.val)[j]!.length = if round.val = 1 then len.val else len.val * (n.val - 1)) ∧
    owned x.val = (List.range n.val).map fun v => (List.range k).flatMap fun j => bit round.val len.val j v (owned m.val)[j]!) _ _ _ _ ⟨by simp, e⟩ ?_ ?_
  · rintro j it it' x - hj e ⟨h1, h2⟩
    have hj' : j.val < m.val.length := lm ▸ hj
    simp only [pairs.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (Pₘ := fun (k : Usize) => k.val = if round.val = 1 then len.val else len.val * (n.val - 1)) ?_ fun k hk => ?_
    · by_cases r1 : round = 1#usize
      · rw [if_pos r1, if_pos (by rw [r1]; rfl)]; exact (spec_ok _).2 rfl
      · rw [if_neg r1, if_neg fun c : round.val = 1 => r1 (UScalar.eq_of_val_eq c)]
        step as ⟨i, hi⟩
        have : len.val * i.val ≤ 1568 * 89 := Nat.mul_le_mul hl (by omega)
        step as ⟨k, hk⟩
        rw [hk, hi]
    by_cases c : (y.len != k) = true <;> [rw [if_pos c]; rw [if_neg c]]
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_neg fun a => by
        have := a (bytes y.val) (by rw [hy]; exact List.mem_map_of_mem (List.getElem_mem _))
        rw [← hk, bytes_length] at this; scalar_tac]
      rfl
    have ly : m.val[j.val].val.length = k.val := by rw [← hy]; scalar_tac
    step with one_spec W round n len j m x hn hl hj' hj (ly.trans hk) h2 as ⟨z, hz⟩
    · intro v
      refine lt_of_le_of_lt ?_ (show 89 * 1568 < 2 ^ 30 by norm_num)
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 1568 fun a ha => ?_).trans (by simp; omega)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact (bit_length ..).trans hl
    refine .inl ⟨_, rfl, fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      exacts [h1 i c, by rw [Setup.owned_at _ hj', bytes_length, ly, hk]]
    · rw [hz]; simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, Setup.owned_at _ hj']
  · rintro it it' x e ⟨h1, h2⟩
    simp only [pairs.relay_loop0.body, e, bind_tc_ok]
    rw [max_eq_right (by simp)] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_pos fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simpa [hi] using h1 i (lo ▸ hi)]
    exact h2
theorem flat_range (m : List Bytes) : ((List.range m.length).flatMap fun j => m[j]!) = m.flatten := by
  rw [List.flatMap_def]; congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [b]
theorem relay_spec (W : Words64) {p} (h : Row p) (round : Usize) (m : Messages) :
    pairs.relay p round m ⦃ r => Matches (fun a b => owned a.val = b) r (relayed (parties p) round.val (owned m.val)) ⦄ := by
  have := sizes h; have kb := bytes_val
  have three : pairs.ROUNDS.val = 3 := by simp [pairs.ROUNDS]
  have lo : (owned m.val).length = m.val.length := by simp [owned]
  unfold pairs.relay relayed
  step with parties_spec W h as ⟨n, hn⟩
  step with valid_spec W as ⟨v, hv⟩
  rw [if_pos (hv.2 h), ← hn]
  split
  · rw [spec_ok, if_pos (by scalar_tac)]; rfl
  split
  · rw [spec_ok, if_pos (by scalar_tac)]; rfl
  split
  · rw [spec_ok, if_pos (by scalar_tac)]; rfl
  have lm : m.val.length = n.val := by scalar_tac
  have r : 1 ≤ round.val ∧ round.val ≤ 3 := by scalar_tac
  rw [if_neg (by omega)]
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun (k : Usize) => k.val = if round.val = 1 then 64 else if round.val = 2 then 1568 else 32) ?_ fun k hk => ?_
  · step as ⟨k, hk⟩
    rw [hk]
    have : i.val = 0 ∧ round.val = 1 ∨ i.val = 1 ∧ round.val = 2 ∨ i.val = 2 ∧ round.val = 3 := by omega
    rcases this with c | c | c <;> simp [c.1, c.2, kb]
  refine spec_bind (strings_spec ..) fun out ho => ?_
  refine spec_mono (all_spec W round n k m out (by omega) (by omega) (by split_ifs at hk <;> omega) lm (by simp [ho, owned])) fun y hy => ?_
  by_cases r1 : round.val = 1
  · simp only [r1, if_true] at hk hy ⊢
    rw [hk] at hy
    split_ifs at hy ⊢ with c
    · convert hy using 2
      rw [← flat_range, lo, lm, eq_comm, List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
      refine List.flatMap_congr fun j hj => ?_
      have : j < (owned m.val).length := by simpa [lo, lm] using hj
      rw [bit, if_pos rfl, List.take_of_length_le (by rw [getElem!_pos (owned m.val) _ this, c _ (List.getElem_mem _)])]
    · exact hy
  · simp only [r1, if_false] at hk hy ⊢
    rw [hk] at hy
    split_ifs at hy ⊢ <;> first | exact hy | skip
    all_goals
      convert hy using 2
      refine List.map_congr_left fun v _ => (flatMap_others _ v (by simp [bit, r1]) fun j _ c => ?_).symm
      rw [bit, if_neg r1, if_neg (Ne.symm c)]

end Refine.OutsideTables.Proof.Pairs
