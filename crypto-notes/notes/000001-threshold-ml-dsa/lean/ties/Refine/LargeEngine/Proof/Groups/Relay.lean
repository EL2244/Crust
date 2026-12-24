import Refine.LargeEngine.Proof.Groups.Carried
import Refine.LargeEngine.Proof.Setup.Relay
/-! # The coordinator of the run of keys of three -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false

variable [W : Fact Words64]
theorem column_spec (n j : Usize) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (to' : alloc.vec.Vec (alloc.vec.Vec Usize))
    {G : ℕ → Bytes} {C : ℕ → List ℕ} (hn : n.val ≤ 256) (hj : j.val < m.val.length) (ht : rows to' = (List.range n.val).map C)
    (small : ∀ v, (C v).length < 2 ^ 15) (own : C j.val = []) (e : owned out.val = (List.range n.val).map G) (hG : ∀ v, (G v).length < 2 ^ 40) :
    groups.relay_loop0_loop0 ⟨0#usize, n⟩ m out j to' 0#usize ⦃ r a => a.val = total n.val j.val (fun v => 32 * (C v).length) ∧
      ∃ G' : ℕ → Bytes, owned r.val = (List.range n.val).map G' ∧ (∀ v, (G' v).length ≤ (G v).length + 2 ^ 20) ∧
        (m.val[j.val].val.length = a.val → ∀ v < n.val, G' v = G v ++ part j.val (fun v => 32 * (C v).length) (bytes m.val[j.val].val) v) ⦄ := by
  have big := umax
  have lt := rows_count ht
  have zero : (fun v => 32 * (C v).length) j.val = 0 := by simp [own]
  unfold groups.relay_loop0_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) => y.2.val = total k j.val (fun v => 32 * (C v).length) ∧
    ∃ G' : ℕ → Bytes, owned y.1.val = (List.range n.val).map G' ∧ (∀ v, (G' v).length ≤ (G v).length + 2 ^ 20) ∧ (∀ v, k ≤ v → G' v = G v) ∧
      (m.val[j.val].val.length = total n.val j.val (fun v => 32 * (C v).length) →
        ∀ v < k, G' v = G v ++ part j.val (fun v => 32 * (C v).length) (bytes m.val[j.val].val) v)) _ _ _ _ (by simp)
    ⟨by simp, G, e, by simp, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro v it it' ⟨y, a⟩ hv e ⟨h1, G', h2, h3, h4, h5⟩
    have hv : v.val < n.val := hv
    dsimp only at h1 h2
    have ly : y.val.length = n.val := by simpa [owned] using congrArg List.length h2
    have room := total_room (len := fun v => 32 * (C v).length) zero hv
    have bound : a.val ≤ v.val * 2 ^ 20 := h1 ▸ total_le fun l => by have := small l; omega
    have := Nat.mul_le_mul_right (2 ^ 20) (show v.val ≤ 256 by omega)
    have := small v.val
    simp only [groups.relay_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, hc⟩
    have lc : c.val.length = (C v.val).length := by rw [hc, ← rows_at ht, nats_length]
    step as ⟨len, hlen⟩
    have hlen : len.val = 32 * (C v.val).length := by rw [hlen, vec_len_val, lc]
    step as ⟨i1, hi1⟩
    step as ⟨w, hw⟩
    refine spec_bind (Pₘ := fun (r : alloc.vec.Vec (alloc.vec.Vec U8)) => owned r.val = (List.range n.val).map (Function.update G' v.val
      (if a.val + len.val ≤ m.val[j.val].val.length then G v.val ++ ((bytes m.val[j.val].val).drop a.val).take len.val else G v.val))) ?_ fun y' hy' => ?_
    · split <;> rename_i d
      · have d : a.val + len.val ≤ m.val[j.val].val.length := by rw [← hw, ← hi1]; simpa using d
        step as ⟨u, back, hu, hb⟩
        have eu : bytes u.val = G v.val := by rw [hu, owned_at h2, h4 _ le_rfl]
        have lu := hG v.val
        rw [← eu, bytes_length] at lu
        step as ⟨w', hw'⟩
        step as ⟨i, hi⟩
        step as ⟨t, ht, lt⟩
        step with extend_spec u t (by simp only [Slice.length] at lt; omega) as ⟨z, hz⟩
        rw [hb, owned_set h2, if_pos d, hz, bytes_append, eu, ht, bytes_slice, hi, hw', Nat.add_sub_cancel_left]
      · have d : ¬ a.val + len.val ≤ m.val[j.val].val.length := by rw [← hw, ← hi1]; simpa using d
        rw [spec_ok, if_neg d, ← h4 _ le_rfl, Function.update_eq_self]; exact h2
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by rw [total_step (len := fun v => 32 * (C v).length) zero, ← h1, ← hlen]; exact ha', _, hy', fun u => ?_, fun u hu => ?_, fun l u hu => ?_⟩
    · rw [Function.update_apply]
      split_ifs with c1 c2
      · rw [c1, List.length_append, List.length_take]; omega
      · rw [c1]; omega
      · exact h3 u
    · rw [Function.update_of_ne (by omega)]; exact h4 u (by omega)
    · by_cases d : u = v.val
      · rw [d, Function.update_self, if_pos (by rw [l, h1, hlen]; exact room), part, ← h1, hlen]
      · rw [Function.update_of_ne d]; exact h5 l u (by omega)
  · rintro it it' ⟨y, a⟩ e ⟨h1, G', h2, h3, -, h5⟩
    simp only [groups.relay_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, G', h2, h3, fun l => h5 (l.trans h1)⟩
theorem columns_spec (t : Terms) (m : Messages) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (hn : 2 ≤ t.n.val ∧ t.n.val ≤ 256)
    (lm : m.val.length = t.n.val) (e : owned out.val = (List.range t.n.val).map fun _ => []) :
    groups.relay_loop0 t ⟨0#usize, t.n⟩ m out true ⦃ r good =>
      (good = true ↔ ∀ j < t.n.val, (owned m.val)[j]!.length = total t.n.val j (groupPart t.n.val 2 j)) ∧ (good = true → owned r.val =
        (List.range t.n.val).map fun v => (List.range t.n.val).flatMap fun j => part j (groupPart t.n.val 2 j) (owned m.val)[j]! v) ⦄ := by
  unfold groups.relay_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) => ∃ G : ℕ → Bytes, owned y.1.val = (List.range t.n.val).map G ∧
    (∀ v, (G v).length ≤ k * 2 ^ 20) ∧ (y.2 = true ↔ ∀ j < k, (owned m.val)[j]!.length = total t.n.val j (groupPart t.n.val 2 j)) ∧
    (y.2 = true → ∀ v < t.n.val, G v = (List.range k).flatMap fun j => part j (groupPart t.n.val 2 j) (owned m.val)[j]! v)) _ _ _ _ (by simp)
    ⟨_, e, by simp, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨y, g⟩ hj e ⟨G, h1, h2, h3, h4⟩
    have hj : j.val < t.n.val := hj
    have hj' : j.val < m.val.length := lm ▸ hj
    dsimp only at h1 h3 h4
    have ep : (fun v => 32 * (carry t.n.val j.val true v).length) = groupPart t.n.val 2 j.val := rfl
    simp only [groups.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with carried_spec t.n j true hn.1 hn.2 hj as ⟨c, hc⟩
    step with column_spec t.n j m y c hn.2 hj' hc (fun v => carried_small hj hn.2 _ _) (carried_self hj _) h1 (fun v =>
      lt_of_le_of_lt (h2 v) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show j.val ≤ 256 by omega)) (by norm_num))) as ⟨y', a, ha, G', k1, k2, k3⟩
    rw [ep] at ha k3
    step as ⟨w, hw⟩
    have key : decide (w.len = a) = true ↔ (owned m.val)[j.val]!.length = total t.n.val j.val (groupPart t.n.val 2 j.val) := by
      rw [decide_eq_true_eq, UScalar.eq_equiv, vec_len_val, ha, owned_get _ hj', bytes_length, hw]
    refine ⟨_, rfl, G', k1, fun v => by have := k2 v; have := h2 v; omega, by simp only [Bool.and_eq_true, h3, key, Nat.forall_lt_succ_right],
      fun d v hv => ?_⟩
    simp only [Bool.and_eq_true] at d
    have := key.1 d.2
    rw [owned_get _ hj', bytes_length] at this
    rw [k3 (this.trans ha.symm) v hv, h4 d.1 v hv, List.range_succ, List.flatMap_append, List.flatMap_singleton, owned_get _ hj']
  · rintro it it' ⟨y, g⟩ e ⟨G, h1, -, h3, h4⟩
    simp only [groups.relay_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h3, fun d => h1.trans (List.map_congr_left fun v hv => h4 d v (List.mem_range.1 hv))⟩
omit W in
theorem relayed_eq (t : Terms) {round : ℕ} (h : round ≠ 2) (m : List Bytes) : groupRelayed t round m = pairRelayed t round m := by
  unfold groupRelayed pairRelayed
  dsimp only
  refine ite_congr rfl (fun _ => rfl) fun c => ite_congr rfl (fun _ => rfl) fun r1 => ?_
  have lm := (not_not.1 c).2.2.1
  have ep (j : ℕ) : groupPart t.n.val round j = fun _ => 32 := funext fun v => by rw [groupPart, if_neg r1, if_neg h]
  simp only [ep, if_neg h]
  refine if_congr ?_ rfl rfl
  rw [all_get, lm]
  exact forall₂_congr fun j hj => by rw [total_const, if_pos hj]
theorem relay_spec (t : Terms) (round : Usize) (m : Messages) (ht : t.base.val < 2 ^ 63) :
    groups.relay t round m ⦃ r => Matches (fun a b => owned a.val = b) r (groupRelayed t round.val (owned m.val)) ⦄ := by
  have lo := owned_length m.val
  unfold groups.relay
  split
  · rw [relayed_eq t (by scalar_tac)]; exact Setup.relay_spec t round m ht
  have r2 : round.val = 2 := by scalar_tac
  unfold groupRelayed
  dsimp only
  step as ⟨b, hb⟩
  split
  swap; · rw [spec_ok, if_pos fun c => ‹¬ _ = true› (hb.2 c.1)]; rfl
  have valid := hb.1 ‹_›
  have := valid.small
  step as ⟨b1, hb1⟩
  split
  swap; · rw [spec_ok, if_pos fun c => ‹¬ _ = true› (hb1.2 c.2.1)]; rfl
  have whole := hb1.1 ‹_›
  split
  · rw [spec_ok, if_pos fun c => by have := c.2.2.1; scalar_tac]; rfl
  have lm : m.val.length = t.n.val := by scalar_tac
  rw [if_neg (not_not.2 ⟨valid, whole, by omega, by omega⟩), if_neg (by omega), r2]
  refine spec_bind (strings_spec ..) fun out ho => ?_
  step with columns_spec t m out (by omega) lm (by simp [ho, owned]) as ⟨y, g, g1, g2⟩
  split <;> rename_i d
  · rw [spec_ok, if_pos (g1.1 d)]
    refine (g2 d).trans (List.map_congr_left fun v hv => flatMap_others _ v ?_ fun _ _ _ => rfl)
    simp [part, groupPart, carried_self (List.mem_range.1 hv)]
  · rw [spec_ok, if_neg (mt g1.2 d)]; rfl

end Refine.LargeEngine.Proof.Threes
