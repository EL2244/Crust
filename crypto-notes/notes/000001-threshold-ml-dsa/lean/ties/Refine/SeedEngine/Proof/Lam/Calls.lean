import Refine.SeedEngine.Proof.Lam.Newton
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Statement.Lam
/-! # The public calls on elements of the check ring -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Refine.Mldsa (Gives read)

theorem ev_read {φ : W → R} {r : Array W 256#usize} {a : Array U64 256#usize} (h : ∀ i < 256, rd φ r.val i = rd (w64 R) a.to_slice.val i) :
    ev φ x r = ev (w64 R) x a := sm_congr fun i hi => by rw [h i hi, Array.val_to_slice]
theorem rd_powers {m n : ℕ} {z : List lam.Lam} (hz : ArePowersL m n z) {c : ℕ} (hc : c < z.length) :
    ev (w64 (Lam n)) (genL n) z[c] = zetaL m n ^ c := (elL_ev n _).symm.trans (hz.2 c hc).2

theorem lam_zero (n : ℕ) : IsL n lam.Lam.ZERO 0 := by
  have e : lam.Lam.ZERO = Array.repeat 256#usize 0#u64 := by unfold lam.Lam.ZERO; rfl
  rw [e]
  refine ⟨fun y hy => ?_, (elL_ev ..).trans (ev_zero (rd_repeat _ Nat.cast_zero))⟩
  rw [Array.repeat_val] at hy
  rw [List.eq_of_mem_replicate hy]; exact Nat.two_pow_pos n
theorem lam_plus (a b : lam.Lam) (n : Usize) (hn : n.val < 64) : lam.Lam.plus a b n ⦃ r => IsL n.val r (elL _ a + elL _ b) ⦄ :=
  spec_bind (plus_spec (plain64.onL hn.le) a b) fun p hp => spec_mono (lam_of_spec plain64 p n hn) fun _ h => by
    rwa [inL, ev_plus hp, ← elL_ev, ← elL_ev] at h
theorem lam_minus (a b : lam.Lam) (n : Usize) (hn : n.val < 64) : lam.Lam.minus a b n ⦃ r => IsL n.val r (elL _ a - elL _ b) ⦄ :=
  spec_bind (minus_spec (plain64.onL hn.le) a b) fun p hp => spec_mono (lam_of_spec plain64 p n hn) fun _ h => by
    rwa [inL, ev_minus hp, ← elL_ev, ← elL_ev] at h
theorem lam_times (a b : lam.Lam) (n : Usize) (hn : n.val < 64) : lam.Lam.times a b n ⦃ r => IsL n.val r (elL _ a * elL _ b) ⦄ := by
  unfold lam.Lam.times
  split
  · have L := plain32.onL (n := n.val) (by scalar_tac)
    simp only [lift, bind_tc_ok]
    exact spec_bind (read_spec L _) fun u hu => spec_bind (read_spec L _) fun v hv => spec_bind (times_spec L (root_L _) u v) fun p hp =>
      spec_mono (lam_of_spec plain32 p n hn) fun _ h => by rwa [inL, hp, ev_read hu, ev_read hv, ← elL_ev, ← elL_ev] at h
  · exact spec_bind (times_spec (plain64.onL hn.le) (root_L _) a b) fun p hp => spec_mono (lam_of_spec plain64 p n hn) fun _ h => by
      rwa [inL, hp, ← elL_ev, ← elL_ev] at h
theorem lam_draw (W64 : Words64) (n : Usize) (hn : n.val ≤ 56) {st t j} (h : Gives st t j) :
    lam.Lam.draw st n ⦃ r st' => IsL n.val r (lamOf _ (read t j (32 * n.val))) ∧ Gives st' t (j + 32 * n.val) ⦄ := by
  unfold lam.Lam.draw
  step as ⟨i, ei⟩
  refine spec_bind (alloc.vec.from_elem_spec _ 0#u8 i rfl) fun v ⟨_, lv⟩ => spec_bind (lend_vec v) ?_
  rintro ⟨s, back⟩ ⟨es, eb⟩
  refine spec_bind (Refine.Mldsa.squeeze_spec st s h) ?_
  rintro ⟨st', y⟩ ⟨ly, ey, g⟩
  have ls : s.val.length = 32 * n.val := by rw [es, ← ei]; exact lv
  rw [ls] at ly ey g
  refine spec_bind (take_wide_spec W64 _ 256#usize n (by simp) hn) fun r hr => ?_
  have lt := Take.number_lt' y.val
  rw [deref_val, eb, unpack, if_pos ⟨by rw [bytes_length, ly]; scalar_tac, by rwa [ly, show 8 * (32 * n.val) = n.val * 256 by omega] at lt⟩, ey] at hr
  cases r with
  | Err e => exact hr.elim
  | Ok values =>
    have hv : nats values.val = split n.val 256 (number (read t j (32 * n.val))) := hr
    have l : values.val.length = 256 := by simpa [split, nats] using congrArg List.length hv
    refine spec_bind (lend_array _) ?_
    rintro ⟨u, back'⟩ ⟨eu, eb'⟩
    refine spec_bind (copy_spec _ _ _ (by rw [eu, len_array, deref_val, l]; rfl)) fun _ e => (spec_ok _).2 ⟨?_, g⟩
    have e' : (back' values.deref).val = values.val := by rw [eb' _ (by rw [deref_val, l]; rfl), deref_val]
    subst e
    refine ⟨fun a ha => ?_, by rw [elL, e', hv]; rfl⟩
    have : a.val ∈ nats values.val := List.mem_map_of_mem (e' ▸ ha)
    rw [hv, split] at this
    obtain ⟨k, -, e⟩ := List.mem_map.1 this
    rw [← e]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem powers_on_spec {w : ℕ} {val : W → ℕ} (P : Plain I w val) (W64 : Words64) {m} (e : small.Small) (he : IsSmall e m) (n : Usize)
    (h1 : 1 ≤ n.val) (hn : n.val < 64) (hw : n.val ≤ w) (h64 : w ≤ 64) : lam.powers_on I e n ⦃ z => ArePowersL m n.val z.val ⦄ := by
  have em := he.2.1
  have m8 : m ≤ 8 := by rcases he.1 with rfl | rfl | rfl <;> omega
  unfold lam.powers_on lam.powers_on_loop
  refine spec_bind (powers_spec P W64 e he n h1 hw h64) fun z ⟨lz, hz⟩ => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec lam.Lam) => r.val.length = k ∧ ∀ c (h : c < r.val.length), IsL n.val r.val[c] (zetaL m n.val ^ c))
    _ _ _ _ (by simp) ⟨rfl, fun c h => absurd h (Nat.not_lt_zero c)⟩ ?_ ?_
  · rintro c it it' v hc e' ⟨lv, hI⟩
    simp only [lam.powers_on_loop.body, e', bind_tc_ok]
    have hc' : c.val < m := em ▸ hc
    step as ⟨a, ea⟩
    have := hz c.val hc'
    rw [← rd_get (lz ▸ hc'), ← ea] at this
    refine spec_bind (lam_of_spec P a n hn) fun l hl => ?_
    rw [this] at hl
    clear this hz
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, by simp [ev', lv], fun d hd => ?_⟩
    simp only [ev']
    by_cases g : d < v.val.length
    · rw [List.getElem_append_left g]; exact hI d g
    · obtain rfl : d = c.val := by simp [ev'] at hd; omega
      rw [List.getElem_append_right (by omega)]; simpa using hl
  · rintro it it' v e' hI
    simp only [lam.powers_on_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI.1.trans em, hI.2⟩
theorem lam_powers (W64 : Words64) {m} (e : small.Small) (he : IsSmall e m) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64) :
    lam.Lam.powers e n ⦃ z => ArePowersL m n.val z.val ⦄ := by
  unfold lam.Lam.powers
  split
  · exact powers_on_spec plain32 W64 e he n h1 hn (by scalar_tac) (by norm_num)
  · exact powers_on_spec plain64 W64 e he n h1 hn hn.le le_rfl
theorem lam_embed {m} (hm : Degree m) (z : Slice lam.Lam) (a : Array U64 8#usize) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64)
    (hz : ArePowersL m n.val z.val) : lam.Lam.embed z a n ⦃ r => IsL n.val r (intoL m _ (elG m _ a)) ⦄ := by
  have L := plain64.onL (n := n.val) hn.le
  have m8 : m ≤ 8 := by rcases hm with rfl | rfl | rfl <;> omega
  have lz := hz.1
  unfold lam.Lam.embed lam.Lam.embed_loop
  refine spec_bind (zero_spec L) fun o ho => spec_bind (index_loop _ (fun k (r : Array U64 256#usize) => ev (w64 (Lam n.val)) (genL _) r =
    along (zetaL m n.val) k ((nats a.val)[·]!)) (fun r => ev (w64 (Lam n.val)) (genL _) r = along (zetaL m n.val) m ((nats a.val)[·]!))
    _ _ _ (by simp) ((ev_zero ho).trans (by simp [along])) ?_ ?_) fun r hr => spec_mono (lam_of_spec plain64 r n hn) fun _ h => by
      rwa [inL, hr, ← intoL_along hm h1] at h
  · intro c it it' t hc e hI
    have hc' : c.val < z.val.length := by simpa using hc
    simp only [lam.Lam.embed_loop.body, e, bind_tc_ok]
    refine spec_bind (lend_array t) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    refine spec_bind (Slice.index_usize_spec z c hc') fun l el => spec_bind (get_array (w64 (Lam n.val)) a c (by simp; omega)) fun i ei =>
      spec_bind (add_scaled_spec L s l i (by simp [es])) fun s' ⟨ls, hs⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : ev (w64 (Lam n.val)) (genL _) (back s') = ev (w64 (Lam n.val)) (genL _) t + w64 _ i * ev (w64 (Lam n.val)) (genL _) l := by
      rw [ev, ev, ev, ← sm_mul, ← sm_add]
      exact sm_congr fun j _ => by rw [eb _ (by rw [ls, es, len_array]), hs, es, mul_comm]
    rw [this, hI, el, rd_powers hz hc', ei, rd_w64, along_sm, along_sm, sm_succ]
  · intro it it' t e hI
    simp only [lam.Lam.embed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, Slice.len_val, Slice.length, lz]⟩
/-- The sum over planes of packed lanes is the sum over lanes of images of points. -/
theorem pack_sum {m n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (count a : ℕ) (l : List U64) :
    ∑ c ∈ range m, zetaL m n ^ c * sm (genL n) 256 (fun i => if a + i < count then rd (w64 (Lam n)) l (c * count + (a + i)) else 0) =
      packL m n count l a := by
  simp only [packL, laneG, intoL_along hm h1]
  simp only [along, sm, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact sum_congr rfl fun c _ => by rw [rd_w64]; ring
  · simp
theorem pack_on_spec {w : ℕ} {val : W → ℕ} (P : Plain I w val) {m} (hm : Degree m) (z : Slice lam.Lam) (planes : Slice U64) (count a n : Usize)
    (h1 : 1 ≤ n.val) (hn : n.val < 64) (hw : n.val ≤ w) (hz : ArePowersL m n.val z.val) (hp : planes.val.length = m * count.val)
    (ha : a.val ≤ count.val) : lam.pack_on I z planes count a n ⦃ r => IsL n.val r (packL m _ count.val planes.val a.val) ⦄ := by
  have L := P.onL hw
  have lz := hz.1
  unfold lam.pack_on lam.pack_on_loop
  let f (c : ℕ) := zetaL m n.val ^ c * sm (genL n.val) 256 fun i =>
    if a.val + i < count.val then rd (w64 (Lam n.val)) planes.val (c * count.val + (a.val + i)) else 0
  refine spec_bind (sum_default L (genL _)) fun o ho => spec_bind (index_loop _
    (fun k (r : lam.Sum W) => sumOf (num (Lam n.val) val) (genL _) r = ∑ c ∈ range k, f c)
    (fun r => sumOf (num (Lam n.val) val) (genL _) r = ∑ c ∈ range m, f c) _ _ _ (by simp) (ho.trans (by simp)) ?_ ?_) fun r hr =>
      spec_bind (sum_reduce_spec L (root_L _) r) fun p e => spec_mono (lam_of_spec P p n hn) fun _ h => by
        rwa [inL, e, hr, pack_sum hm h1] at h
  · intro c it it' t hc e hI
    have hc' : c.val < z.val.length := by simpa using hc
    have b : (c.val + 1) * count.val ≤ planes.val.length := hp ▸ Nat.mul_le_mul_right _ (by omega)
    have b' : (c.val + 1) * count.val = c.val * count.val + count.val := by ring
    have := planes.property
    have := z.property
    simp only [lam.pack_on_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨plane, ep, _⟩
    refine spec_bind (Slice.index_usize_spec z c hc') fun l el => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (read_spec L _) fun u hu => spec_bind (of_spec L (genL _) u) fun s1 k1 => spec_bind (read_spec L plane) fun v hv =>
      spec_bind (of_spec L (genL _) v) fun s2 k2 => spec_bind (sum_add_spec L t s1 s2 k1 k2) fun t' ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ht, hI, sum_range_succ, ev_read hu, el, rd_powers hz hc']
    refine congrArg _ (congrArg _ (sm_congr fun j hj => ?_))
    rw [hv j hj, ep, rd_slice, e3, e2, e1, e0, b', Nat.add_assoc]
    exact if_congr (by omega) rfl rfl
  · intro it it' t e hI
    simp only [lam.pack_on_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, Slice.len_val, Slice.length, lz]⟩
theorem lam_pack {m} (hm : Degree m) (z : Slice lam.Lam) (planes : Slice U64) (count a n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 64)
    (hz : ArePowersL m n.val z.val) (hp : planes.val.length = m * count.val) (ha : a.val ≤ count.val) :
    lam.Lam.pack z planes count a n ⦃ r => IsL n.val r (packL m _ count.val planes.val a.val) ⦄ := by
  unfold lam.Lam.pack
  split
  · exact pack_on_spec plain32 hm z planes count a n h1 hn (by scalar_tac) hz hp ha
  · exact pack_on_spec plain64 hm z planes count a n h1 hn hn.le hz hp ha

end Refine.SeedEngine.Polys
