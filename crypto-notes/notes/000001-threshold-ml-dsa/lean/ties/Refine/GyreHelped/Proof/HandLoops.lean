import Refine.GyreHelped.Proof.Key
import Refine.GyreHelped.Proof.Wire
/-! # Loops and small parts of the hand-off -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem N1_val : key.N1.val = 1280 := by simp [key.N1]
theorem N2_val : key.N2.val = 1536 := by simp [key.N2]
theorem E_val : key.E_VALUES.val = 308 := by simp [key.E_VALUES]
theorem M_val : key.M_VALUES.val = 640 := by simp [key.M_VALUES]
theorem MOST_val : key.MOST.val = 1024 := by simp [key.MOST]
theorem Q_val : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]

theorem _root_.Refine.GyreHelped.Holds.deref {v : alloc.vec.Vec U32} {x} (h : Holds v.val x) : Holds v.deref.val x := by rwa [deref_val]
theorem slice_at {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx]; simp_lists
theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx]; simp_lists
theorem mem_iff_at {T : Type} [Inhabited T] {l : List T} {p : T → Prop} : (∀ x ∈ l, p x) ↔ ∀ j < l.length, p l[j]! := by
  constructor
  · intro h j hj
    rw [getElem!_pos l j hj]; exact h _ (List.getElem_mem hj)
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h j hj
    rwa [getElem!_pos l j hj] at this
theorem nodup_iff_at {T : Type} [Inhabited T] {l : List T} : l.Nodup ↔ ∀ i < l.length, ∀ j < i, l[i]! ≠ l[j]! := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i hi j hj
    rw [getElem!_pos l i hi, getElem!_pos l j (hj.trans hi)]; exact (h j i _ _ hj).symm
  · intro h i j hi hj l'
    have := h j hj i l'
    rw [getElem!_pos l i hi, getElem!_pos l j hj] at this; exact this.symm

/-- A loop on 0..n that appends, in each turn, a list that `abs` reads as `g i`. -/
theorem append_loop {T α : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (abs : T → α) (g : ℕ → List α) (n : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') →
      x.val.map abs = s.val.map abs ++ (List.range i.val).flatMap g →
      body (it, x) ⦃ r => ∃ x', x'.val.map abs = x.val.map abs ++ g i.val ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.map abs = s.val.map abs ++ (List.range n.val).flatMap g ⦄ := by
  refine index_loop body (fun k x => x.val.map abs = s.val.map abs ++ (List.range k).flatMap g) _ _ _ s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e h) ?_
    rintro _ ⟨x', hx, rfl⟩
    exact ⟨x', rfl, by rw [hx, h, List.range_succ, List.flatMap_append]; simp⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ hr => ⟨x, hr, h⟩

@[step] theorem shown_lane_spec : hand_off.SHOWN_LANE ⦃ r => r.val = 3073 ⦄ := by
  unfold hand_off.SHOWN_LANE
  have := N2_val
  step*
@[step] theorem width_spec (n : Usize) (h : n.val ≤ 1024) : hand_off.width n ⦃ r => r.val = 3764 + 11 * n.val ⦄ := by
  unfold hand_off.width key.OUTPUTS
  have := N1_val; have := N2_val; have := E_val; have := M_val
  step*

@[step] theorem below_spec (v : Slice U32) (b : U32) : hand_off.below v b ⦃ r => r = true ↔ ∀ x ∈ v.val, x.val < b.val ⦄ := by
  unfold hand_off.below hand_off.below_loop
  refine spec_mono (all_loop _ (fun j => v.val[j]!.val < b.val) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [hand_off.below_loop.body, e, bind_tc_ok]
    step with slice_at v i (by simpa using hi) as ⟨u, hu⟩
    rw [← hu]
    exact ⟨_, rfl, by simp⟩
  · intro it it' x e
    simp [hand_off.below_loop.body, e]
  · intro r h
    rw [h, mem_iff_at]
    exact ⟨fun h j hj => h.2 j (by simp) (by simpa using hj), fun h => ⟨rfl, fun j _ hj => h j (by simpa using hj)⟩⟩

@[step] theorem distinct_below_spec (v : Slice U32) (b : Usize) :
    hand_off.distinct_below v b ⦃ r => r = true ↔ v.val.Nodup ∧ ∀ x ∈ v.val, x.val < b.val ⦄ := by
  unfold hand_off.distinct_below hand_off.distinct_below_loop0
  refine spec_mono (all_loop _ (fun i => v.val[i]!.val < b.val ∧ ∀ j < i, v.val[i]! ≠ v.val[j]!) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < v.val.length := by simpa using hi
    simp only [hand_off.distinct_below_loop0.body, e, bind_tc_ok]
    step with slice_at v i hi as ⟨u, hu⟩
    step as ⟨w, hw⟩
    have inner (y : Bool) : hand_off.distinct_below_loop0_loop0 ⟨0#usize, i⟩ v y i ⦃ r =>
        r = true ↔ y = true ∧ ∀ j < i.val, v.val[i.val]! ≠ v.val[j]! ⦄ := by
      unfold hand_off.distinct_below_loop0_loop0
      refine spec_mono (all_loop _ (fun j => v.val[i.val]! ≠ v.val[j]!) _ _ _ (by simp) ?_ ?_) ?_
      · intro j it it' x _ hj e
        simp only [hand_off.distinct_below_loop0_loop0.body, e, bind_tc_ok]
        step with slice_at v i hi as ⟨a, ha⟩
        step with slice_at v j (hj.trans hi) as ⟨c, hc⟩
        rw [← ha, ← hc]
        split
        · rename_i h; exact ⟨_, rfl, by simp [h]⟩
        · rename_i h; exact ⟨_, rfl, by simp [h]⟩
      · intro it it' x e
        simp [hand_off.distinct_below_loop0_loop0.body, e]
      · intro r h
        rw [h]; simp
    have hw' : w.val = u.val := by rw [hw]; simp
    rw [← hu] at inner ⊢
    split
    · simp only [bind_tc_ok]
      step with inner as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy]
      exact ⟨fun h => by simp at h, fun h => by scalar_tac⟩
    · simp only [bind_tc_ok]
      step with inner as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy]
      exact ⟨fun h => ⟨h.1, by scalar_tac, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · intro it it' x e
    simp [hand_off.distinct_below_loop0.body, e]
  · intro r h
    rw [h, nodup_iff_at, mem_iff_at]
    exact ⟨fun h => ⟨fun j hj => (h.2 j (by simp) (by simpa using hj)).2, fun j hj => (h.2 j (by simp) (by simpa using hj)).1⟩,
      fun h => ⟨rfl, fun j _ hj => ⟨h.2 j (by simpa using hj), h.1 j (by simpa using hj)⟩⟩⟩

theorem pack_mask_spec {m : Vec 5 Fq} (v : Slice U32) (hv : Holds v.val (ofFn m)) :
    hand_off.pack_mask v ⦃ r => Holds r.val (ofFn (packMask m)) ⦄ := by
  unfold hand_off.pack_mask hand_off.pack_mask_loop
  have hl : v.val.length = 1280 := hv.len
  have hM := M_val
  refine spec_mono (push_loop _ (fun j x => ∀ h : j < 640, Is x (packMask m ⟨j, h⟩)) _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [hand_off.pack_mask_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    have h1 : Is u (m ⟨2 * i.val, by omega⟩) := by
      have := hv.ofFn_get ⟨2 * i.val, by omega⟩
      rwa [show u = v.val[2 * i.val]! by rw [hu]; simp_lists [ha]]
    have h2 : Is w (m ⟨2 * i.val + 1, by omega⟩) := by
      have := hv.ofFn_get ⟨2 * i.val + 1, by omega⟩
      rwa [show w = v.val[2 * i.val + 1]! by rw [hw]; simp_lists [hc, hb]]
    step with mul_is h2 (show Is 1024#u32 1024 from rfl) as ⟨y, hy⟩
    step with add_is h1 hy as ⟨z, hz⟩
    step as ⟨o, ho⟩
    exact ⟨z, o, fun _ => by rw [mul_comm (m _) 1024] at hz; exact hz, ho, rfl⟩
  · intro it it' x e
    simp [hand_off.pack_mask_loop.body, e]
  · intro r h
    exact holds_ofFn (by omega) fun i => h.2 i (by omega) i.2

/-- The digits from place `5 j` on that lie below place `k`, packed. -/
def packUpTo (e : Vec 6 Fq) (k : ℕ) (j : Fin 308) : Fq :=
  ∑ i : Fin 5, if h : 5 * j.val + i.val < 6 * 256 then (if 5 * j.val + i.val < k then 16 ^ (i : ℕ) * e ⟨5 * j.val + i.val, h⟩ else 0) else 0
theorem packUpTo_succ (e : Vec 6 Fq) {k : ℕ} (hk : k < 6 * 256) (j : Fin 308) : packUpTo e (k + 1) j =
    packUpTo e k j + if j.val = k / 5 then e ⟨k, hk⟩ * 16 ^ (k % 5) else 0 := by
  unfold packUpTo
  have key : (if j.val = k / 5 then e ⟨k, hk⟩ * 16 ^ (k % 5) else 0) =
      ∑ i : Fin 5, if 5 * j.val + i.val = k then e ⟨k, hk⟩ * 16 ^ (k % 5) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (⟨k % 5, by omega⟩ : Fin 5)]
      · rw [if_pos (by simp only; omega)]
      · intro b _ hb; rw [if_neg fun h' => hb (Fin.ext (by simp only; omega))]
      · simp
    · exact (sum_eq_zero fun i _ => if_neg (by omega)).symm
  rw [key, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : 5 * j.val + i.val = k
  · subst h1
    rw [dif_pos hk, dif_pos hk, if_pos (by omega), if_neg (by omega), if_pos rfl, zero_add, mul_comm,
      show (5 * j.val + i.val) % 5 = i.val by omega]
  · rw [if_neg h1, add_zero]
    split_ifs <;> first | rfl | omega

theorem pack_digits_spec {e : Vec 6 Fq} (v : Slice U32) (hv : Holds v.val (ofFn e)) :
    hand_off.pack_digits v ⦃ r => Holds r.val (ofFn (Layer.packE e)) ⦄ := by
  unfold hand_off.pack_digits hand_off.pack_digits_loop
  have hl : v.val.length = 1536 := hv.len
  have hN := N2_val
  have hE := E_val
  step as ⟨s, hs1, hs2⟩
  refine index_loop _ (fun k x => Holds x.val (ofFn (packUpTo e k))) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine holds_ofFn (by scalar_tac) fun i => ?_
    have : packUpTo e 0 i = 0 := sum_eq_zero fun _ _ => by simp
    rw [show (0#usize : Usize).val = 0 from rfl, this, hs1]
    have := i.2
    simp_lists
    rfl
  · intro i it it' x hi e' hx
    have hxl := hx.len
    simp only [hand_off.pack_digits_loop.body, e', bind_tc_ok]
    step as ⟨a, ha⟩
    step with vec_at x a (by omega) as ⟨u, hu⟩
    step with slice_at v i (by omega) as ⟨w, hw⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have h1 : Is u (packUpTo e i.val ⟨i.val / 5, by omega⟩) := by
      have := hx.ofFn_get ⟨i.val / 5, by omega⟩
      rwa [hu, ha]
    have h2 : Is w (e ⟨i.val, by omega⟩) := hw ▸ hv.ofFn_get ⟨i.val, by omega⟩
    have h3 : Is d (16 ^ (i.val % 5)) := by
      unfold Is
      rw [hd, hc, hb]
      have : i.val % 5 < 5 := by omega
      generalize i.val % 5 = r at this
      interval_cases r <;> simp [U32.size, U32.numBits] <;> rfl
    step with mul_is h2 h3 as ⟨y, hy⟩
    step with add_is h1 hy as ⟨z, hz⟩
    step as ⟨a', ha'⟩
    step as ⟨o, back, ho, hback⟩
    refine ⟨_, rfl, holds_ofFn (by rw [hback]; simpa using hxl) fun j => ?_⟩
    rw [packUpTo_succ e (by omega), hback]
    have := j.2
    split_ifs with hj
    · rw [show (⟨i.val / 5, by omega⟩ : Fin 308) = j from Fin.ext hj.symm] at hz
      simp only [alloc.vec.Vec.set_val_eq]
      rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, by omega⟩]
      exact hz
    · simp only [alloc.vec.Vec.set_val_eq]
      rw [add_zero, List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
      exact hx.ofFn_get j
  · intro it it' x e' hx
    simp only [hand_off.pack_digits_loop.body, e', bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hN] at hx
    convert hx using 2
    funext j
    exact sum_congr rfl fun i _ => by split_ifs <;> rfl
end Refine.GyreHelped.Hand
