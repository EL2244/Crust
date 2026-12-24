import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldKp
import Refine.MoulinMajorityFull.Proof.PackedCheckSyl
import Rust.MoulinMajorityFull.Funs.PackedWeights
open MoulinMajority.Check moulin_majority_full.field
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem layer_inner {x : Slice field.Kp} {len s e : Usize} {n : ℕ} {F0 L : ℕ → MoulinMajority.Check.Kp} (he : e.val = s.val + len.val)
    (hL : ∀ j, s.val ≤ j → j < s.val + len.val → L j = F0 j + F0 (j + len.val) ∧ L (j + len.val) = F0 j - F0 (j + len.val))
    (hn : s.val + 2 * len.val ≤ n) (hx : Check.Tab Check.Is4 x.val n fun p => if p < s.val then L p else F0 p) :
    packed.weights.layer_loop0_loop0 ⟨s, e⟩ x len ⦃ y =>
      Check.Tab Check.Is4 y.val n fun p => if p < s.val + 2 * len.val then L p else F0 p ⦄ := by
  unfold packed.weights.layer_loop0_loop0
  have hl := hx.len
  refine Check.span_loop _ (fun j (y : Slice field.Kp) => Check.Tab Check.Is4 y.val n fun p =>
      if p < j ∨ (s.val + len.val ≤ p ∧ p < j + len.val) then L p else F0 p) _ _ _ _ (by omega)
    (hx.congr fun p _ => by split_ifs <;> first | rfl | omega) ?_ ?_
  · rintro j it it' y hj hlt e h
    have hj' : j.val < s.val + len.val := by omega
    have hyl := h.len
    simp only [packed.weights.layer_loop0_loop0.body, e, bind_tc_ok]
    step with Check.tab_slice y j h (by omega) as ⟨a, ha⟩
    step as ⟨i, ei⟩
    step with Check.tab_slice y i h (by omega) as ⟨b, hb⟩
    step as ⟨f, hf, ef⟩
    step as ⟨x1, ex1⟩
    step as ⟨f1, hf1, ef1⟩
    step as ⟨i1, ei1⟩
    step as ⟨y2, ey2⟩
    refine ⟨y2, rfl, ?_⟩
    obtain ⟨L1, L2⟩ := hL j.val hj (by omega)
    have ha' : kpOf a = F0 j.val := by rw [ha.2]; split_ifs <;> first | rfl | omega
    have hb' : kpOf b = F0 (j.val + len.val) := by rw [hb.2, ei]; split_ifs <;> first | rfl | omega
    have hv : y2.val = (y.val.set j.val f).set (j.val + len.val) f1 := by
      rw [ey2, ex1, Slice.set_val_eq, Slice.set_val_eq, ei1]
    rw [hv]
    refine (h.set (i := j.val) (g := fun p => if p < j.val + 1 ∨ (s.val + len.val ≤ p ∧ p < j.val + len.val) then
      (if p = j.val then L p else if p < j.val ∨ (s.val + len.val ≤ p ∧ p < j.val + len.val) then L p else F0 p)
      else F0 p) ⟨hf, by rw [ef, ha', hb', if_pos (by omega), if_pos rfl, L1]⟩ fun q _ hq => by
        split_ifs <;> first | rfl | omega).set ⟨hf1, ?_⟩ fun q _ hq => ?_
    · rw [ef1, ha', hb', if_pos (by omega), L2]
    · split_ifs <;> first | rfl | omega
  · rintro it it' y e h
    simp only [packed.weights.layer_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun p _ => ?_⟩
    rw [he]; split_ifs <;> first | rfl | omega
theorem layer_spec {x : Slice field.Kp} {len : Usize} {n : ℕ} {F0 : ℕ → MoulinMajority.Check.Kp} (h0 : 0 < len.val) (hd : 2 * len.val ∣ 256)
    (hn : 256 ≤ n) (hx : Check.Tab Check.Is4 x.val n F0) :
    packed.weights.layer x len ⦃ y => Check.Tab Check.Is4 y.val n fun p =>
      if p < 256 then Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) F0 p else F0 p ⦄ := by
  set L : ℕ → MoulinMajority.Check.Kp := fun p => if p < 256 then Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) F0 p else F0 p with hLdef
  unfold packed.weights.layer packed.weights.layer_loop0
  have hl := hx.len
  have hm : len.val ≤ 128 := by
    obtain ⟨q, hq⟩ := hd
    rcases q with _ | q
    · omega
    · nlinarith
  refine loop.spec_decr_nat (fun st => 256 - st.2.val)
    (fun st => st.2.val % (2 * len.val) = 0 ∧ st.2.val ≤ 256 ∧
      Check.Tab Check.Is4 st.1.val n fun p => if p < st.2.val then L p else F0 p) _ _ _ ?_
    ⟨by simp, by simp, hx.congr fun p _ => by simp⟩
  rintro ⟨y, st⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold packed.weights.layer_loop0.body
  dsimp only
  split_ifs with hs
  · have hs' : st.val < 256 := by simpa [SYLVESTER] using hs
    have hb : st.val + 2 * len.val ≤ 256 := by
      obtain ⟨q, hq⟩ := hd
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h1
      have : r < q := by nlinarith
      nlinarith
    step as ⟨i, ei⟩
    refine spec_bind (layer_inner (F0 := F0) (L := L) ei (fun j hj1 hj2 => ?_) (by omega) h3) fun y1 hy1 => ?_
    · have hjm : j % (2 * len.val) = j - st.val := by
        obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h1
        rw [show j = 2 * len.val * r + (j - st.val) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hjm' : (j + len.val) % (2 * len.val) = j - st.val + len.val := by
        obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h1
        rw [show j + len.val = 2 * len.val * r + (j - st.val + len.val) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      constructor
      · rw [hLdef]; simp only [if_pos (show j < 256 by omega), Slots.layer, hjm, if_pos (show j - st.val < len.val by omega)]
      · rw [hLdef]; simp only [if_pos (show j + len.val < 256 by omega), Slots.layer, hjm', if_neg (show ¬ (j - st.val + len.val < len.val) by omega), Nat.add_sub_cancel]
    · step as ⟨i1, ei1⟩
      step as ⟨s1, es1⟩
      have hs1 : s1.val = st.val + 2 * len.val := by rw [es1, ei1]
      refine ⟨?_, by omega, by rw [hs1]; exact hy1, by omega⟩
      rw [hs1, Nat.add_mod_right, h1]
  · simp only [spec_ok]
    have : st.val = 256 := by simp [SYLVESTER] at hs; omega
    exact h3.congr fun p _ => by rw [this]; simp only [hLdef]; split_ifs <;> rfl
theorem layer_congr {m : ℕ} (hd : 2 * m ∣ 256) (h0 : 0 < m) {G H : ℕ → MoulinMajority.Check.Kp} (e : ∀ q < 256, G q = H q) {p : ℕ} (hp : p < 256) :
    Slots.layer m (fun _ a b => a + b) (fun _ a b => a - b) G p = Slots.layer m (fun _ a b => a + b) (fun _ a b => a - b) H p := by
  obtain ⟨q, hq⟩ := hd
  have hb : p / (2 * m) < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm, ← hq]; exact hp)
  have hpe := Nat.div_add_mod p (2 * m)
  have hr := Nat.mod_lt p (show 0 < 2 * m by omega)
  have hup : 2 * m * (p / (2 * m)) + 2 * m ≤ 256 := by rw [hq]; nlinarith
  unfold Slots.layer
  split_ifs with h
  · rw [e p hp, e (p + m) (by omega)]
  · rw [e (p - m) (by omega), e p hp]

theorem sylvester_spec {x : Slice field.Kp} {n : ℕ} {F0 : ℕ → MoulinMajority.Check.Kp} (hn : 256 ≤ n) (hx : Check.Tab Check.Is4 x.val n F0) :
    packed.weights.sylvester x ⦃ y => Check.Tab Check.Is4 y.val n fun p => if p < 256 then stageG F0 256 p else F0 p ⦄ := by
  unfold packed.weights.sylvester packed.weights.sylvester_loop
  refine loop.spec_decr_nat (fun st => 256 - st.2.val)
    (fun st => ∃ t ≤ 8, st.2.val = 2 ^ t ∧ Check.Tab Check.Is4 st.1.val n fun p => if p < 256 then stageG F0 (2 ^ t) p else F0 p)
    _ _ _ ?_ ⟨0, by omega, by simp, hx.congr fun p _ => by split_ifs <;> simp [stageG_one]⟩
  rintro ⟨y, len⟩ ⟨t, ht, hl, h⟩
  dsimp only at hl h
  unfold packed.weights.sylvester_loop.body
  dsimp only
  split_ifs with hs
  · have hs' : len.val < 256 := by simpa [SYLVESTER] using hs
    have ht8 : t < 8 := by
      by_contra c
      have : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd : 2 * len.val ∣ 256 := by
      rw [hl, show (256 : ℕ) = 2 * 2 ^ t * 2 ^ (7 - t) by rw [mul_assoc, ← pow_add, show t + (7 - t) = 7 by omega]; norm_num]
      exact Dvd.intro _ rfl
    have h0 : 0 < len.val := by rw [hl]; positivity
    refine spec_bind (layer_spec h0 hd hn h) fun y1 hy1 => ?_
    step as ⟨l1, el1⟩
    refine ⟨⟨t + 1, by omega, by rw [el1, hl, pow_succ], hy1.congr fun p _ => ?_⟩, by omega⟩
    split_ifs with hp
    · rw [show 2 ^ (t + 1) = 2 * 2 ^ t by ring, stageG_step F0 ht8, hl]
      exact layer_congr (hl ▸ hd) (hl ▸ h0) (fun q hq => if_pos hq) hp
    · rfl
  · simp only [spec_ok]
    have h256 : len.val = 256 := by
      have : 256 ≤ len.val := by simpa [SYLVESTER] using hs
      have : 2 ^ t ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) ht
      omega
    have ht' : t = 8 := by
      rw [hl] at h256
      exact Nat.pow_right_injective (le_refl 2) (by simpa using h256)
    subst ht'
    simpa using h
theorem tab_vec_usize {α β : Type} {R : α → β → Prop} {n : ℕ} {f : ℕ → β} (s : alloc.vec.Vec α) (i : Usize)
    (h : Check.Tab R s.val n f) (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _

theorem omega_held0 {factors : Slice field.Kp} {c : Usize} {across : alloc.vec.Vec field.Kp} {m k : ℕ} {ρ : MoulinMajority.Check.Kp} {F : ℕ → MoulinMajority.Check.Kp}
    (hc : 0 < c.val) (ha : Check.Tab Check.Is4 across.val c.val fun i => ρ ^ i) (hf : Check.Tab Check.Is4 factors.val k F)
    (hm : m ≤ c.val * k) {e : Usize} (he : e.val = m) (cap : Usize) :
    packed.weights.omega_loop0 ⟨0#usize, e⟩ factors c across (alloc.vec.Vec.with_capacity field.Kp cap) ⦃ h =>
      Check.Tab Check.Is4 h.val m fun p => ρ ^ (p % c.val) * F (p / c.val) ⦄ := by
  unfold packed.weights.omega_loop0
  have hfl := hf.len
  refine Check.span_loop _ (fun j (h : alloc.vec.Vec field.Kp) => Check.Tab Check.Is4 h.val j fun p => ρ ^ (p % c.val) * F (p / c.val))
    _ _ _ _ (by scalar_tac) (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.Is4) _) ?_ ?_
  · rintro p it it' h - hlt e1 hh
    have hp : p.val < c.val * k := by omega
    simp only [packed.weights.omega_loop0.body, e1, bind_tc_ok]
    step as ⟨i, ei⟩
    step with tab_vec_usize across i ha (by rw [ei]; exact Nat.mod_lt _ hc) as ⟨a, haa⟩
    step as ⟨i1, ei1⟩
    step with Check.tab_slice factors i1 hf (by rw [ei1]; exact (Nat.div_lt_iff_lt_mul hc).2 (by rw [mul_comm]; exact hp)) as ⟨b, hb⟩
    step as ⟨f, hf1, ef⟩
    step as ⟨h1, eh1⟩
    refine ⟨h1, rfl, ?_⟩
    rw [eh1]
    exact hh.push ⟨hf1, by rw [ef, haa.2, hb.2, ei, ei1]⟩
  · rintro it it' h e1 hh
    simp only [packed.weights.omega_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← he]; exact hh⟩

theorem omega_scale {held : alloc.vec.Vec field.Kp} {ov : U64} {n : ℕ} {G : ℕ → MoulinMajority.Check.Kp} (hov : FpOk ov) (hn : 256 ≤ n)
    (hh : Check.Tab Check.Is4 held.val n G) :
    packed.weights.omega_loop1 ⟨0#usize, SYLVESTER⟩ held ov ⦃ h =>
      Check.Tab Check.Is4 h.val n fun p => if p < 256 then fpOf ov • G p else G p ⦄ := by
  unfold packed.weights.omega_loop1
  have hl := hh.len
  refine Check.span_loop _ (fun j (h : alloc.vec.Vec field.Kp) => Check.Tab Check.Is4 h.val n fun p =>
      if p < j then fpOf ov • G p else G p) _ _ _ _ (by simp [SYLVESTER])
    (hh.congr fun p _ => by simp) ?_ ?_
  · rintro p it it' h - hlt e1 hh'
    have hp : p.val < 256 := by simpa [SYLVESTER] using hlt
    simp only [packed.weights.omega_loop1.body, e1, bind_tc_ok]
    step with tab_vec_usize h p hh' (by omega) as ⟨a, ha⟩
    step as ⟨f, hf, ef⟩
    step as ⟨v, back, ev, eb⟩
    refine ⟨back f, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine hh'.set ⟨hf, ?_⟩ fun q _ hq => ?_
    · rw [ef, ha.2, if_neg (lt_irrefl _), if_pos (by omega)]
    · split_ifs <;> first | rfl | omega
  · rintro it it' h e1 hh'
    simp only [packed.weights.omega_loop1.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [SYLVESTER] using hh'⟩
end Refine.MoulinMajorityFull.Packed
