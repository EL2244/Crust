import Refine.SeedEngine.Proof.Lam.Lists
/-! # Single products by three levels of Karatsuba's rule -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The product of run r, from the products f of the low halves, the high halves and their sums. -/
def kar (x : R) (h : ℕ) (f : ℕ → R) (r : ℕ) : R := f (3 * r) + x ^ (2 * h) * f (3 * r + 1) + x ^ h * (f (3 * r + 2) - f (3 * r) - f (3 * r + 1))
/-- f holds the halves of the first n runs g and their sums. -/
def Halves (x : R) (h n : ℕ) (g f : ℕ → R) : Prop := ∀ r < n, g r = f (3 * r) + x ^ h * f (3 * r + 1) ∧ f (3 * r + 2) = f (3 * r) + f (3 * r + 1)
/-- The zeros between the parts of a factor are in place. -/
def Padded (φ : W → R) (s : lam.Spread W) : Prop := ∀ t ≤ 27, ∀ j < 8, rd φ s.val (40 * t + j) = 0
/-- s is the cut form of the factor y. -/
def IsSpread (φ : W → R) (x : R) (s : lam.Spread W) (y : R) : Prop := Padded φ s ∧ ∃ one two, Halves x 128 1 (fun _ => y) one ∧
  Halves x 64 3 one two ∧ Halves x 32 9 two fun t => sm x 32 fun i => rd φ s.val (40 * t + 8 + i)
/-- The polynomial that a sum of products stands for. -/
def sumOf (φ : W → R) (x : R) (s : lam.Sum W) : R := kar x 128 (kar x 64 (kar x 32 (rd (ev φ x) s.val))) 0


/-- The d entries of a list from place a on, as a polynomial. -/
def seg (φ : W → R) (x : R) (l : List W) (a d : ℕ) : R := sm x d fun i => rd φ l (a + i)

theorem kar_congr {h n r : ℕ} {f g : ℕ → R} (e : ∀ t < 3 * n, f t = g t) (hr : r < n) : kar x h f r = kar x h g r := by
  unfold kar; rw [e _ (by omega), e (3 * r + 1) (by omega), e (3 * r + 2) (by omega)]
theorem kar_add (h r : ℕ) (f g : ℕ → R) : kar x h (fun t => f t + g t) r = kar x h f r + kar x h g r := by unfold kar; ring
theorem kar_zero {h r : ℕ} {f : ℕ → R} (e : ∀ t, f t = 0) : kar x h f r = 0 := by simp [kar, e]
theorem kar_mul {h n r : ℕ} {g f g' f' : ℕ → R} (a : Halves x h n g f) (b : Halves x h n g' f') (hr : r < n) :
    kar x h (fun t => f t * f' t) r = g r * g' r := by
  simp only [kar]
  rw [(a r hr).1, (a r hr).2, (b r hr).1, (b r hr).2, two_mul h, pow_add]; ring
theorem Halves.congr {h n : ℕ} {g f g' f' : ℕ → R} (a : Halves x h n g f) (eg : ∀ r < n, g' r = g r) (ef : ∀ t < 3 * n, f' t = f t) :
    Halves x h n g' f' := fun r hr => by
  rw [eg r hr, ef _ (by omega), ef (3 * r + 1) (by omega), ef (3 * r + 2) (by omega)]; exact a r hr

/-- A loop that writes block r of B entries at turn r. -/
theorem block_loop (φ : W → R) (body : Span × Slice W → Result (ControlFlow (Span × Slice W) (Slice W))) (B : ℕ) (F : ℕ → ℕ → R)
    (n : Usize) (s : Slice W) (hn : B * n.val ≤ s.val.length)
    (hs : ∀ (r : Usize) it it' (t : Slice W), r.val < n.val → nextOf it = ok (some r, it') → t.val.length = s.val.length →
      B * r.val + B ≤ s.val.length → (∀ i, rd φ t.val (B * r.val + i) = rd φ s.val (B * r.val + i)) →
      body (it, t) ⦃ y => ∃ (t' : Slice W) (u : List W), y = cont (it', t') ∧ t'.val = t.val.setSlice! (B * r.val) u ∧ u.length = B ∧
        ∀ i < B, rd φ u i = F r.val i ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) ⦃ y => y = done t ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ y => y.val.length = s.val.length ∧ (∀ r < n.val, ∀ i < B, rd φ y.val (B * r + i) = F r i) ∧
      ∀ j, B * n.val ≤ j → rd φ y.val j = rd φ s.val j ⦄ := by
  refine index_loop body (fun k t => t.val.length = s.val.length ∧ (∀ r < k, ∀ i < B, rd φ t.val (B * r + i) = F r i) ∧
    ∀ j, B * k ≤ j → rd φ t.val j = rd φ s.val j) _ _ _ _ (by simp) ⟨rfl, fun r hr => by simp at hr, fun _ _ => rfl⟩ ?_ ?_
  · rintro r it it' t hr e ⟨h1, h2, h3⟩
    have room : B * r.val + B ≤ s.val.length := (Nat.mul_le_mul_left B (Nat.succ_le_of_lt hr)).trans hn
    refine spec_mono (hs r it it' t hr e h1 room fun i => h3 _ (by omega)) ?_
    rintro _ ⟨t', u, rfl, e1, e2, e3⟩
    refine ⟨_, rfl, by simp [e1, h1], fun q hq i hi => ?_, fun j hj => ?_⟩
    · rw [e1, rd_setSlice _ _ _ _ (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with c | rfl
      · have : B * q + B ≤ B * r.val := Nat.mul_le_mul_left B (Nat.succ_le_of_lt c)
        rw [if_neg (by omega), h2 q c i hi]
      · rw [if_pos (by omega), Nat.add_sub_cancel_left, e3 i hi]
    · rw [Nat.mul_succ] at hj
      rw [e1, rd_setSlice _ _ _ _ (by omega), if_neg (by omega), h3 _ (by omega)]
  · rintro it it' t e ht
    exact spec_mono (hd it it' t e) fun _ h => ⟨t, h, ht⟩

theorem sm_setSlice {l s : List W} {a d : ℕ} (h : a + s.length ≤ l.length) (hd : a + s.length ≤ d) :
    sm x d (rd φ (l.setSlice! a s)) = sm x d (rd φ l) + x ^ a * (sm x s.length (rd φ s) - seg φ x l a s.length) := by
  rw [seg, ← sm_sub, ← sm_window _ hd, ← sm_add]
  refine sm_congr fun i _ => ?_
  rw [rd_setSlice _ _ _ _ h]
  split
  · rw [show a + (i - a) = i by omega]; ring
  · rw [add_zero]
theorem rd_flat {N : Usize} (l : List (Array W N)) (t : ℕ) {i : ℕ} (hi : i < N.val) :
    rd φ (l.flatMap (·.val)) (N.val * t + i) = rd (cell φ i) l t := by
  induction l generalizing t with
  | nil => simp [rd]
  | cons a l ih =>
    rw [List.flatMap_cons, rd_append, len_array]
    cases t with
    | zero => rw [if_pos (by omega)]; simp [rd, cell]
    | succ t =>
      rw [Nat.mul_succ, if_neg (by omega), show N.val * t + N.val + i - N.val = N.val * t + i by omega, ih]; simp [rd]
theorem length_flat {N : Usize} (l : List (Array W N)) : (l.flatMap (·.val)).length = N.val * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, len_array, List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem copy_eq (c : core.marker.Copy W) (s t : Slice W) (h : s.val.length = t.val.length) : core.slice.Slice.copy_from_slice c s t = ok t := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (copy_spec c s t h)
  exact e

section
variable (L : Laws I φ)
include L
theorem cut_run_spec (H S : Usize) (u y : Slice W) (hH : H.val ≤ S.val) (hu : u.val.length = 2 * H.val) (hy : y.val.length = 3 * S.val) :
    lam.cut_run H S I u y ⦃ r => r.val.length = y.val.length ∧ ∀ i, rd φ r.val i =
      if 2 * S.val ≤ i ∧ i < 2 * S.val + H.val then rd φ u.val (i - 2 * S.val) + rd φ u.val (H.val + (i - 2 * S.val))
      else if S.val ≤ i ∧ i < S.val + H.val then rd φ u.val (H.val + (i - S.val)) else if i < H.val then rd φ u.val i else rd φ y.val i ⦄ := by
  unfold lam.cut_run lam.cut_run_loop
  have := u.property
  have := y.property
  step as ⟨s, back, e1, l1, b1⟩
  step as ⟨s1, e2, l2⟩
  rw [copy_eq _ s s1 (by scalar_tac), bind_tc_ok]
  have ly : (back s1).val.length = y.val.length := by simp [b1]
  step as ⟨i, ei⟩
  step as ⟨s3, back1, e4, l4, b4⟩
  step as ⟨s4, e5, l5⟩
  rw [copy_eq _ s3 s4 (by scalar_tac), bind_tc_ok]
  have ly' : (back1 s4).val.length = y.val.length := by simp [b4, ly]
  refine spec_mono (put_loop φ (·.val) _ (2 * S.val) (fun i => rd φ u.val i + rd φ u.val (H.val + i)) _ _ _ (by simp) (by omega) ?_ ?_)
    fun r h => ⟨h.1.trans ly', fun j => ?_⟩
  · intro j it it' t _ hj e hl _
    simp only [lam.cut_run_loop.body, e, bind_tc_ok]
    step with get_slice φ as ⟨p, hp⟩
    step as ⟨j1, f1⟩
    step with get_slice φ as ⟨q, hq⟩
    step with Laws.add L as ⟨w, hw⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨z, hz⟩
    exact ⟨_, w, rfl, by simp [hz, f3, f2], by rw [hw, hp, hq, f1]⟩
  · intro it it' t e
    simp [lam.cut_run_loop.body, e]
  · have l2' : s1.val.length = H.val := l2
    have l5' : s4.val.length = H.val := by scalar_tac
    rw [h.2, b4, Slice.setSlice!_val, rd_setSlice _ _ _ _ (by omega), b1, rd_setSlice _ _ _ _ (by omega), l2', l5', e5, e2, rd_drop, rd_slice]
    simp only [show (0#usize).val = 0 from rfl, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and]
    split_ifs <;> rfl
theorem cut_spec (x : R) (H S : Usize) (u y : Slice W) {D n : ℕ} (hD : D = 2 * H.val) (h0 : 0 < H.val) (hH : H.val ≤ S.val) (hS : S.val ≤ 128)
    (hu : u.val.length = D * n) (hy : 3 * S.val * n ≤ y.val.length) : lam.cut H S I u y ⦃ r => r.val.length = y.val.length ∧
      Halves x H.val n (fun k => seg φ x u.val (D * k) D) (fun t => seg φ x r.val (S.val * t) H.val) ∧
      (∀ t < 3 * n, ∀ i, H.val ≤ i → i < S.val → rd φ r.val (S.val * t + i) = rd φ y.val (S.val * t + i)) ⦄ := by
  unfold lam.cut lam.cut_loop
  subst hD
  have := u.property
  have := y.property
  step as ⟨d, ed⟩
  step as ⟨k, ek⟩
  have hk : k.val = n := by rw [ek, ed, Slice.len_val, Slice.length, hu, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_mono (block_loop φ _ (3 * S.val) (fun r i =>
      if 2 * S.val ≤ i ∧ i < 2 * S.val + H.val then rd φ u.val (2 * H.val * r + (i - 2 * S.val)) + rd φ u.val (2 * H.val * r + (H.val + (i - 2 * S.val)))
      else if S.val ≤ i ∧ i < S.val + H.val then rd φ u.val (2 * H.val * r + (H.val + (i - S.val)))
      else if i < H.val then rd φ u.val (2 * H.val * r + i) else rd φ y.val (3 * S.val * r + i)) _ _ (hk ▸ hy) ?_ ?_)
    fun r ⟨h1, h2, _⟩ => ⟨h1, fun q hq => ?_, fun t ht i hi hi' => ?_⟩
  · intro r it it' t hr e hl room same
    have room' : 2 * H.val * r.val + 2 * H.val ≤ u.val.length := hu ▸ Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (hk ▸ hr))
    simp only [lam.cut_loop.body, e, bind_tc_ok]
    step as ⟨a0, f0⟩
    have g1 : a0.val * r.val = 2 * H.val * r.val := by rw [f0]
    step as ⟨a1, f1⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    have g4 : a2.val * a3.val = 2 * H.val * r.val + 2 * H.val := by rw [f2, f3, Nat.mul_succ]
    step as ⟨a4, f4⟩
    rw [f0] at f1
    step as ⟨s, es, ls⟩
    step as ⟨a5, f5⟩
    have g6 : a5.val * r.val = 3 * S.val * r.val := by rw [f5]
    step as ⟨a6, f6⟩
    step as ⟨a7, f7⟩
    step as ⟨a8, f8⟩
    have g9 : a7.val * a8.val = 3 * S.val * r.val + 3 * S.val := by rw [f7, f8, Nat.mul_succ]
    step as ⟨a9, f9⟩
    rw [f5] at f6
    step as ⟨s1, back, e1, l1, b1⟩
    have ls' : s.val.length = 2 * H.val := by scalar_tac
    have l1' : s1.val.length = 3 * S.val := by scalar_tac
    step with cut_run_spec L as ⟨s2, l2, h2⟩
    refine ⟨_, s2.val, rfl, by rw [b1, Slice.setSlice!_val, f6], l2.trans l1', fun i hi => ?_⟩
    rw [h2, es, e1]
    simp only [rd_slice, f1, f6, f4, f9, g4, g9, same]
    split_ifs <;> first | rfl | omega
  · intro it it' t e
    simp [lam.cut_loop.body, e]
  · have lo : seg φ x r.val (S.val * (3 * q)) H.val = seg φ x u.val (2 * H.val * q) H.val := sm_congr fun i hi => by
      rw [show S.val * (3 * q) + i = 3 * S.val * q + i by ring, h2 q (hk ▸ hq) i (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]
    have hi : seg φ x r.val (S.val * (3 * q + 1)) H.val = sm x H.val fun i => rd φ u.val (2 * H.val * q + (H.val + i)) := sm_congr fun i hi => by
      rw [show S.val * (3 * q + 1) + i = 3 * S.val * q + (S.val + i) by ring, h2 q (hk ▸ hq) _ (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [lo, hi, seg, two_mul H.val, sm_split]; rfl
    · rw [lo, hi, seg, seg, ← sm_add]
      refine sm_congr fun i hi => ?_
      rw [show S.val * (3 * q + 2) + i = 3 * S.val * q + (2 * S.val + i) by ring, h2 q (hk ▸ hq) _ (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left]
  · have e : S.val * t + i = 3 * S.val * (t / 3) + (S.val * (t % 3) + i) := by
      conv_lhs => rw [← Nat.div_add_mod t 3]
      ring
    have c : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rw [e]
    rcases c with c | c | c <;> rw [c, h2 _ (by omega) _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end

section
variable (L : Laws I φ)
include L
theorem spread_default : lam.Spread.Insts.CoreDefaultDefault.default I ⦃ r => Padded φ r ⦄ :=
  spec_bind L.zero fun _ hz => (spec_ok _).2 fun _ _ _ _ => rd_repeat _ hz _
theorem set_spec (x : R) (s : lam.Spread W) (a : Array W 256#usize) (h : Padded φ s) :
    lam.Spread.set I s a ⦃ r => IsSpread φ x r (ev φ x a) ⦄ := by
  unfold lam.Spread.set
  step with Laws.zero L as ⟨z, _⟩
  step with Laws.zero L as ⟨z', _⟩
  step as ⟨s0, e0⟩
  step with lend_array as ⟨s1, back1, e1, b1⟩
  have l1 : s1.val.length = 384 := by rw [e1, len_array]; rfl
  refine spec_bind (cut_spec L x _ _ s0 s1 (D := 256) (n := 1) rfl (by simp) (by simp) (by simp) (by simp [e0]) (by simp [l1]))
    fun s2 ⟨l2, h2, _⟩ => ?_
  step as ⟨s3, e3⟩
  have v3 : s3.val = s2.val := by rw [e3, Array.val_to_slice, b1 _ (l2.trans l1)]
  step with lend_array as ⟨s4, back4, e4, b4⟩
  have l4 : s4.val.length = 576 := by rw [e4, len_array]; rfl
  refine spec_bind (cut_spec L x _ _ s3 s4 (D := 128) (n := 3) rfl (by simp) (by simp) (by simp) (by rw [v3, l2, l1]) (by simp [l4]))
    fun s5 ⟨l5, h5, _⟩ => ?_
  step as ⟨s6, e6⟩
  have v6 : s6.val = s5.val := by rw [e6, Array.val_to_slice, b4 _ (l5.trans l4)]
  step as ⟨s7, back7, e7, l7, b7⟩
  have l7' : s7.val.length = 1080 := l7
  refine spec_bind (cut_spec L x _ _ s6 s7 (D := 64) (n := 9) rfl (by simp) (by simp) (by simp) (by rw [v6, l5, l4]) (by simp [l7']))
    fun s8 ⟨l8, h8, p8⟩ => (spec_ok _).2 ?_
  have read (j : ℕ) : rd φ (back7 s8).val j = if 8 ≤ j ∧ j < 1088 then rd φ s8.val (j - 8) else rd φ s.val j := by
    rw [b7, rd_setSlice _ _ _ _ (by rw [l8, l7', len_array]; rfl), l8, l7']
  rw [v3] at h5
  rw [v6] at h8
  refine ⟨fun t ht j hj => ?_, _, _, h2.congr (fun r hr => ?_) fun _ _ => rfl, h5, h8.congr (fun _ _ => rfl) fun t ht => ?_⟩
  · rw [read]
    split
    · obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      have := p8 t (by omega) (32 + j) (by simp) (by simp; omega)
      rw [show 40 * (t + 1) + j - 8 = (40#usize).val * t + (32 + j) by simp; omega, this, e7, rd_drop, ← h (t + 1) ht j hj]
      congr 1; simp; omega
    · exact h t ht j hj
  · obtain rfl : r = 0 := by omega
    simp [seg, ev, e0]
  · refine sm_congr fun i hi => ?_
    have : i < 32 := hi
    rw [read, if_pos (by omega)]
    congr 1; simp; omega
theorem of_spec (x : R) (a : Array W 256#usize) : lam.Spread.of I a ⦃ r => IsSpread φ x r (ev φ x a) ⦄ :=
  spec_bind (spread_default L) fun s h => set_spec L x s a h
theorem sum_default (x : R) : lam.Sum.Insts.CoreDefaultDefault.default I ⦃ r => sumOf φ x r = 0 ⦄ := by
  refine spec_bind L.zero fun z hz => (spec_ok _).2 ?_
  exact kar_zero fun _ => kar_zero fun _ => kar_zero fun t => rd_repeat _ (ev_zero (rd_repeat _ hz)) t

theorem add_eight_spec (x : R) (run : Array W 40#usize) (a b : Slice W) (q : Usize) (hq : q.val < 4) (la : a.val.length = 32) (lb : b.val.length = 48)
    (b0 : ∀ j < 8, rd φ b.val j = 0) (b1 : ∀ j < 8, rd φ b.val (40 + j) = 0) :
    lam.add_eight I run a b q ⦃ r => ev φ x r = ev φ x run + seg φ x a.val (8 * q.val) 8 * seg φ x b.val 8 32 ⦄ := by
  unfold lam.add_eight lam.add_eight_loop
  refine index_loop _ (fun k (r : Array W 40#usize) => ev φ x r = ev φ x run + seg φ x a.val (8 * q.val) k * seg φ x b.val 8 32)
    _ _ _ _ (by simp) (by simp [seg, sm]) ?_ ?_
  · intro j it it' t hj e ht
    have : j.val < 8 := hj
    simp only [lam.add_eight_loop.body, e, bind_tc_ok]
    step as ⟨j', ej⟩
    step as ⟨i1, e1⟩
    rw [ej, Nat.mod_eq_of_lt this] at e1
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with get_slice φ as ⟨u, hu⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s, es, ls⟩
    have ls' : 40 ≤ s.val.length := by scalar_tac
    step with add_times_spec L as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have win : sm x 40 (rd φ s.val) = x ^ j.val * seg φ x b.val 8 32 := by
      rw [seg, ← sm_window (d := 40) _ (by omega)]
      refine sm_congr fun i hi => ?_
      rw [es, rd_slice, if_pos (by omega)]
      split
      · congr 1; omega
      · by_cases c : i < j.val
        · exact b0 _ (by omega)
        · rw [← b1 (i4.val + i - 40) (by omega)]; congr 1; omega
    rw [ev_congr (N := 40#usize) hr, sm_add, sm_mul, show (40#usize).val = 40 from rfl, win, seg, seg, sm_succ j.val, hu, e3, e2, e1]
    change ev φ x t + _ = _
    rw [ht, seg, seg]; ring
  · intro it it' t e ht
    simp only [lam.add_eight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem add_short_spec (x : R) (sum : Array W 64#usize) (a b : Slice W) (la : 32 ≤ a.val.length) (lb : 48 ≤ b.val.length)
    (b0 : ∀ j < 8, rd φ b.val j = 0) (b1 : ∀ j < 8, rd φ b.val (40 + j) = 0) :
    lam.add_short I sum a b ⦃ r => ev φ x r = ev φ x sum + seg φ x a.val 0 32 * seg φ x b.val 8 32 ⦄ := by
  unfold lam.add_short lam.add_short_loop
  step as ⟨a1, ea, la1⟩
  step as ⟨c1, eb, lb1⟩
  have ra (j : ℕ) (hj : j < 32) : rd φ a1.val j = rd φ a.val j := by rw [ea, rd_slice, if_pos (by omega), Nat.zero_add]
  have rb (j : ℕ) (hj : j < 48) : rd φ c1.val j = rd φ b.val j := by rw [eb, rd_slice, if_pos (by omega), Nat.zero_add]
  refine index_loop _ (fun k (r : Array W 64#usize) => ev φ x r = ev φ x sum + seg φ x a1.val 0 (8 * k) * seg φ x c1.val 8 32)
    _ _ _ _ (by simp) (by simp [seg, sm]) ?_ ?_
  · intro q it it' t hq e ht
    have : q.val < 4 := hq
    simp only [lam.add_short_loop.body, e, bind_tc_ok]
    step with Laws.zero L as ⟨z, _⟩
    step with lend_array as ⟨s, back, e0, b0'⟩
    have ls : s.val.length = 40 := by rw [e0, len_array]; rfl
    step as ⟨i0, f0⟩
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨s1, e1, l1⟩
    have l1' : s1.val.length = 40 := by scalar_tac
    rw [copy_eq _ s s1 (by omega), bind_tc_ok]
    refine spec_bind (add_eight_spec L x _ a1 c1 q this la1 lb1 (fun j hj => by rw [rb _ (by omega), b0 j hj])
      fun j hj => by rw [rb _ (by omega), b1 j hj]) fun run h3 => ?_
    step as ⟨i3, f3⟩
    step as ⟨i4, f4⟩
    step as ⟨i5, f5⟩
    step with range_array_mut as ⟨s3, back3, l3, _, b3⟩
    step as ⟨s4, e4⟩
    have v4 : s4.val = run.val := by rw [e4, Array.val_to_slice]
    rw [copy_eq _ s3 s4 (by rw [v4, len_array]; scalar_tac), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have old : ev φ x (back s1) = seg φ x t.val i3.val 40 := by
      rw [ev, b0' _ l1', e1, Array.val_to_slice]
      exact sm_congr fun i hi => by rw [rd_slice, if_pos (by scalar_tac), f0, f3]
    rw [ev, b3, v4, sm_setSlice (by simp; omega) (by simp; omega), len_array]
    change ev φ x t + _ * (ev φ x run - seg φ x t.val i3.val 40) = _
    rw [h3, old, ht, Nat.mul_succ, f3]
    simp only [seg, sm_split, Nat.zero_add]; ring
  · intro it it' t e ht
    simp only [lam.add_short_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.trans ?_⟩
    congr 2
    · exact sm_congr fun i hi => ra _ (by scalar_tac)
    · exact sm_congr fun i hi => rb _ (by omega)
theorem sum_add_spec (s : lam.Sum W) (a b : lam.Spread W) {u v : R} (ha : IsSpread φ x a u) (hb : IsSpread φ x b v) :
    lam.Sum.add I s a b ⦃ r => sumOf φ x r = sumOf φ x s + u * v ⦄ := by
  unfold lam.Sum.add lam.Sum.add_loop
  refine spec_mono (put_loop' (ev φ x) (fun t : lam.Sum W × lam.Spread W × lam.Spread W => t.1.val) (fun r : lam.Sum W => r.val)
    (fun t => t.2.1 = a ∧ t.2.2 = b) _ 0 (fun t => rd (ev φ x) s.val t + seg φ x a.val (40 * t + 8) 32 * seg φ x b.val (40 * t + 8) 32)
    _ _ _ (by simp) (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun r ⟨_, h⟩ => ?_
  · rintro t it it' ⟨s', a', b'⟩ _ ht e ⟨rfl, rfl⟩ _ same
    have : t.val < 27 := ht
    simp only [lam.Sum.add_loop.body, e, bind_tc_ok]
    step as ⟨p, back, ep, eb⟩
    step as ⟨i0, f0⟩
    step as ⟨i1, f1⟩
    step as ⟨c, ec, lc⟩
    step as ⟨i2, f2⟩
    step as ⟨d, ed, ld⟩
    rw [Array.val_to_slice] at ec ed
    refine spec_bind (add_short_spec L x p c d (by scalar_tac) (by scalar_tac) (fun j hj => ?_) fun j hj => ?_) fun y hy => ?_
    · rw [ed, rd_drop, f2]; exact hb.1 _ (by omega) j hj
    · rw [ed, rd_drop, f2, ← hb.1 (t.val + 1) (by omega) j hj]; congr 1; omega
    refine (spec_ok _).2 ⟨_, y, rfl, by simp [eb], ?_, rfl, rfl⟩
    rw [hy, ← same _ (by omega), ep, rd_get (φ := ev φ x)]
    congr 2
    · exact sm_congr fun i _ => by rw [ec, rd_drop]; congr 1; omega
    · exact sm_congr fun i _ => by rw [ed, rd_drop]; congr 1; omega
  · rintro it it' ⟨s', a', b'⟩ e
    simp [lam.Sum.add_loop.body, e]
  · obtain ⟨-, a1, a2, ha1, ha2, ha3⟩ := ha
    obtain ⟨-, b1, b2, hb1, hb2, hb3⟩ := hb
    rw [sumOf, sumOf, ← kar_mul ha1 hb1 (r := 0) (by omega), ← kar_add]
    refine kar_congr (n := 1) (fun t ht => ?_) (by omega)
    rw [← kar_mul ha2 hb2 ht, ← kar_add]
    refine kar_congr (n := 3) (fun t ht => ?_) ht
    rw [← kar_mul ha3 hb3 ht, ← kar_add]
    refine kar_congr (n := 9) (fun t ht => ?_) ht
    rw [h, if_pos (by simp; omega)]; rfl
end

section
variable (L : Laws I φ)
include L
theorem join_run_spec (H : Usize) (u y : Slice W) (hu : u.val.length = 6 * H.val) (hy : y.val.length = 4 * H.val) :
    lam.join_run H I u y ⦃ r => r.val.length = y.val.length ∧ ∀ i < 4 * H.val, rd φ r.val i = rd φ u.val i +
      if H.val ≤ i ∧ i < H.val + 2 * H.val then rd φ u.val (4 * H.val + (i - H.val)) - rd φ u.val (i - H.val) - rd φ u.val (2 * H.val + (i - H.val))
      else 0 ⦄ := by
  unfold lam.join_run lam.join_run_loop
  have := u.property
  step as ⟨i, ei⟩
  step as ⟨s, es, ls⟩
  have ls' : s.val.length = 4 * H.val := by scalar_tac
  rw [copy_eq _ y s (by omega), bind_tc_ok]
  have rs (j : ℕ) (hj : j < 4 * H.val) : rd φ s.val j = rd φ u.val j := by rw [es, rd_slice, if_pos (by omega), Nat.zero_add]
  step as ⟨n, en⟩
  refine spec_mono (put_loop φ (·.val) _ H.val (fun i => rd φ u.val (H.val + i) + (rd φ u.val (4 * H.val + i) - rd φ u.val i -
    rd φ u.val (2 * H.val + i))) _ _ _ (by simp) (by omega) ?_ ?_) fun r h => ⟨by omega, fun j hj => ?_⟩
  · intro j it it' t _ hj e hl same
    simp only [lam.join_run_loop.body, e, bind_tc_ok]
    step as ⟨j1, f1⟩
    step with get_slice φ as ⟨p0, g0⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step with get_slice φ as ⟨p1, g1⟩
    step with get_slice φ as ⟨p2, g2⟩
    step with Laws.sub L as ⟨p3, g3⟩
    step as ⟨j4, f4⟩
    step as ⟨j5, f5⟩
    step with get_slice φ as ⟨p4, g4⟩
    step with Laws.sub L as ⟨p5, g5⟩
    step with Laws.add L as ⟨p6, g6⟩
    step as ⟨j6, f6⟩
    step as ⟨z, hz⟩
    exact ⟨_, p6, rfl, by simp [hz, f6], by rw [g6, g5, g4, g3, g2, g1, g0, f5, f4, f3, f2, f1, same _ (by omega), rs _ (by omega)]⟩
  · intro it it' t e
    simp [lam.join_run_loop.body, e]
  · rw [h.2, en]
    simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
    split
    · rw [show H.val + (j - H.val) = j by omega]
    · rw [rs j hj, add_zero]
theorem join_spec (x : R) (H : Usize) (u y : Slice W) {D E n : ℕ} (hD : D = 2 * H.val) (hE : E = 4 * H.val) (h0 : 0 < H.val) (hH : H.val ≤ 128)
    (hu : u.val.length = 6 * H.val * n) (hy : y.val.length = E * n) : lam.join H I u y ⦃ r => r.val.length = y.val.length ∧
      ∀ k < n, seg φ x r.val (E * k) E = kar x H.val (fun t => seg φ x u.val (D * t) D) k ⦄ := by
  unfold lam.join lam.join_loop
  subst hD hE
  have := u.property
  have := y.property
  step as ⟨d, ed⟩
  step as ⟨k, ek⟩
  have hk : k.val = n := by rw [ek, ed, Slice.len_val, Slice.length, hu, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_mono (block_loop φ _ (4 * H.val) (fun r i => rd φ u.val (6 * H.val * r + i) +
      if H.val ≤ i ∧ i < H.val + 2 * H.val then rd φ u.val (6 * H.val * r + (4 * H.val + (i - H.val))) - rd φ u.val (6 * H.val * r + (i - H.val)) -
        rd φ u.val (6 * H.val * r + (2 * H.val + (i - H.val))) else 0) _ _ (hk ▸ hy.ge) ?_ ?_)
    fun r ⟨h1, h2, _⟩ => ⟨h1, fun q hq => ?_⟩
  · intro r it it' t hr e hl room _
    have room' : 6 * H.val * r.val + 6 * H.val ≤ u.val.length := hu ▸ Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (hk ▸ hr))
    simp only [lam.join_loop.body, e, bind_tc_ok]
    step as ⟨a0, f0⟩
    have g1 : a0.val * r.val = 6 * H.val * r.val := by rw [f0]
    step as ⟨a1, f1⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    have g4 : a2.val * a3.val = 6 * H.val * r.val + 6 * H.val := by rw [f2, f3, Nat.mul_succ]
    step as ⟨a4, f4⟩
    rw [f0] at f1
    step as ⟨s, es, ls⟩
    step as ⟨a5, f5⟩
    have g6 : a5.val * r.val = 4 * H.val * r.val := by rw [f5]
    step as ⟨a6, f6⟩
    step as ⟨a7, f7⟩
    step as ⟨a8, f8⟩
    have g9 : a7.val * a8.val = 4 * H.val * r.val + 4 * H.val := by rw [f7, f8, Nat.mul_succ]
    step as ⟨a9, f9⟩
    rw [f5] at f6
    step as ⟨s1, back, e1, l1, b1⟩
    have ls' : s.val.length = 6 * H.val := by scalar_tac
    have l1' : s1.val.length = 4 * H.val := by scalar_tac
    step with join_run_spec L as ⟨s2, l2, h2⟩
    refine ⟨_, s2.val, rfl, by rw [b1, Slice.setSlice!_val, f6], l2.trans l1', fun i hi => ?_⟩
    rw [h2 i hi, es]
    simp only [rd_slice, f1, f4, g4]
    split_ifs <;> first | rfl | omega
  · intro it it' t e
    simp [lam.join_loop.body, e]
  · have e1 : 2 * H.val * (3 * q) = 6 * H.val * q := by ring
    have e2 : 2 * H.val * (3 * q + 1) = 6 * H.val * q + 2 * H.val := by ring
    have e3 : 2 * H.val * (3 * q + 2) = 6 * H.val * q + (2 * H.val + 2 * H.val) := by ring
    rw [seg, sm_congr (h2 q (hk ▸ hq)), sm_add, sm_window (fun i => rd φ u.val (6 * H.val * q + (4 * H.val + i)) - rd φ u.val (6 * H.val * q + i) -
      rd φ u.val (6 * H.val * q + (2 * H.val + i))) (by omega), sm_sub, sm_sub, show 4 * H.val = 2 * H.val + 2 * H.val by ring, sm_split]
    simp only [kar, seg, e1, e2, e3, Nat.add_assoc]
theorem wide_spec (x : R) (s : lam.Sum W) : lam.Sum.wide I s ⦃ r => ev φ x r = sumOf φ x s ⦄ := by
  unfold lam.Sum.wide
  step with Laws.zero L as ⟨z, _⟩
  step with Laws.zero L as ⟨z', _⟩
  step with Laws.zero L as ⟨z'', _⟩
  step as ⟨s0, e0⟩
  have lf : (s0.val.flatMap (·.val)).length = 64 * 27 := by rw [length_flat, e0, Array.val_to_slice, len_array]; rfl
  have big := usize_big
  rw [core.slice.SliceArray.as_flattened, dif_pos (by omega), bind_tc_ok]
  step with lend_array as ⟨s2, back2, e2, b2⟩
  have l2 : s2.val.length = 1152 := by rw [e2, len_array]; rfl
  refine spec_bind (join_spec L x _ _ s2 (D := 64) (E := 128) (n := 9) rfl rfl (by simp) (by simp) (by rw [Slice.from_val, lf]; rfl) l2)
    fun s3 ⟨l3, h3⟩ => ?_
  step as ⟨s4, e4⟩
  have v4 : s4.val = s3.val := by rw [e4, Array.val_to_slice, b2 _ (l3.trans l2)]
  step with lend_array as ⟨s5, back5, e5, b5⟩
  have l5 : s5.val.length = 768 := by rw [e5, len_array]; rfl
  refine spec_bind (join_spec L x _ s4 s5 (D := 128) (E := 256) (n := 3) rfl rfl (by simp) (by simp) (by rw [v4, l3, l2]; rfl) l5)
    fun s6 ⟨l6, h6⟩ => ?_
  step as ⟨s7, e7⟩
  have v7 : s7.val = s6.val := by rw [e7, Array.val_to_slice, b5 _ (l6.trans l5)]
  step with lend_array as ⟨s8, back8, e8, b8⟩
  have l8 : s8.val.length = 512 := by rw [e8, len_array]; rfl
  refine spec_bind (join_spec L x _ s7 s8 (D := 256) (E := 512) (n := 1) rfl rfl (by simp) (by simp) (by rw [v7, l6, l5]; rfl) l8)
    fun s9 ⟨l9, h9⟩ => (spec_ok _).2 ?_
  have top : ev φ x (back8 s9) = seg φ x s9.val (512 * 0) 512 := by simp [ev, seg, b8 _ (l9.trans l8)]
  rw [top, h9 0 (by omega), sumOf, v7]
  refine kar_congr (n := 1) (fun t ht => ?_) (by omega)
  rw [h6 t ht, v4]
  refine kar_congr (n := 3) (fun t ht => ?_) ht
  rw [h3 t ht]
  refine kar_congr (n := 9) (fun t _ => ?_) ht
  rw [rd_ev, Slice.from_val, e0, Array.val_to_slice]
  exact sm_congr fun i hi => rd_flat (N := 64#usize) _ t hi
theorem sum_reduce_spec (root : modulusK x = 0) (s : lam.Sum W) : lam.Sum.reduce I s ⦃ r => ev φ x r = sumOf φ x s ⦄ :=
  spec_bind (wide_spec L x s) fun a h => h ▸ reduce_spec L root a
theorem times_spec (root : modulusK x = 0) (a b : Array W 256#usize) : lam.times I a b ⦃ r => ev φ x r = ev φ x a * ev φ x b ⦄ :=
  spec_bind (sum_default L x) fun s h0 => spec_bind (of_spec L x a) fun u hu => spec_bind (of_spec L x b) fun v hv =>
    spec_bind (sum_add_spec L s u v hu hv) fun t ht => spec_mono (sum_reduce_spec L root t) fun _ h => by rw [h, ht, h0, zero_add]
theorem dot_spec (root : modulusK x = 0) (a b : Slice (Array W 256#usize)) (h : a.val.length ≤ b.val.length) :
    lam.dot I a b ⦃ r => ev φ x r = ∑ j ∈ range a.val.length, rd (ev φ x) a.val j * rd (ev φ x) b.val j ⦄ := by
  unfold lam.dot lam.dot_loop
  refine spec_bind (sum_default L x) fun s h0 => spec_bind (spread_default L) fun u hu => spec_bind (spread_default L) fun v hv => ?_
  refine spec_bind (index_loop _ (fun k (t : lam.Sum W × lam.Spread W × lam.Spread W) => Padded φ t.2.1 ∧ Padded φ t.2.2 ∧
    sumOf φ x t.1 = ∑ j ∈ range k, rd (ev φ x) a.val j * rd (ev φ x) b.val j)
    (fun t => sumOf φ x t = ∑ j ∈ range a.val.length, rd (ev φ x) a.val j * rd (ev φ x) b.val j) _ _ _ (by simp) ⟨hu, hv, by simpa using h0⟩ ?_ ?_)
    fun t ht => ht ▸ sum_reduce_spec L root t
  · rintro i it it' ⟨s, u, v⟩ hi e ⟨hu, hv, hs⟩
    have : i.val < a.val.length := by simpa using hi
    simp only [lam.dot_loop.body, e, bind_tc_ok]
    refine spec_bind (get_slice (ev φ x) a i this) fun p hp => spec_bind (set_spec L x u p hu) fun u' hu' =>
      spec_bind (get_slice (ev φ x) b i (by omega)) fun q hq => spec_bind (set_spec L x v q hv) fun v' hv' =>
      spec_bind (sum_add_spec L s u' v' hu' hv') fun s' hs' => (spec_ok _).2 ⟨_, rfl, hu'.1, hv'.1, ?_⟩
    rw [sum_range_succ, ← hs, hs', hp, hq]
  · rintro it it' ⟨s, u, v⟩ e ⟨-, -, hs⟩
    simp only [lam.dot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem wipes_spread : Wipes (zeroize.Zeroize.Blanket (lam.Spread.Insts.ZeroizeDefaultIsZeroes I)) :=
  let ⟨z, e, _⟩ := spec_imp_exists (spread_default L); wipes_blanket ⟨z, e⟩
theorem wipes_sum : Wipes (zeroize.Zeroize.Blanket (lam.Sum.Insts.ZeroizeDefaultIsZeroes I)) :=
  let ⟨z, e, _⟩ := spec_imp_exists (sum_default L 0); wipes_blanket ⟨z, e⟩
end

end Refine.SeedEngine.Polys
