import Refine.SeedEngine.Proof.CheckBits.Lanes
/-! # The groups at one place of all blocks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

/-- A write of n items from place a on. -/
theorem get_slice {T : Type} [Inhabited T] (l l' : List T) (a n j : ℕ) (h : l'.length = n) (h' : a + n ≤ l.length) :
    (l.setSlice! a l')[j]! = if a ≤ j ∧ j < a + n then l'[j - a]! else l[j]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases c : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
theorem block_lt {M m n c : ℕ} (hm : m < n) (hc : c < M) : M * m + c < M * n := by
  have : M * (m + 1) ≤ M * n := Nat.mul_le_mul_left _ hm
  rw [mul_add, mul_one] at this; omega
theorem pt_congr {m : ℕ} {a b : List k.K} {s t : ℕ} (h : ∀ c < m, a[s + c]! = b[t + c]!) (l : ℕ) : pt m a s l = pt m b t l :=
  sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
theorem pt_zero {m : ℕ} {a : List k.K} {s : ℕ} (h : ∀ c < m, a[s + c]! = k.K.ZERO) (l : ℕ) : pt m a s l = 0 :=
  sum_eq_zero fun c hc => by rw [h c (mem_range.1 hc), B_zero, zero_mul]
theorem fillK (s : Slice k.K) (v : k.K) : core.slice.Slice.fill k.K.Insts.CoreCloneClone s v ⦃ r =>
    r.val.length = s.val.length ∧ ∀ j < s.val.length, r.val[j]! = v ⦄ := by
  refine spec_mono (core.slice.Slice.fill.spec k.K.Insts.CoreCloneClone s v ((spec_ok _).2 rfl)) fun r h => ⟨h.1, fun j hj => ?_⟩
  rw [h.2, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]

/-- The first n blocks are written, and the places after them are kept. -/
def Wrote (M : ℕ) (g : check.Groups k.K) (x : Mem) (i n : ℕ) (w a b w' a' b' : Slice k.K) : Prop :=
  (w'.val.length = w.val.length ∧ a'.val.length = a.val.length ∧ b'.val.length = b.val.length) ∧
  (∀ j, M * n ≤ j → w'.val[j]! = w.val[j]! ∧ a'.val[j]! = a.val[j]! ∧ b'.val[j]! = b.val[j]!) ∧
  ∀ m < n, (∀ c < M, elK w'.val[M * m + c]! = wAt g m i) ∧
    ∀ l < 256, pt M a'.val (M * m) l = lAt g x m i l ∧ pt M b'.val (M * m) l = rAt g x m i l

theorem Wrote.next {M m i : ℕ} {g : check.Groups k.K} {w a b w1 a1 b1 w2 a2 b2 : Slice k.K} {u p o : List k.K}
    (I : Wrote M g x i m w a b w1 a1 b1) (hm : m < 8) (hw : 8 * M ≤ w.val.length) (ha : 8 * M ≤ a.val.length) (hb : 8 * M ≤ b.val.length)
    (lu : u.length = M) (lp : p.length = M) (lo : o.length = M) (e1 : w2.val = w1.val.setSlice! (M * m) u)
    (e2 : a2.val = a1.val.setSlice! (M * m) p) (e3 : b2.val = b1.val.setSlice! (M * m) o) (hu : ∀ c < M, elK u[c]! = wAt g m i)
    (hp : ∀ l < 256, pt M p 0 l = lAt g x m i l) (ho : ∀ l < 256, pt M o 0 l = rAt g x m i l) :
    Wrote M g x i (m + 1) w a b w2 a2 b2 := by
  obtain ⟨⟨l1, l2, l3⟩, kept, done⟩ := I
  have q1 : M * (m + 1) = M * m + M := by ring
  have q2 : M * (m + 1) ≤ M * 8 := Nat.mul_le_mul_left _ (by omega)
  have gw := fun j => get_slice w1.val u (M * m) M j lu (by omega)
  have ga := fun j => get_slice a1.val p (M * m) M j lp (by omega)
  have gb := fun j => get_slice b1.val o (M * m) M j lo (by omega)
  rw [Wrote, e1, e2, e3, List.length_setSlice!, List.length_setSlice!, List.length_setSlice!]
  refine ⟨⟨l1, l2, l3⟩, fun j hj => ?_, fun n hn => ?_⟩
  · rw [gw, ga, gb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact kept j (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · have := fun c => block_lt (M := M) (c := c) hn
      refine ⟨fun c hc => ?_, fun l hl => ⟨(pt_congr (fun c hc => ?_) l).trans ((done n hn).2 l hl).1,
        (pt_congr (fun c hc => ?_) l).trans ((done n hn).2 l hl).2⟩⟩
      · rw [gw, if_neg (by have := this c hc; omega), (done n hn).1 c hc]
      · rw [ga, if_neg (by have := this c hc; omega)]
      · rw [gb, if_neg (by have := this c hc; omega)]
    · refine ⟨fun c hc => ?_, fun l hl => ⟨(pt_congr (fun c hc => ?_) l).trans (hp l hl), (pt_congr (fun c hc => ?_) l).trans (ho l hl)⟩⟩
      · rw [gw, if_pos (by omega), Nat.add_sub_cancel_left, hu c hc]
      · rw [ga, if_pos (by omega), Nat.add_sub_cancel_left, zero_add]
      · rw [gb, if_pos (by omega), Nat.add_sub_cancel_left, zero_add]

theorem column_blocks (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (i here : Usize) (h8 : here.val ≤ 8)
    (hh : ∀ m < here.val, i.val < g.size.val ∧ m * g.size.val + i.val < g.entries.val.length) (w a b : Slice k.K)
    (hw : 8 * M.val ≤ w.val.length) (ha : 8 * M.val ≤ a.val.length) (hb : 8 * M.val ≤ b.val.length) :
    check.bits.column_loop M ⟨0#usize, here⟩ s g.entries g.weights g.size i w a b
      ⦃ w' a' b' => Wrote M.val g x i.val here.val w a b w' a' b' ⦄ := by
  have hd := hP.deg_bounds
  have hm := umax W
  have hl := hg.size.2.2
  unfold check.bits.column_loop
  refine index_loop _ (fun n r => Wrote M.val g x i.val n w a b r.1 r.2.1 r.2.2) _ _ _ _ (by simp)
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun m h => absurd h (by simp)⟩ ?_ ?_
  · rintro m it it' ⟨w1, a1, b1⟩ hm8 e I
    dsimp only at I
    obtain ⟨l1, l2, l3⟩ := I.1
    obtain ⟨hi, he⟩ := hh _ hm8
    have e1 : M.val * (m.val + 1) = M.val * m.val + M.val := by ring
    have e2 : M.val * (m.val + 1) ≤ M.val * 8 := Nat.mul_le_mul_left _ (by omega)
    simp only [check.bits.column_loop.body, e, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨en, hen⟩
    have mem : en ∈ g.entries.val := hen ▸ List.getElem_mem _
    have ent : entryAt g m.val i.val = some en := by
      rw [entryAt, if_pos hi, hen, ← h2, ← h3, List.getElem?_eq_getElem]
    obtain ⟨left, right, wt⟩ := hg.entries en mem
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [h5] at h6
    step as ⟨u, back, _, lu, hb0⟩
    have lu : u.val.length = M.val := by have : u.val.length = i6.val - i4.val := lu; omega
    step as ⟨k1, hk⟩
    step with fillK as ⟨u1, lu1, hu1⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8'⟩
    step as ⟨i9, h9⟩
    rw [h8'] at h9
    step as ⟨v, back1, _, lv, hb1⟩
    have lv : v.val.length = M.val := by have : v.val.length = i9.val - i7.val := lv; omega
    step with planes_spec W hP hs M hM en.left en.group left as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ v p' (by simp [hp', lv]) as ⟨v1, hv1⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    rw [h11] at h12
    step as ⟨y, back2, _, ly, hb2⟩
    have ly : y.val.length = M.val := by have : y.val.length = i12.val - i10.val := ly; omega
    step with planes_spec W hP hs M hM en.right en.group right as ⟨o, ho⟩
    step as ⟨o', ho'⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ y o' (by simp [ho', ly]) as ⟨y1, hy1⟩
    refine ⟨_, rfl, I.next (u := u1.val) (p := p.val) (o := o.val) (by omega) hw ha hb (lu1.trans lu) p.property o.property
      (by rw [hb0, Slice.setSlice!_val, h4]) (by rw [hb1, Slice.setSlice!_val, h7, hv1, hp', Array.val_to_slice])
      (by rw [hb2, Slice.setSlice!_val, h10, hy1, ho', Array.val_to_slice]) (fun c hc => ?_) (fun l hl => ?_) fun l hl => ?_⟩
    · rw [hu1 _ (by omega), wAt, ent, hk, Option.elim_some, getElem!_pos g.weights.val _ wt]
    · rw [hp l hl, lAt, ent, Option.elim_some]
    · rw [ho l hl, rAt, ent, Option.elim_some]
  · rintro it it' ⟨w1, a1, b1⟩ e I
    simp only [check.bits.column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- The number of blocks that have an entry at place i. -/
theorem here_spec {g : check.Groups k.K} (hg : Fine P x g) (i : Usize) :
    (if i < g.size then do
      let i2 ← alloc.vec.Vec.len g.entries - i
      core.num.Usize.div_ceil i2 g.size else ok 0#usize) ⦃ here => here.val ≤ 8 ∧
        (∀ m < here.val, i.val < g.size.val ∧ m * g.size.val + i.val < g.entries.val.length) ∧
        ∀ m, here.val ≤ m → entryAt g m i.val = none ⦄ := by
  obtain ⟨hs, h0, -⟩ := hg.size
  split
  · rename_i c
    have c : i.val < g.size.val := c
    step as ⟨n, hn⟩
    have hn : n.val = g.entries.val.length - i.val := by simpa using hn
    step as ⟨here, hh⟩
    have key : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length := fun m => by
      rw [hh, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul]; omega
    refine ⟨?_, fun m hm => ⟨c, (key m).1 hm⟩, fun m hm => ?_⟩
    · by_contra q
      have := (key 8).1 (by omega)
      omega
    · rw [entryAt, if_pos c, List.getElem?_eq_none (by have := (key m).2; omega)]
  · rename_i c
    have c : ¬ i.val < g.size.val := c
    exact (spec_ok _).2 ⟨by simp, by simp, fun m _ => if_neg c⟩
theorem Wrote.close {M n i : ℕ} {g : check.Groups k.K} {f w a b w1 a1 b1 w2 w3 a2 b2 : Slice k.K} {u p o z : List k.K}
    (I : Wrote M g x i n w a b w1 a1 b1) (h8 : n ≤ 8) (hn : ∀ m, n ≤ m → entryAt g m i = none) (hw : 8 * M ≤ w.val.length)
    (ha : 8 * M ≤ a.val.length) (hb : 8 * M ≤ b.val.length) (hf : 8 * M ≤ f.val.length) (lu : u.length = 8 * M - M * n)
    (lp : p.length = 8 * M - M * n) (lo : o.length = 8 * M - M * n) (e1 : w2.val = w1.val.setSlice! (M * n) u)
    (e2 : a2.val = a1.val.setSlice! (M * n) p) (e3 : b2.val = b1.val.setSlice! (M * n) o) (hu : ∀ j < 8 * M - M * n, u[j]! = k.K.ZERO)
    (hp : ∀ j < 8 * M - M * n, p[j]! = k.K.ZERO) (ho : ∀ j < 8 * M - M * n, o[j]! = k.K.ZERO) (e4 : w3.val = w2.val.setSlice! 0 z)
    (hz : elsK z = List.zipWith (· * ·) (elsK (List.slice 0 (8 * M) w2.val)) (elsK (List.slice 0 (8 * M) f.val))) :
    (w3.val.length = w.val.length ∧ a2.val.length = a.val.length ∧ b2.val.length = b.val.length) ∧
    (∀ j, 8 * M ≤ j → w3.val[j]! = w.val[j]! ∧ a2.val[j]! = a.val[j]! ∧ b2.val[j]! = b.val[j]!) ∧
    ∀ m < 8, (∀ c < M, elK w3.val[M * m + c]! = wAt g m i * elK f.val[M * m + c]!) ∧
      ∀ l < 256, pt M a2.val (M * m) l = lAt g x m i l ∧ pt M b2.val (M * m) l = rAt g x m i l := by
  obtain ⟨⟨l1, l2, l3⟩, kept, done⟩ := I
  have q : M * n ≤ M * 8 := Nat.mul_le_mul_left _ h8
  have gw := fun j => get_slice w1.val u (M * n) _ j lu (by omega)
  have ga := fun j => get_slice a1.val p (M * n) _ j lp (by omega)
  have gb := fun j => get_slice b1.val o (M * n) _ j lo (by omega)
  have lw : w2.val.length = w.val.length := by rw [e1, List.length_setSlice!, l1]
  have s1 : (List.slice 0 (8 * M) w2.val).length = 8 * M := by simp [List.slice]; omega
  have s2 : (List.slice 0 (8 * M) f.val).length = 8 * M := by simp [List.slice]; omega
  have lz : z.length = 8 * M := by
    have := congrArg List.length hz
    rwa [Gaps.elsK_length, List.length_zipWith, Gaps.elsK_length, Gaps.elsK_length, s1, s2, min_self] at this
  have gz := fun j => get_slice w2.val z 0 _ j lz (by omega)
  rw [e4, e2, e3, List.length_setSlice!, List.length_setSlice!, List.length_setSlice!]
  refine ⟨⟨lw, l2, l3⟩, fun j hj => ?_, fun m hm => ?_⟩
  · rw [gz, if_neg (by omega), e1, gw, ga, gb, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact kept j (by omega)
  · have lt := fun c => block_lt (M := M) (c := c) hm
    have times : ∀ c < M, elK (w2.val.setSlice! 0 z)[M * m + c]! = elK w2.val[M * m + c]! * elK f.val[M * m + c]! := fun c hc => by
      have := lt c hc
      rw [gz, if_pos (by omega), Nat.sub_zero, ← Gaps.elsK_getD _ (by omega), hz, Gaps.zip_getD _ _ _ (by omega) (by omega),
        List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), zero_add]
    by_cases c0 : m < n
    · have := fun c => block_lt (M := M) (c := c) c0
      refine ⟨fun c hc => ?_, fun l hl => ⟨(pt_congr (fun c hc => ?_) l).trans ((done m c0).2 l hl).1,
        (pt_congr (fun c hc => ?_) l).trans ((done m c0).2 l hl).2⟩⟩
      · rw [times c hc, e1, gw, if_neg (by have := this c hc; omega), (done m c0).1 c hc]
      · rw [ga, if_neg (by have := this c hc; omega)]
      · rw [gb, if_neg (by have := this c hc; omega)]
    · have : M * n ≤ M * m := Nat.mul_le_mul_left _ (by omega)
      simp only [wAt, lAt, rAt, hn m (by omega), Option.elim_none]
      refine ⟨fun c hc => ?_, fun l hl => ⟨pt_zero (fun c hc => ?_) l, pt_zero (fun c hc => ?_) l⟩⟩ <;> have := lt c hc
      · rw [times c hc, e1, gw, if_pos (by omega), hu _ (by omega), elK_zero]
      · rw [ga, if_pos (by omega), hp _ (by omega)]
      · rw [gb, if_pos (by omega), ho _ (by omega)]

theorem column_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (i : Usize) (f w a b : Slice k.K) (hf : 8 * M.val ≤ f.val.length) (hw : 8 * M.val ≤ w.val.length)
    (ha : 8 * M.val ≤ a.val.length) (hb : 8 * M.val ≤ b.val.length) :
    check.bits.column M s g i f w a b ⦃ w' a' b' =>
      (w'.val.length = w.val.length ∧ a'.val.length = a.val.length ∧ b'.val.length = b.val.length) ∧
      (∀ j, 8 * M.val ≤ j → w'.val[j]! = w.val[j]! ∧ a'.val[j]! = a.val[j]! ∧ b'.val[j]! = b.val[j]!) ∧
      ∀ m < 8, (∀ c < M.val, elK w'.val[M.val * m + c]! = wAt g m i.val * elK f.val[M.val * m + c]!) ∧
        ∀ l < 256, pt M.val a'.val (M.val * m) l = lAt g x m i.val l ∧ pt M.val b'.val (M.val * m) l = rAt g x m i.val l ⦄ := by
  have hd := hP.deg_bounds
  have hm := umax W
  unfold check.bits.column
  refine spec_bind (here_spec hg i) ?_
  rintro here ⟨h8, hh, hn⟩
  refine spec_bind (column_blocks W hP hs M hM g hg i here h8 hh w a b hw ha hb) ?_
  rintro ⟨w1, a1, b1⟩ I
  obtain ⟨l1, l2, l3⟩ := I.1
  have q : M.val * here.val ≤ M.val * 8 := Nat.mul_le_mul_left _ h8
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨u, back, _, lu, hb0⟩
  step with fillK as ⟨u1, lu1, hu1⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨v, back1, _, lv, hb1⟩
  step with fillK as ⟨v1, lv1, hv1⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨y, back2, _, ly, hb2⟩
  step with fillK as ⟨y1, ly1, hy1⟩
  have lu : u.val.length = i2.val - i1.val := lu
  have lv : v.val.length = i4.val - i3.val := lv
  have ly : y.val.length = i6.val - i5.val := ly
  step as ⟨i7, h7⟩
  have lw : (back u1).val.length = w.val.length := by rw [hb0, Slice.setSlice!_val, List.length_setSlice!, l1]
  step as ⟨z, back3, hz, lz, hb3⟩
  step as ⟨i8, h8'⟩
  step as ⟨t, ht, lt⟩
  have lz : z.val.length = i7.val := lz
  have lt : t.val.length = i8.val := lt
  step with times_each_spec z t (by omega) as ⟨z1, hz1⟩
  have fin := Wrote.close (w2 := back u1) (w3 := back3 z1) (a2 := back1 v1) (b2 := back2 y1) (u := u1.val) (p := v1.val) (o := y1.val) I h8 hn
    hw ha hb hf (by omega) (by omega) (by omega) (by rw [hb0, Slice.setSlice!_val, h1])
    (by rw [hb1, Slice.setSlice!_val, h3]) (by rw [hb2, Slice.setSlice!_val, h5]) (fun j hj => hu1 j (by omega))
    (fun j hj => hv1 j (by omega)) (fun j hj => hy1 j (by omega)) (hb3 z1) (by rw [hz1, hz, ht, h7, h8'])
  exact ⟨fin.1.1, fin.1.2.1, fin.1.2.2, fin.2⟩

end Refine.SeedEngine.Batch.Proof.Bits
