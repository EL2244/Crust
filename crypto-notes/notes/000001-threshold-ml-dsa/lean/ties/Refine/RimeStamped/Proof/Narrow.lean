import Refine.RimeStamped.Proof.NarrowGram
import Refine.RimeStamped.Proof.NarrowRoots
/-! # narrow.rs: the test Narrow -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Common hiding fixed
namespace Narrow
abbrev Folded := Array (Array I16 64#usize) 4#usize
def at16 {n : Usize} (x : Array I16 n) (p : ℕ) : ℤ := (x.val[p]!).val
/-- The places below c hold u at the first two quarters and v at the last two. -/
def Places (w : Folded) (c : ℕ) (u v : ℕ → ℤ) : Prop := ∀ p < c, at16 w.val[p % 2]! (p / 2) = u p ∧ at16 w.val[2 + p % 2]! (p / 2) = v p
/-- A borrow of quarter a gives the quarter and the way to write it back. put_spec writes to its entry b. -/
theorem quarter (w : Folded) (a : Usize) (ha : a.val < 4) : w.index_mut_usize a ⦃ z => z.1 = w.val[a.val]! ∧ z.2 = w.set a ⦄ :=
  spec_mono (Array.index_mut_usize_spec w a (by simpa using ha)) fun ⟨_, _⟩ ⟨h, h'⟩ => ⟨h.trans (getElem!_pos ..).symm, h'⟩
theorem put_spec {w : Folded} {a : Usize} {q : Array I16 64#usize} {back : Array I16 64#usize → Folded} (ha : a.val < 4)
    (h : q = w.val[a.val]! ∧ back = w.set a) (b : Usize) (x : I16) (hb : b.val < 64) : q.update b x ⦃ q' =>
      ∀ a' b', at16 (back q').val[a']! b' = if a' = a.val ∧ b' = b.val then x.val else at16 w.val[a']! b' ⦄ := by
  refine spec_mono (Array.update_spec q b x (by simpa using hb)) fun q' hq' a' b' => ?_
  rw [h.2, hq', at16, Array.set_val_eq, get_set _ _ _ _ (by simpa using ha)]
  split
  · rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hb), h.1, ‹a' = a.val›]
    split <;> simp only [*, at16, and_self, and_false, if_true, if_false]
  · simp only [*, at16, false_and, if_false]
theorem Places.step {w w' w'' : Folded} {c : ℕ} {u v : ℕ → ℤ} (h : Places w c u v) {x y : ℤ} (hx : x = u c) (hy : y = v c)
    (e : ∀ a b, at16 w'.val[a]! b = if a = c % 2 ∧ b = c / 2 then x else at16 w.val[a]! b)
    (e' : ∀ a b, at16 w''.val[a]! b = if a = 2 + c % 2 ∧ b = c / 2 then y else at16 w'.val[a]! b) : Places w'' (c + 1) u v := fun p hp => by
  by_cases q : p = c
  · rw [q, e', if_neg (by omega), e, if_pos ⟨rfl, rfl⟩, e', if_pos ⟨rfl, rfl⟩]; exact ⟨hx, hy⟩
  · rw [e', if_neg (by omega), e, if_neg (by omega), e', if_neg (by omega), e, if_neg (by omega)]; exact h p (by omega)
theorem fold_spec (x : Array I16 256#usize) (hx : ∀ p, |at16 x p| ≤ 4) : narrow.fold x ⦃ f => Places f 128 (lo (at16 x)) (hi (at16 x)) ⦄ := by
  unfold narrow.fold narrow.fold_loop
  refine spec_bind (array_index x _ (by decide)) fun a ha => spec_bind (array_index x _ (by decide)) fun b hb =>
    spec_bind (quarter _ 0#usize (by decide)) fun ⟨y, backy⟩ hy => spec_bind (put_spec (by decide) hy 0#usize a (by decide)) fun y' e =>
    spec_bind (quarter _ 2#usize (by decide)) fun ⟨z, backz⟩ hz => spec_bind (put_spec (by decide) hz 0#usize b (by decide)) fun z' e' => ?_
  refine index_loop _ (fun c (f : Folded) => 1 ≤ c ∧ Places f c (lo (at16 x)) (hi (at16 x))) _ _ _ _ (by decide)
    ⟨le_rfl, Places.step (c := 0) (fun _ h => by omega) (congrArg IScalar.val ha) (congrArg IScalar.val hb) e e'⟩ ?_ ?_
  · rintro p it it' f hp en ⟨h1, h⟩
    unfold narrow.fold_loop.body
    dsimp only [nextOf] at en ⊢; rw [en]; simp only [bind_tc_ok]
    have hp : p.val < 128 := hp
    have u := abs_le.1 (hx p.val); have v := abs_le.1 (hx (256 - p.val))
    unfold at16 at u v
    refine spec_bind (array_index x _ (by scalar_tac)) fun a ha => spec_bind (Usize.sub_spec (by scalar_tac)) fun j hj =>
      spec_bind (array_index x _ (by scalar_tac)) fun b hb => ?_
    have hj : j.val = 256 - p.val := by scalar_tac
    rw [hj] at hb; rw [← ha] at u; rw [← hb] at v
    refine spec_bind (I16.sub_spec (by scalar_tac) (by scalar_tac)) fun d hd => spec_bind (Usize.rem_spec _ (by decide)) fun r hr =>
      spec_bind (Usize.div_spec _ (by decide)) fun q hq => ?_
    refine spec_bind (quarter f r (by scalar_tac)) fun ⟨y, backy⟩ hy => spec_bind (put_spec (by scalar_tac) hy q d (by scalar_tac)) fun y' e => ?_
    refine spec_bind (array_index x _ (by scalar_tac)) fun a' ha' => spec_bind (Usize.sub_spec (by scalar_tac)) fun j' hj' =>
      spec_bind (array_index x _ (by scalar_tac)) fun b' hb' => ?_
    have hj' : j'.val = 256 - p.val := by scalar_tac
    rw [hj', ← hb] at hb'; rw [← ha] at ha'
    refine spec_bind (I16.add_spec (by scalar_tac) (by scalar_tac)) fun s hs => spec_bind (Usize.rem_spec _ (by decide)) fun r' hr' =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun t ht => spec_bind (Usize.div_spec _ (by decide)) fun q' hq' => ?_
    refine spec_bind (quarter _ t (by scalar_tac)) fun ⟨z, backz⟩ hz => spec_bind (put_spec (by scalar_tac) hz q' s (by scalar_tac)) fun z' e' =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    refine h.step (x := d.val) (y := s.val) ?_ ?_ (by simpa [hr, hq] using e) (by simpa [ht, hr', hq'] using e')
    · rw [lo, if_neg (by omega), hd, ha, hb]; rfl
    · rw [hi, if_neg (by omega), hs, ha', hb', ha, hb]; rfl
  · rintro it it' f en ⟨-, h⟩
    unfold narrow.fold_loop.body
    dsimp only [nextOf] at en ⊢; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cos_at (i : Usize) {e : ℕ} (h : i.val = e % 512) : narrow.COSINES.index_usize i ⦃ x => x.val = tab e ⦄ :=
  spec_mono (array_index _ _ (by simp; omega)) fun x hx => by rw [hx, h, tab]
theorem waves_spec (s : Usize) (hs : s.val < 64) : narrow.waves s ⦃ w => Places w 128 (wc (2 * s.val + 1)) (ws (2 * s.val + 1)) ⦄ := by
  unfold narrow.waves narrow.waves_loop
  have := usize_big
  refine spec_bind (index_loop _ (fun c (w : Folded) => Places w c (wc (2 * s.val + 1)) fun p => tab (p * (2 * s.val + 1) + 384))
    (fun w => Places w 128 (wc (2 * s.val + 1)) fun p => tab (p * (2 * s.val + 1) + 384)) _ _ _ (by decide) (fun _ h => by simp at h) ?_ ?_) fun w h => ?_
  · rintro p it it' f hp en h
    unfold narrow.waves_loop.body
    dsimp only [nextOf] at en ⊢; rw [en]; simp only [bind_tc_ok]
    have hp : p.val < 128 := hp
    have : p.val * (2 * s.val + 1) ≤ 128 * 128 := Nat.mul_le_mul (by omega) (by omega)
    have odd {β : Type} {g : Usize → Result β} {post : β → Prop} (h : ∀ x : Usize, x.val = p.val * (2 * s.val + 1) → g x ⦃ post ⦄) :
        (do let i ← 2#usize * s; let j ← i + 1#usize; let x ← p * j; g x) ⦃ post ⦄ :=
      spec_bind (Usize.mul_spec (by scalar_tac)) fun i hi => spec_bind (Usize.add_spec (by scalar_tac)) fun j hj =>
        have hj : j.val = 2 * s.val + 1 := by scalar_tac
        spec_bind (Usize.mul_spec (by rw [hj]; scalar_tac)) fun x hx => h x (by rw [hx, hj])
    refine odd fun x hx => spec_bind (Usize.rem_spec _ (by decide)) fun i hi => spec_bind (cos_at i (e := x.val) hi) fun u hu =>
      spec_bind (Usize.rem_spec _ (by decide)) fun r hr => spec_bind (Usize.div_spec _ (by decide)) fun q hq => ?_
    refine spec_bind (quarter f r (by scalar_tac)) fun ⟨c, backc⟩ hc => spec_bind (put_spec (by scalar_tac) hc q u (by scalar_tac)) fun c' e =>
      odd fun x' hx' => spec_bind (Usize.add_spec (by scalar_tac)) fun y hy => ?_
    refine spec_bind (Usize.rem_spec _ (by decide)) fun i' hi' => spec_bind (cos_at i' (e := p.val * (2 * s.val + 1) + 384) (by scalar_tac)) fun v hv => ?_
    refine spec_bind (Usize.rem_spec _ (by decide)) fun r' hr' => spec_bind (Usize.add_spec (by scalar_tac)) fun t ht =>
      spec_bind (Usize.div_spec _ (by decide)) fun q' hq' => ?_
    refine spec_bind (quarter _ t (by scalar_tac)) fun ⟨z, backz⟩ hz => spec_bind (put_spec (by scalar_tac) hz q' v (by scalar_tac)) fun z' e' =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    exact h.step (x := u.val) (y := v.val) (hu.trans (by rw [hx]; rfl)) hv (by simpa [hr, hq] using e) (by simpa [ht, hr', hq'] using e')
  · rintro it it' f en h
    unfold narrow.waves_loop.body
    dsimp only [nextOf] at en ⊢; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · refine spec_bind (Usize.mul_spec (by scalar_tac)) fun i hi => spec_bind (Usize.add_spec (by scalar_tac)) fun j hj =>
      spec_bind (Usize.mul_spec (by scalar_tac)) fun x hx => spec_bind (Usize.add_spec (by scalar_tac)) fun y hy =>
      spec_bind (Usize.rem_spec _ (by decide)) fun z hz => spec_bind (cos_at z (e := 128 * (2 * s.val + 1) + 384) (by scalar_tac)) fun v hv => ?_
    refine spec_bind (quarter w 2#usize (by decide)) fun ⟨c, backc⟩ hc => spec_bind (put_spec (by decide) hc 0#usize v (by decide)) fun c' e =>
      (spec_ok _).2 fun p hp => ?_
    replace e : ∀ a b, at16 (backc c').val[a]! b = if a = 2 ∧ b = 0 then v.val else at16 w.val[a]! b := e
    rw [e, e, if_neg (by omega), ws]
    refine ⟨(h p hp).1, ?_⟩
    by_cases q : p = 0
    · rw [if_pos (by omega), if_pos q]; exact hv
    · rw [if_neg (by omega), if_neg q]; exact (h p hp).2
theorem part_spec (x w : Array I16 64#usize) (hx : ∀ b < 64, |at16 x b| ≤ 8) (hw : ∀ b < 64, |at16 w b| ≤ 2 ^ 14) :
    narrow.part x w ⦃ r => r.val = ∑ b ∈ range 64, at16 x b * at16 w b ∧ |r.val| ≤ 2 ^ 23 ⦄ := by
  unfold narrow.part narrow.part_loop
  refine index_loop _ (fun c (r : I32) => r.val = ∑ j ∈ range c, at16 x j * at16 w j ∧ |r.val| ≤ c * 2 ^ 17) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    unfold narrow.part_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok, lift]
    have hi : i.val < 64 := hi
    refine spec_bind (array_index x i hi) fun a ha => spec_bind (array_index w i hi) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have cast (z : I16) : (IScalar.cast .I32 z).val = z.val := by scalar_tac
    have p := abs_mul_le (hx i.val hi) (hw i.val hi)
    have e : (core.num.I32.wrapping_add r (core.num.I32.wrapping_mul (IScalar.cast .I32 a) (IScalar.cast .I32 b))).val =
        r.val + at16 x i.val * at16 w i.val := by
      rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, cast, cast, ha, hb]
      change (r.val + (at16 x i.val * at16 w i.val).bmod (2 ^ 32)).bmod (2 ^ 32) = _
      generalize at16 x i.val * at16 w i.val = z at p
      rw [abs_le] at p h2
      rw [Int.bmod_eq_of_le (n := z) (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
    rw [e, sum_range_succ, ← h1]
    rw [abs_le] at *
    push_cast
    exact ⟨rfl, by omega, by omega⟩
  · rintro it it' r e ⟨h1, h2⟩
    unfold narrow.part_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
/-- A loop that appends one value for each entry of a list. -/
theorem push_each {T : Type} [Inhabited T] (n : Usize) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (s : alloc.vec.Vec T) (hs : s.val = [])
    (e : ∀ (i : Usize) it it' (s : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → ∀ post, (∀ x, P i.val x →
      (do let s' ← s.push x; ok (cont (it', s'))) ⦃ post ⦄) → body (it, s) ⦃ post ⦄)
    (e' : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun i x => x.val.length = i ∧ ∀ j < i, P j x.val[j]!) _ _ _ _ (by simp) (by simp [hs]) ?_ ?_
  · rintro i it it' s hi en ⟨h1, h2⟩
    refine e i it it' s hi en _ fun x hx => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' es => (spec_ok _).2
      ⟨_, rfl, by simp [es, h1], fun j hj => ?_⟩
    by_cases c : j = i.val
    · simpa [es, c, ← h1] using hx
    · simpa [es, List.getElem?_append_left (show j < s.val.length by omega)] using h2 j (by omega)
  · rintro it it' s en h
    rw [e' it it' s en]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
variable (u : Slice (Array I16 256#usize)) (hu : ∀ j < u.val.length, ∀ p, |at16 u.val[j]! p| ≤ 4)
include hu
theorem fold_all_spec : narrow.fold_all u ⦃ r => r.val.length = u.val.length ∧
    ∀ j < u.val.length, Places r.val[j]! 128 (lo (at16 u.val[j]!)) (hi (at16 u.val[j]!)) ⦄ := by
  unfold narrow.fold_all narrow.fold_all_loop
  refine push_each u.len _ (fun j f => Places f 128 (lo (at16 u.val[j]!)) (hi (at16 u.val[j]!))) _ rfl ?_ ?_
  · intro j it it' s hj e post h
    unfold narrow.fold_all_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    exact spec_bind (slice_index u j hj) fun a ha => spec_bind (fold_spec a (ha ▸ hu _ hj)) fun x hx => h x (ha ▸ hx)
  · intro it it' s e
    unfold narrow.fold_all_loop.body
    dsimp only [nextOf] at e ⊢; rw [e, bind_tc_ok]; rfl
/-- The four sums of polynomial j at the root s. -/
def Parts (u : List (Array I16 256#usize)) (s j : ℕ) (v : Array I32 4#usize) : Prop :=
  ∀ a < 4, (v.val[a]!).val = part (at16 u[j]!) (2 * s + 1) a ∧ |(v.val[a]!).val| ≤ 2 ^ 23
theorem parts_spec (f : Slice Folded) (lf : f.val.length = u.val.length) {s : ℕ}
    (hf : ∀ j < u.val.length, Places f.val[j]! 128 (lo (at16 u.val[j]!)) (hi (at16 u.val[j]!))) (w : Folded)
    (hw : Places w 128 (wc (2 * s + 1)) (ws (2 * s + 1))) :
    narrow.parts f w ⦃ r => r.val.length = u.val.length ∧ ∀ j < u.val.length, Parts u.val s j r.val[j]! ⦄ := by
  unfold narrow.parts narrow.parts_loop
  have one (j a : Usize) (hj : j.val < u.val.length) (ha : a.val < 4) {β : Type} {g : I32 → Result β} {post : β → Prop}
      (h : ∀ r : I32, r.val = part (at16 u.val[j.val]!) (2 * s + 1) a.val ∧ |r.val| ≤ 2 ^ 23 → g r ⦃ post ⦄) :
      (do let x ← f.index_usize j; let y ← x.index_usize a; let z ← w.index_usize a; let r ← narrow.part y z; g r) ⦃ post ⦄ := by
    refine spec_bind (slice_index f j (lf ▸ hj)) fun x hx => spec_bind (array_index x a ha) fun y hy => spec_bind (array_index w a ha) fun z hz => ?_
    have e (b) (hb : b < 64) : let p := 2 * b + a.val % 2
        at16 y b = (if a.val < 2 then lo (at16 u.val[j.val]!) p else hi (at16 u.val[j.val]!) p) ∧
        at16 z b = if a.val < 2 then wc (2 * s + 1) p else ws (2 * s + 1) p := by
      intro p
      have c := hf _ hj p (by omega)
      have d := hw p (by omega)
      rw [show p / 2 = b by omega] at c d
      rw [hy, hz, hx]
      split
      · rw [show p % 2 = a.val by omega] at c d; exact ⟨c.1, d.1⟩
      · rw [show 2 + p % 2 = a.val by omega] at c d; exact ⟨c.2, d.2⟩
    refine spec_bind (part_spec y z (fun b hb => ?_) fun b hb => ?_) fun r hr => h r ⟨hr.1.trans (sum_congr rfl fun b hb => ?_), hr.2⟩
    · have g p := abs_le.1 (hu _ hj p)
      have g0 := g 0; have g1 := g 128; have g2 := g (2 * b + a.val % 2); have g3 := g (256 - (2 * b + a.val % 2))
      rw [(e b hb).1, lo, hi, abs_le]
      split_ifs <;> omega
    · rw [(e b hb).2, wc, ws]
      split_ifs <;> exact tab_le _
    · rw [(e b (mem_range.1 hb)).1, (e b (mem_range.1 hb)).2]
      split
      · rw [show a.val % 2 = a.val by omega]
      · rw [show a.val % 2 = a.val - 2 by omega]
  refine spec_mono (push_each f.len _ (Parts u.val s) _ rfl ?_ ?_) fun r hr => by simpa [lf] using hr
  · intro j it it' s hj e post h
    unfold narrow.parts_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    have hj : j.val < u.val.length := by simpa [lf] using hj
    refine one j 0#usize hj (by decide) fun a ha => one j 1#usize hj (by decide) fun b hb => one j 2#usize hj (by decide) fun c hc =>
      one j 3#usize hj (by decide) fun d hd => h _ fun i hi => ?_
    interval_cases i
    exacts [ha, hb, hc, hd]
  · intro it it' s e
    unfold narrow.parts_loop.body
    dsimp only [nextOf] at e ⊢; rw [e, bind_tc_ok]; rfl
omit hu
theorem values_spec (v : Slice (Array I32 4#usize)) (i : Usize) (a b : I32) (hi : i.val ≤ 2) (ha : |a.val| ≤ 1) (hb : |b.val| ≤ 1)
    (hv : ∀ j < v.val.length, ∀ c < 4, |((v.val[j]!).val[c]!).val| ≤ 2 ^ 23) : narrow.values v i a b ⦃ r => r.val.length = v.val.length ∧
      (∀ j, |at32 r.val j| ≤ 2 ^ 24) ∧
      ∀ j < v.val.length, at32 r.val j = a.val * ((v.val[j]!).val[i.val]!).val + b.val * ((v.val[j]!).val[i.val + 1]!).val ⦄ := by
  unfold narrow.values narrow.values_loop
  have := usize_big
  refine spec_mono (push_each v.len _ (fun j x => |x.val| ≤ 2 ^ 24 ∧
    x.val = a.val * ((v.val[j]!).val[i.val]!).val + b.val * ((v.val[j]!).val[i.val + 1]!).val) _ rfl ?_ ?_)
    fun r hr => ⟨hr.1, fun j => ?_, fun j hj => (hr.2 j hj).2⟩
  · intro j it it' s hj e post h
    unfold narrow.values_loop.body
    dsimp only [nextOf] at e ⊢; rw [e]; simp only [bind_tc_ok]
    have p1 := abs_le.1 (abs_mul_le ha (hv j hj i.val (by omega)))
    have p2 := abs_le.1 (abs_mul_le hb (hv j hj (i.val + 1) (by omega)))
    refine spec_bind (slice_index v j hj) fun x hx => spec_bind (array_index x i (by scalar_tac)) fun y hy => ?_
    rw [← hx, ← hy] at p1
    refine spec_bind (I32.mul_spec (by scalar_tac) (by scalar_tac)) fun p hp => spec_bind (Usize.add_spec (by scalar_tac)) fun i' hi' =>
      spec_bind (slice_index v j hj) fun x' hx' => spec_bind (array_index x' i' (by scalar_tac)) fun y' hy' => ?_
    have hi' : i'.val = i.val + 1 := hi'
    rw [← hx', ← hi', ← hy'] at p2
    refine spec_bind (I32.mul_spec (by scalar_tac) (by scalar_tac)) fun q hq => spec_bind (I32.add_spec (by scalar_tac) (by scalar_tac)) fun r hr => h r ?_
    exact ⟨by rw [abs_le]; omega, by rw [hr, hp, hq, hy, hy', hx, hx', hi']⟩
  · intro it it' s e
    unfold narrow.values_loop.body
    dsimp only [nextOf] at e ⊢; rw [e, bind_tc_ok]; rfl
  · by_cases c : j < v.val.length
    · exact (hr.2 j c).1
    · rw [at32, getElem!_neg _ _ (by rw [hr.1]; exact c)]; decide
theorem root_spec (k m : Usize) (hk : k.val ≤ 33) (hm : m.val ≤ 48) (lam : I64) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17) {s : ℕ} (hs : s < 64)
    {u : List (Array I16 256#usize)} (v : Slice (Array I32 4#usize)) (lv : v.val.length = k.val * m.val)
    (hv : ∀ j < v.val.length, Parts u s j v.val[j]!) (g : Fin k.val → Fin m.val → Challenge) (hg : ∀ i a p, g i a p = at16 u[m.val * i + a]! p)
    (σ : I32) (z : Fin 128) (hz : σ.val = 1 ∧ z = s ∨ σ.val = -1 ∧ z = 127 - s) :
    narrow.root k m lam v σ ⦃ r => r = narrowAt L fun i a => atRoot z (g i a) ⦄ := by
  unfold narrow.root
  have sign : |σ.val| ≤ 1 := by rw [abs_le]; omega
  refine spec_bind (values_spec v _ _ σ (by decide) (by decide) sign fun j hj c hc => (hv j hj c hc).2) fun x ⟨lx, sx, ex⟩ =>
    spec_bind (values_spec v _ σ _ (by decide) sign (by decide) fun j hj c hc => (hv j hj c hc).2) fun y ⟨ly, sy, ey⟩ =>
    test_spec k m hk hm lam hL h17 x.deref y.deref (deref_val x ▸ lx.trans lv) (deref_val y ▸ ly.trans lv) (deref_val x ▸ sx) (deref_val y ▸ sy) _ fun i a => ?_
  have hj : m.val * i + a < v.val.length := by rw [lv]; nlinarith [i.2, a.2]
  rw [value_at (at16 u[m.val * i + a]!) s _ (hg i a) z σ.val hs hz, deref_val, deref_val, ex _ hj, ey _ hj]
  rw [← (hv _ hj 0 (by decide)).1, ← (hv _ hj 1 (by decide)).1, ← (hv _ hj 2 (by decide)).1, ← (hv _ hj 3 (by decide)).1]
  exact Prod.ext (congrArg₂ (· + ·) (one_mul _).symm rfl) (congrArg₂ (· + ·) rfl (one_mul _).symm)
theorem all_roots (k m : Usize) (hk : k.val ≤ 33) (hm : m.val ≤ 48) (lam : I64) {L : ℕ} (hL : lam.val = L) (h17 : L < 2 ^ 17)
    (u : Slice (Array I16 256#usize)) (lu : u.val.length = k.val * m.val) (hu : ∀ j < u.val.length, ∀ p, |at16 u.val[j]! p| ≤ 4)
    (g : Fin k.val → Fin m.val → Challenge) (hg : ∀ i a p, g i a p = at16 u.val[m.val * i + a]! p) :
    narrow.narrow k m lam u ⦃ r => r = true ↔ ∀ z : Fin 128, narrowAt L fun i a => atRoot z (g i a) ⦄ := by
  unfold narrow.narrow narrow.narrow_loop
  have := usize_big
  refine spec_bind (fold_all_spec u hu) fun f ⟨lf, hf⟩ => ?_
  refine loop.spec_decr_nat (fun x => 64 - x.2.val) (fun x => x.2.val ≤ 64 ∧ (x.1 = true ↔ ∀ z : Fin 128, z.val < x.2.val ∨ 127 - z.val < x.2.val →
    narrowAt L fun i a => atRoot z (g i a))) _ _ _ ?_ (by exact ⟨Nat.zero_le _, fun _ z h => by simp at h, fun _ => rfl⟩)
  rintro ⟨fine, s⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold narrow.narrow_loop.body
  split
  · have was := h2.1 ‹_›
    split
    · have hs : s.val < 64 := by scalar_tac
      refine spec_bind (waves_spec s hs) fun w hw => spec_bind (parts_spec u hu f.deref (deref_val f ▸ lf) (deref_val f ▸ hf) w hw) fun v ⟨lv, hv⟩ => ?_
      have one := root_spec k m hk hm lam hL h17 hs v.deref (deref_val v ▸ lv.trans lu) (by rw [deref_val, lv]; exact hv) g hg
      refine spec_bind (Pₘ := fun r : Bool => r = true ↔ (narrowAt L fun i a => atRoot ⟨s.val, by omega⟩ (g i a)) ∧
        narrowAt L fun i a => atRoot ⟨127 - s.val, by omega⟩ (g i a)) ?_ fun r hr => spec_bind (Usize.add_spec (by scalar_tac)) fun s' hs' => ?_
      · unfold narrow.roots
        refine spec_bind (one _ ⟨s.val, by omega⟩ (.inl ⟨rfl, rfl⟩)) fun b hb => ?_
        split
        · exact spec_mono (one _ ⟨127 - s.val, by omega⟩ (.inr ⟨rfl, rfl⟩)) fun c hc => by
            rw [← hb, ← hc]; exact (and_iff_right ‹_›).symm
        · exact (spec_ok _).2 (by rw [← hb]; exact ⟨nofun, fun c => absurd c.1 ‹_›⟩)
      have hs' : s'.val = s.val + 1 := hs'
      refine (spec_ok _).2 ⟨⟨show s'.val ≤ 64 by omega, hr.trans ⟨fun c z hz => ?_, fun c => ⟨c _ (.inl (by simp [hs'])), c _ (.inr (by simp [hs']; omega))⟩⟩⟩, by dsimp only; omega⟩
      by_cases a : z = ⟨s.val, by omega⟩
      · exact a ▸ c.1
      by_cases b : z = ⟨127 - s.val, by omega⟩
      · exact b ▸ c.2
      simp only [Fin.ext_iff] at a b
      exact was z (by have := z.2; dsimp only at hz; omega)
    · exact (spec_ok _).2 ⟨fun _ z => was z (by have := z.2; scalar_tac), fun _ => rfl⟩
  · exact (spec_ok _).2 ⟨nofun, fun c => absurd (h2.2 fun z _ => c z) ‹_›⟩
end Narrow
open Narrow
variable {ρ : Row}

theorem narrow_spec (hρ : ρ ∈ served) (k m : Usize) (lam : I64) (u : Slice (Array I16 256#usize)) {d : Fin ρ.K → Digits ρ}
    (hk : k.val = ρ.K) (hm : m.val = ρ.m) (hl : lam.val = ρ.lam) (hu : AreDigits u.val d) :
    narrow.narrow k m lam u ⦃ r => r = Mldsa87.narrow d ⦄ := by
  obtain ⟨-, -, -, -, km, k33, m24, m48, -, -, -, l17, bases, -⟩ := sizes ρ hρ
  refine spec_mono (all_roots k m (by omega) (by omega) lam hl l17 u (by rw [hu.1, hk, hm]) (fun j hj p => ?_)
    (fun i a => (d (i.cast hk)).poly (a.cast hm)) fun i a p => ?_) fun r hr => ?_
  · by_cases c : p < 256
    · have := hu.2 ⟨j / ρ.m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hu.1]; exact hj)⟩ ⟨j % ρ.m, Nat.mod_lt _ (by omega)⟩ ⟨p, c⟩
      rw [Nat.div_add_mod] at this
      rw [at16, this, Digits.poly, abs_le]
      generalize d _ _ _ = x
      have := x.2
      have b : ∀ a : Fin ρ.m, ρ.bases[a] ≤ 9 := fun a => by have := bases _ (List.getElem_mem a.2); simp at this ⊢; omega
      have := b ⟨j % ρ.m, Nat.mod_lt _ (by omega)⟩
      omega
    · rw [at16, getElem!_neg _ _ (by simpa using c)]; decide
  · exact (hu.2 (i.cast hk) (a.cast hm) p).symm.trans (congrArg (fun n => at16 u.val[n * i.val + a.val]! p) hm.symm)
  · rw [Mldsa87.narrow, Bool.eq_iff_iff, hr, decide_eq_true_iff]
    simp only [if_pos km]
    have same {n n' c c' : ℕ} (e : n = n') (e' : c = c') (w : Fin n' → Fin c' → ℤ × ℤ) :
        narrowAt ρ.lam (fun i a => w (Fin.cast e i) (Fin.cast e' a)) = narrowAt ρ.lam w := by subst e e'; rfl
    exact forall_congr' fun z => by rw [← same hk hm]
end Rime.Mldsa87.StampedTie
