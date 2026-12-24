import Refine.NunatakCores.Statement.Values
import Rust.NunatakCores.Funs.Values
import Refine.SeedEngine.Proof.Wire
/-! # Lanes of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


/-! ## Runs as lists of places -/
theorem spread_take_succ (l : List (ℕ × ℕ)) (r : ℕ) (h : r < l.length) :
    spread (l.take (r + 1)) = spread (l.take r) ++ List.range' l[r].1 l[r].2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, spread, List.flatMap_append]; simp [spread]
theorem spread_split (l : List (ℕ × ℕ)) (r : ℕ) : spread l = spread (l.take r) ++ spread (l.drop r) := by
  rw [spread, spread, spread, ← List.flatMap_append, List.take_append_drop]
theorem spread_take_le (l : List (ℕ × ℕ)) (r : ℕ) : (spread (l.take r)).length ≤ (spread l).length := by
  rw [spread_split l r]; simp
theorem spread_at (l : List (ℕ × ℕ)) (r d : ℕ) (h : r < l.length) (hd : d < l[r].2) :
    (spread l)[(spread (l.take r)).length + d]! = l[r].1 + d := by
  rw [spread_split l (r + 1), spread_take_succ l r h, List.append_assoc]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left, hd]
theorem spread_fresh (l : List (ℕ × ℕ)) (r d : ℕ) (h : r < l.length) (hd : d < l[r].2) (hn : (spread l).Nodup) :
    l[r].1 + d ∉ spread (l.take r) ∧ l[r].1 + d ∈ spread l ∧ (spread l).idxOf (l[r].1 + d) = (spread (l.take r)).length + d := by
  have e := spread_split l (r + 1)
  rw [spread_take_succ l r h] at e
  have m : l[r].1 + d ∈ List.range' l[r].1 l[r].2 := by simp [List.mem_range'_1, hd]
  have n1 : l[r].1 + d ∉ spread (l.take r) := fun c => by
    rw [e] at hn
    exact List.disjoint_of_nodup_append (List.Nodup.of_append_left hn) c m
  have lt : (spread (l.take r)).length + d < (spread l).length := by rw [e]; simp; omega
  refine ⟨n1, by rw [e]; simp [m], ?_⟩
  have := spread_at l r d h hd
  rw [getElem!_pos (spread l) _ lt] at this
  rw [← this, List.Nodup.idxOf_getElem hn]
theorem pairs_length (v : alloc.vec.Vec (Usize × Usize)) : (pairs v).length = v.val.length := by simp [pairs]
theorem pairs_at (v : alloc.vec.Vec (Usize × Usize)) (r : ℕ) (h : r < v.val.length) :
    (pairs v)[r]'(by rwa [pairs_length]) = ((v.val[r]).1.val, (v.val[r]).2.val) := by simp [pairs]

/-! ## One plane -/
theorem plane_slice (l : List U64) (a c k : ℕ) (h : (c + 1) * a ≤ l.length) (hk : k < 64 * a) :
    bit (l.slice (c * a) ((c + 1) * a)) k = plane l a c k := by
  have e : (c + 1) * a = c * a + a := by ring
  rw [plane, bit_eq, bit_eq, List.getElem!_slice _ _ _ _ (by omega), show (64 * (c * a) + k) / 64 = c * a + k / 64 by omega,
    show (64 * (c * a) + k) % 64 = k % 64 by omega]
theorem plane_set (l y : List U64) (a c c' k : ℕ) (h : (c + 1) * a ≤ l.length) (hy : y.length = a) (hk : k < 64 * a) :
    plane (l.setSlice! (c * a) y) a c' k = if c' = c then bit y k else plane l a c' k := by
  have e : (c + 1) * a = c * a + a := by ring
  rw [plane, plane, bit_eq, bit_eq, bit_eq, show (64 * (c' * a) + k) / 64 = c' * a + k / 64 by omega,
    show (64 * (c' * a) + k) % 64 = k % 64 by omega]
  split
  · subst c'
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show c * a + k / 64 - c * a = k / 64 by omega]
  · have : (c' + 1) * a ≤ c * a ∨ (c + 1) * a ≤ c' * a := by
      rcases Nat.lt_or_gt_of_ne ‹c' ≠ c› with h | h
      exacts [.inl (Nat.mul_le_mul_right _ h), .inr (Nat.mul_le_mul_right _ h)]
    have e' : (c' + 1) * a = c' * a + a := by ring
    rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]

/-- r is target with the run of n lanes from lane f of source at lane t, in the planes below c. -/
def Copied (m a b : ℕ) (target source : List U64) (t f n c : ℕ) (r : List U64) : Prop :=
  r.length = target.length ∧ ∀ c' < m, ∀ k < 64 * a, plane r a c' k =
    if c' < c ∧ t ≤ k ∧ k < t + n then plane source b c' (f + (k - t)) else plane target a c' k
theorem Copied.zero {m a b target source t f n} : Copied m a b target source t f n 0 target := ⟨rfl, fun _ _ _ _ => by simp⟩
theorem Copied.step {m a b : ℕ} {target source r y : List U64} {t f n c : ℕ} (h : Copied m a b target source t f n c r) (hc : c < m)
    (ht : target.length = m * a) (hs : source.length = m * b) (hf : f + n ≤ 64 * b) (hy : y.length = a)
    (e : ∀ i, bit y i = if t ≤ i ∧ i < t + n then bit (source.slice (c * b) ((c + 1) * b)) (f + (i - t))
      else bit (r.slice (c * a) ((c + 1) * a)) i) : Copied m a b target source t f n (c + 1) (r.setSlice! (c * a) y) := by
  have h1 : (c + 1) * a ≤ m * a := Nat.mul_le_mul_right _ hc
  have h2 : (c + 1) * b ≤ m * b := Nat.mul_le_mul_right _ hc
  refine ⟨by simp [h.1], fun c' hc' k hk => ?_⟩
  rw [plane_set _ _ _ _ _ _ (by rw [h.1]; omega) hy hk]
  split
  · subst c'
    rw [e]
    split
    · rw [if_pos (by omega), plane_slice _ _ _ _ (by omega) (by omega)]
    · rw [if_neg (by omega), plane_slice _ _ _ _ (by rw [h.1]; omega) hk, h.2 c hc k hk, if_neg (by omega)]
  · rw [h.2 c' hc' k hk]
    exact if_congr (by omega) rfl rfl
theorem Copied.clear {m a b : ℕ} {target source r : List U64} {t f n c : ℕ} (h : Copied m a b target source t f n c r) (hc : c < m)
    (ht : target.length = m * a) (h1 : t + n ≤ 64 * a) (hz : ∀ c < m, ∀ k < n, plane target a c (t + k) = false) :
    ∀ i < n, bit (r.slice (c * a) ((c + 1) * a)) (t + i) = false := fun i hi => by
  have h2 : (c + 1) * a ≤ m * a := Nat.mul_le_mul_right _ hc
  rw [plane_slice _ _ _ _ (by rw [h.1]; omega) (by omega), h.2 c hc _ (by omega), if_neg (by omega), hz c hc i hi]

variable (W : Words64)
include W
theorem gather_run (part all : Slice U64) (j m a b t r : Usize) (runs : alloc.vec.Vec (Usize × Usize)) (hr : r.val < runs.val.length)
    (hp : part.val.length = m.val * a.val) (ha : all.val.length = m.val * b.val) (h1 : m.val * a.val < 2 ^ 32) (h2 : m.val * b.val < 2 ^ 32)
    (ht : t.val + runs.val[r.val].2.val ≤ 64 * a.val) (hj : j.val + runs.val[r.val].1.val + runs.val[r.val].2.val ≤ 64 * b.val)
    (hz : ∀ c < m.val, ∀ k < runs.val[r.val].2.val, plane part.val a.val c (t.val + k) = false) :
    values.gather_bits_loop0_loop0 ⟨0#usize, m⟩ part all j runs a b t r ⦃ y =>
      Copied m.val a.val b.val part.val all.val t.val (j.val + runs.val[r.val].1.val) runs.val[r.val].2.val m.val y.val ⦄ := by
  have M := Copy.usize_max W
  unfold values.gather_bits_loop0_loop0
  refine index_loop _ (fun c (y : Slice U64) => Copied m.val a.val b.val part.val all.val t.val (j.val + runs.val[r.val].1.val)
    runs.val[r.val].2.val c y.val) _ _ _ _ (by simp) Copied.zero ?_ ?_
  · intro c it it' y hc e h
    have l1 : (c.val + 1) * a.val ≤ m.val * a.val := Nat.mul_le_mul_right _ hc
    have l2 : (c.val + 1) * b.val ≤ m.val * b.val := Nat.mul_le_mul_right _ hc
    have e1 : (c.val + 1) * a.val = c.val * a.val + a.val := by ring
    have e2 : (c.val + 1) * b.val = c.val * b.val + b.val := by ring
    have ly := h.1
    simp only [values.gather_bits_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hi1] at hi2
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    rw [hi4] at hi5
    step as ⟨u, u1, u2⟩
    step as ⟨x1, x2, hx⟩
    have ex : x1 = runs.val[r.val].1 := congrArg Prod.fst hx
    step as ⟨i7, hi7⟩
    step as ⟨z1, z2, hz'⟩
    have ez : z2 = runs.val[r.val].2 := congrArg Prod.snd hz'
    subst ex ez
    have ls : s.val.length = a.val := by have : s.val.length = i2.val - i.val := s2; omega
    have lu : u.val.length = b.val := by have : u.val.length = i5.val - i3.val := u2; omega
    have z := h.clear hc hp ht hz
    rw [← hi, ← hi2, ← s1] at z
    step as ⟨v, v1, v2⟩
    refine ⟨_, rfl, ?_⟩
    rw [s3, Slice.setSlice!_val, hi]
    refine h.step hc hp ha hj (by omega) fun k => ?_
    rw [v2, s1, u1, hi, hi2, hi3, hi5, hi7]
  · intro it it' y e h
    simp only [values.gather_bits_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem scatter_run (all part : Slice U64) (j m a b t r : Usize) (runs : alloc.vec.Vec (Usize × Usize)) (hr : r.val < runs.val.length)
    (hp : part.val.length = m.val * a.val) (ha : all.val.length = m.val * b.val) (h1 : m.val * a.val < 2 ^ 32) (h2 : m.val * b.val < 2 ^ 32)
    (ht : t.val + runs.val[r.val].2.val ≤ 64 * a.val) (hj : j.val + runs.val[r.val].1.val + runs.val[r.val].2.val ≤ 64 * b.val)
    (hz : ∀ c < m.val, ∀ k < runs.val[r.val].2.val, plane all.val b.val c (j.val + runs.val[r.val].1.val + k) = false) :
    values.scatter_bits_loop0_loop0 ⟨0#usize, m⟩ all j part runs a b t r ⦃ y =>
      Copied m.val b.val a.val all.val part.val (j.val + runs.val[r.val].1.val) t.val runs.val[r.val].2.val m.val y.val ⦄ := by
  have M := Copy.usize_max W
  unfold values.scatter_bits_loop0_loop0
  refine index_loop _ (fun c (y : Slice U64) => Copied m.val b.val a.val all.val part.val (j.val + runs.val[r.val].1.val) t.val
    runs.val[r.val].2.val c y.val) _ _ _ _ (by simp) Copied.zero ?_ ?_
  · intro c it it' y hc e h
    have l1 : (c.val + 1) * a.val ≤ m.val * a.val := Nat.mul_le_mul_right _ hc
    have l2 : (c.val + 1) * b.val ≤ m.val * b.val := Nat.mul_le_mul_right _ hc
    have e1 : (c.val + 1) * a.val = c.val * a.val + a.val := by ring
    have e2 : (c.val + 1) * b.val = c.val * b.val + b.val := by ring
    have ly := h.1
    simp only [values.scatter_bits_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hi1] at hi2
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨x1, x2, hx⟩
    have ex : x1 = runs.val[r.val].1 := congrArg Prod.fst hx
    step as ⟨i7, hi7⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    rw [hi4] at hi5
    step as ⟨u, u1, u2⟩
    step as ⟨z1, z2, hz'⟩
    have ez : z2 = runs.val[r.val].2 := congrArg Prod.snd hz'
    subst ex ez
    have ls : s.val.length = b.val := by have : s.val.length = i2.val - i.val := s2; omega
    have lu : u.val.length = a.val := by have : u.val.length = i5.val - i3.val := u2; omega
    have z := h.clear hc ha hj hz
    rw [← hi, ← hi2, ← s1, ← hi7] at z
    step as ⟨v, v1, v2⟩
    refine ⟨_, rfl, ?_⟩
    rw [s3, Slice.setSlice!_val, hi]
    refine h.step hc ha hp ht (by omega) fun k => ?_
    rw [v2, s1, u1, hi, hi2, hi3, hi5, hi7]
  · intro it it' y e h
    simp only [values.scatter_bits_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem gather_bits_spec (a b : ℕ) (part : Slice U64) (i : Usize) (all : Slice U64) (j m : Usize) (runs : alloc.vec.Vec (Usize × Usize))
    (hm : 0 < m.val) (hp : part.val.length = m.val * a) (ha : all.val.length = m.val * b) (h1 : m.val * a < 2 ^ 32) (h2 : m.val * b < 2 ^ 32)
    (hi : i.val + (spread (pairs runs)).length ≤ 64 * a) (hj : ∀ x ∈ pairs runs, j.val + x.1 + x.2 ≤ 64 * b)
    (hz : ∀ c < m.val, ∀ k < (spread (pairs runs)).length, plane part.val a c (i.val + k) = false) :
    values.gather_bits part i all j m runs ⦃ r => r.val.length = part.val.length ∧ ∀ c < m.val, ∀ k < 64 * a, plane r.val a c k =
      if i.val ≤ k ∧ k < i.val + (spread (pairs runs)).length then plane all.val b c (j.val + (spread (pairs runs))[k - i.val]!)
      else plane part.val a c k ⦄ := by
  have M := Copy.usize_max W
  have la : a ≤ m.val * a := Nat.le_mul_of_pos_left _ hm
  unfold values.gather_bits values.gather_bits_loop0
  step as ⟨a', ea⟩
  step as ⟨b', eb⟩
  obtain rfl : a = a'.val := by rw [ea, Slice.len_val, Slice.length, hp, Nat.mul_div_cancel_left _ hm]
  obtain rfl : b = b'.val := by rw [eb, Slice.len_val, Slice.length, ha, Nat.mul_div_cancel_left _ hm]
  refine index_loop _ (fun r (s : Slice U64 × Usize) => s.2.val = i.val + (spread ((pairs runs).take r)).length ∧
    s.1.val.length = part.val.length ∧ ∀ c < m.val, ∀ k < 64 * a'.val, plane s.1.val a'.val c k =
      if i.val ≤ k ∧ k < s.2.val then plane all.val b'.val c (j.val + (spread (pairs runs))[k - i.val]!) else plane part.val a'.val c k)
    _ _ _ _ (by simp) ⟨by simp [spread], rfl, fun c _ k _ => by rw [if_neg (by dsimp only; omega)]⟩ ?_ ?_
  · rintro r it it' ⟨y, t⟩ hr e ⟨et, ly, h⟩
    dsimp only at et ly h
    have hr' : r.val < runs.val.length := by simpa using hr
    have hr2 : r.val < (pairs runs).length := by rwa [pairs_length]
    have e1 := congrArg List.length (spread_take_succ _ _ hr2)
    have e2 := spread_take_le (pairs runs) (r.val + 1)
    have e3 := hj _ (List.getElem_mem hr2)
    have e4 := fun d => spread_at (pairs runs) r.val d hr2
    rw [pairs_at _ _ hr'] at e1 e3 e4
    simp only [List.length_append, List.length_range'] at e1 e3 e4
    simp only [values.gather_bits_loop0.body, e, bind_tc_ok]
    refine spec_bind (gather_run W y all j m a' b' t r runs hr' (ly.trans hp) ha h1 h2 (by omega) e3 fun c hc k hk => ?_) fun v hv => ?_
    · rw [h c hc _ (by omega), if_neg (by omega), et, Nat.add_assoc]; exact hz c hc _ (by omega)
    step as ⟨z1, z2, hz'⟩
    have ez : z2 = runs.val[r.val].2 := congrArg Prod.snd hz'
    subst ez
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, by dsimp only; omega, hv.1.trans ly, fun c hc k hk => ?_⟩
    dsimp only
    rw [hv.2 c hc k hk]
    split
    · rw [if_pos (by omega), show k - i.val = (spread ((pairs runs).take r.val)).length + (k - t.val) by omega, e4 _ (by omega), Nat.add_assoc]
    · rw [h c hc k hk]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, t⟩ e ⟨et, ly, h⟩
    simp only [values.gather_bits_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, ← pairs_length, List.take_length] at et
    exact ⟨_, rfl, ly, fun c hc k hk => by rw [← et]; exact h c hc k hk⟩
theorem scatter_bits_spec (a b : ℕ) (all : Slice U64) (j : Usize) (part : Slice U64) (i m : Usize) (runs : alloc.vec.Vec (Usize × Usize))
    (hm : 0 < m.val) (hp : part.val.length = m.val * a) (ha : all.val.length = m.val * b) (h1 : m.val * a < 2 ^ 32) (h2 : m.val * b < 2 ^ 32)
    (hi : i.val + (spread (pairs runs)).length ≤ 64 * a) (hj : ∀ x ∈ pairs runs, j.val + x.1 + x.2 ≤ 64 * b)
    (hd : (spread (pairs runs)).Nodup) (hz : ∀ c < m.val, ∀ l ∈ spread (pairs runs), plane all.val b c (j.val + l) = false) :
    values.scatter_bits all j part i m runs ⦃ r => r.val.length = all.val.length ∧ ∀ c < m.val, ∀ k < 64 * b, plane r.val b c k =
      if j.val ≤ k ∧ k - j.val ∈ spread (pairs runs) then plane part.val a c (i.val + (spread (pairs runs)).idxOf (k - j.val))
      else plane all.val b c k ⦄ := by
  have M := Copy.usize_max W
  have la : a ≤ m.val * a := Nat.le_mul_of_pos_left _ hm
  unfold values.scatter_bits values.scatter_bits_loop0
  step as ⟨a', ea⟩
  step as ⟨b', eb⟩
  obtain rfl : a = a'.val := by rw [ea, Slice.len_val, Slice.length, hp, Nat.mul_div_cancel_left _ hm]
  obtain rfl : b = b'.val := by rw [eb, Slice.len_val, Slice.length, ha, Nat.mul_div_cancel_left _ hm]
  refine index_loop _ (fun r (s : Slice U64 × Usize) => s.2.val = i.val + (spread ((pairs runs).take r)).length ∧
    s.1.val.length = all.val.length ∧ ∀ c < m.val, ∀ k < 64 * b'.val, plane s.1.val b'.val c k =
      if j.val ≤ k ∧ k - j.val ∈ spread ((pairs runs).take r) then plane part.val a'.val c (i.val + (spread (pairs runs)).idxOf (k - j.val))
      else plane all.val b'.val c k)
    _ _ _ _ (by simp) ⟨by simp [spread], rfl, fun c _ k _ => by simp [spread]⟩ ?_ ?_
  · rintro r it it' ⟨y, t⟩ hr e ⟨et, ly, h⟩
    dsimp only at et ly h
    have hr' : r.val < runs.val.length := by simpa using hr
    have hr2 : r.val < (pairs runs).length := by rwa [pairs_length]
    have e0 := spread_take_succ _ _ hr2
    have e1 := congrArg List.length e0
    have e2 := spread_take_le (pairs runs) (r.val + 1)
    have e3 := hj _ (List.getElem_mem hr2)
    have e4 := fun d hd' => spread_fresh (pairs runs) r.val d hr2 hd' hd
    rw [pairs_at _ _ hr'] at e0 e1 e3 e4
    simp only [List.length_append, List.length_range'] at e0 e1 e3 e4
    simp only [values.scatter_bits_loop0.body, e, bind_tc_ok]
    refine spec_bind (scatter_run W y part j m a' b' t r runs hr' hp (ly.trans ha) h1 h2 (by omega) e3 fun c hc k hk => ?_) fun v hv => ?_
    · rw [h c hc _ (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, if_neg fun x => (e4 k hk).1 x.2]
      exact hz c hc _ (e4 k hk).2.1
    step as ⟨z1, z2, hz'⟩
    have ez : z2 = runs.val[r.val].2 := congrArg Prod.snd hz'
    subst ez
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, by dsimp only; omega, hv.1.trans ly, fun c hc k hk => ?_⟩
    dsimp only
    rw [hv.2 c hc k hk, e0]
    simp only [List.mem_append, List.mem_range'_1]
    split
    · have e5 : k - j.val = runs.val[r.val].1.val + (k - (j.val + runs.val[r.val].1.val)) := by omega
      rw [if_pos ⟨by omega, .inr (by omega)⟩, e5, (e4 _ (by omega)).2.2, et, Nat.add_assoc]
    · rw [h c hc k hk]
      refine if_congr ⟨fun x => ⟨x.1, .inl x.2⟩, fun x => ⟨x.1, x.2.resolve_right (by omega)⟩⟩ rfl rfl
  · rintro it it' ⟨y, t⟩ e ⟨et, ly, h⟩
    simp only [values.scatter_bits_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, ← pairs_length, List.take_length] at h
    exact ⟨_, rfl, ly, h⟩

end Refine.NunatakCores.Proof
