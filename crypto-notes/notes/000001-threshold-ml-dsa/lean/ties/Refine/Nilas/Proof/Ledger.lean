import Refine.Nilas.Statement.Parts
import Rust.Std.Spec

/-! # The ledger: the table of cosines, the charge of a challenge, spending and headroom -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

set_option maxRecDepth 100000 in
theorem COSINES_map : ledger.COSINES.val.map (·.val) = cosines := by
  unfold ledger.COSINES
  decide

theorem COSINES_length : ledger.COSINES.val.length = 129 := ledger.COSINES.property

set_option maxRecDepth 100000 in
theorem cosines_bound : ∀ i < 129, (0 : ℤ) ≤ cosines[i]! ∧ cosines[i]! ≤ 65536 := by decide

theorem COSINES_at (i : ℕ) (hi : i < 129) : (ledger.COSINES.val[i]!).val = cosines[i]! := by
  have hl := COSINES_length
  rw [← COSINES_map, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_map]

theorem COSINES_get (i : ℕ) (h : i < ledger.COSINES.val.length) : (ledger.COSINES.val[i]).val = cosines[i]! := by
  rw [← COSINES_at i (by rw [COSINES_length] at h; exact h), getElem!_pos ledger.COSINES.val i h]

@[step] theorem cosine_spec (k : Usize) :
    ledger.cosine k ⦃ r => r.val = cosTab k.val ∧ r.val.natAbs ≤ 65536 ⦄ := by
  unfold ledger.cosine
  step as ⟨r, hr⟩
  have hr' : r.val < 512 := by rw [hr]; omega
  have key : ∀ m : Usize, m.val = (if 256 < k.val % 512 then 512 - k.val % 512 else k.val % 512) →
      (if m > 128#usize then do
          let i ← 256#usize - m
          let i1 ← ledger.COSINES.index_usize i
          -.i1
        else ledger.COSINES.index_usize m) ⦃ r => r.val = cosTab k.val ∧ r.val.natAbs ≤ 65536 ⦄ := by
    intro m hm
    have hm' : m.val ≤ 256 := by rw [hm]; split_ifs <;> omega
    split_ifs with c
    · have c' : 128 < m.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have e1 : i1.val = cosines[256 - m.val]! := by rw [hi1, COSINES_get, hi]
      have b1 := cosines_bound (256 - m.val) (by omega)
      step as ⟨r2, hr2⟩
      refine ⟨?_, ?_⟩
      · rw [hr2, e1]; unfold cosTab; simp only; rw [← hm, if_pos c']
      · rw [hr2, e1]; omega
    · have c' : ¬ 128 < m.val := by scalar_tac
      step as ⟨r2, hr2⟩
      have e1 : r2.val = cosines[m.val]! := by rw [hr2, COSINES_get]
      have b1 := cosines_bound m.val (by omega)
      refine ⟨?_, ?_⟩
      · rw [e1]; unfold cosTab; simp only; rw [← hm, if_neg c']
      · rw [e1]; omega
  split_ifs with c
  · step as ⟨m, hm⟩
    exact key m (by rw [hm, hr, if_pos (by scalar_tac)])
  · simp only [bind_tc_ok]
    exact key r (by rw [hr, if_neg (by scalar_tac)])

theorem cosTab_bound (k : ℕ) : (cosTab k).natAbs ≤ 65536 := by
  unfold cosTab
  simp only
  split_ifs with c1 c2 c2
  · have := cosines_bound (256 - (512 - k % 512)) (by omega); omega
  · have := cosines_bound (512 - k % 512) (by omega); omega
  · have := cosines_bound (256 - k % 512) (by omega); omega
  · have := cosines_bound (k % 512) (by omega); omega

/-- Place j of an array after a write at place i. -/
theorem at_set {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) (j : ℕ) (hi : i.val < n.val) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  have hl : i.val < a.val.length := by have := a.property; omega
  by_cases c : j = i.val
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]

theorem sign_mul {s c : ℤ} (hs : s = 1 ∨ s = -1) (hc : c.natAbs ≤ 65536) : -65536 ≤ s * c ∧ s * c ≤ 65536 := by
  rcases hs with rfl | rfl <;> omega

@[step] theorem add_term_spec (re im : Std.Array I32 128#usize) (k : Usize) (sign : I32) (B : ℕ)
    (hk : k.val < 256) (hs : sign.val = 1 ∨ sign.val = -1)
    (hre : ∀ j < 128, (re.val[j]!).val.natAbs ≤ B) (him : ∀ j < 128, (im.val[j]!).val.natAbs ≤ B)
    (hB : B + 65536 < 2 ^ 31) :
    ledger.add_term re im k sign ⦃ x => ∀ j < 128,
      (x.1.val[j]!).val = (re.val[j]!).val + sign.val * cosTab (k.val * (2 * j + 1)) ∧
      (x.2.val[j]!).val = (im.val[j]!).val + sign.val * cosTab (k.val * (2 * j + 1) + 384) ⦄ := by
  unfold ledger.add_term ledger.add_term_loop
  refine index_loop _ (fun n (x : Std.Array I32 128#usize × Std.Array I32 128#usize) =>
    (∀ j < n, (x.1.val[j]!).val = (re.val[j]!).val + sign.val * cosTab (k.val * (2 * j + 1)) ∧
      (x.2.val[j]!).val = (im.val[j]!).val + sign.val * cosTab (k.val * (2 * j + 1) + 384)) ∧
    ∀ j, n ≤ j → x.1.val[j]! = re.val[j]! ∧ x.2.val[j]! = im.val[j]!) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r1, i1⟩ hj e ⟨h1, h2⟩
    unfold ledger.add_term_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at h1 h2 ⊢
    have hj' : j.val < 128 := by scalar_tac
    obtain ⟨e1, e2⟩ := h2 j.val le_rfl
    have br := hre j.val hj'
    have bi := him j.val hj'
    have hm : k.val * (2 * j.val + 1) ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    have v1 : a1.val = 2 * j.val + 1 := by scalar_tac
    have : k.val * a1.val ≤ Usize.max := by rw [v1]; scalar_tac
    step as ⟨a2, ha2⟩
    rw [v1] at ha2
    step as ⟨c1, hc1, hc1b⟩
    obtain ⟨l1, u1⟩ := sign_mul hs hc1b
    step as ⟨p1, hp1⟩
    step as ⟨x1, hx1⟩
    have hx1' : x1.val = (re.val[j.val]!).val := by rw [hx1, ← e1, getElem!_pos r1.val j.val (by scalar_tac)]
    have q1 : I32.min ≤ x1.val + p1.val ∧ x1.val + p1.val ≤ I32.max := by
      rw [← hp1] at l1 u1; rw [← hx1'] at br; simp only [I32.min_eq, I32.max_eq]; omega
    obtain ⟨q1, q1'⟩ := q1
    step as ⟨s1, hs1⟩
    step as ⟨w1, hw1⟩
    step as ⟨a3, ha3⟩
    step as ⟨a4, ha4⟩
    have v4 : a4.val = 2 * j.val + 1 := by scalar_tac
    have : k.val * a4.val ≤ Usize.max := by rw [v4]; scalar_tac
    step as ⟨a5, ha5⟩
    rw [v4] at ha5
    step as ⟨a6, ha6⟩
    step as ⟨c2, hc2, hc2b⟩
    obtain ⟨l2, u2⟩ := sign_mul hs hc2b
    step as ⟨p2, hp2⟩
    step as ⟨x2, hx2⟩
    have hx2' : x2.val = (im.val[j.val]!).val := by rw [hx2, ← e2, getElem!_pos i1.val j.val (by scalar_tac)]
    have q2 : I32.min ≤ x2.val + p2.val ∧ x2.val + p2.val ≤ I32.max := by
      rw [← hp2] at l2 u2; rw [← hx2'] at bi; simp only [I32.min_eq, I32.max_eq]; omega
    obtain ⟨q2, q2'⟩ := q2
    step as ⟨s2, hs2⟩
    step as ⟨w2, hw2⟩
    refine ⟨_, rfl, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [hw1, hw2, at_set _ _ _ _ hj, at_set _ _ _ _ hj]
      split_ifs with c
      · subst c
        rw [hs1, hs2, hx1', hx2', hp1, hp2, hc1, hc2, ha6, ha5, ha2]
        exact ⟨rfl, rfl⟩
      · exact h1 u (by omega)
    · dsimp only
      rw [hw1, hw2, at_set _ _ _ _ hj, at_set _ _ _ _ hj, if_neg (by omega), if_neg (by omega)]
      exact h2 u (by omega)
  · rintro it it' ⟨r1, i1⟩ e ⟨h1, h2⟩
    unfold ledger.add_term_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by simpa using hj)⟩

/-- The sum over the first n coefficients, at root j and with the shift d of the table's index. -/
def part (c : Words) (n j d : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (if (c.val[k]!).val = 1 then 1 else if (c.val[k]!).val = 0 then 0 else -1) * cosTab (k * (2 * j + 1) + d)

theorem part_succ (c : Words) (n j d : ℕ) : part c (n + 1) j d = part c n j d +
    (if (c.val[n]!).val = 1 then 1 else if (c.val[n]!).val = 0 then 0 else -1) * cosTab (n * (2 * j + 1) + d) :=
  Finset.sum_range_succ _ _

theorem part_bound (c : Words) (n j d : ℕ) : (part c n j d).natAbs ≤ 65536 * n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have := cosTab_bound (n * (2 * j + 1) + d)
    rw [part_succ]
    split_ifs <;> omega

theorem part_re (c : Words) (j : Fin 128) : part c 256 j.val 0 = re (signs c) j := by
  unfold part re signs coeffs
  rw [Finset.sum_range]; rfl

theorem part_im (c : Words) (j : Fin 128) : part c 256 j.val 384 = im (signs c) j := by
  unfold part im signs coeffs
  rw [Finset.sum_range]

@[step] theorem charge_loop0_spec (c : Words) :
    ledger.charge_loop0 ⟨0#usize, 256#usize⟩ c (Array.repeat 128#usize 0#i32) (Array.repeat 128#usize 0#i32) ⦃ x =>
      ∀ j < 128, (x.1.val[j]!).val = part c 256 j 0 ∧ (x.2.val[j]!).val = part c 256 j 384 ⦄ := by
  unfold ledger.charge_loop0
  refine index_loop _ (fun n (x : Std.Array I32 128#usize × Std.Array I32 128#usize) =>
    ∀ j < 128, (x.1.val[j]!).val = part c n j 0 ∧ (x.2.val[j]!).val = part c n j 384) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro j hj
    have z : (Array.repeat 128#usize 0#i32).val[j]! = 0#i32 := by
      rw [Array.repeat_val, getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
    dsimp only
    rw [z]; simp [part]
  · rintro k it it' ⟨r1, i1⟩ hk e h
    unfold ledger.charge_loop0.body
    simp only [e, bind_tc_ok]
    dsimp only at h ⊢
    have hk' : k.val < 256 := by scalar_tac
    have br : ∀ j < 128, (r1.val[j]!).val.natAbs ≤ 65536 * 256 := fun j hj => by
      rw [(h j hj).1]; have := part_bound c k.val j 0; omega
    have bi : ∀ j < 128, (i1.val[j]!).val.natAbs ≤ 65536 * 256 := fun j hj => by
      rw [(h j hj).2]; have := part_bound c k.val j 384; omega
    step as ⟨x, hx⟩
    have hx' : x = c.val[k.val]! := by rw [hx, getElem!_pos c.val k.val (by scalar_tac)]
    split_ifs with c1
    · have c1' : (c.val[k.val]!).val = 1 := by rw [← hx', c1]; rfl
      step with add_term_spec r1 i1 k 1#i32 (65536 * 256) hk' (.inl rfl) br bi (by norm_num) as ⟨r2, i2, h2⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      obtain ⟨a1, a2⟩ := h2 j hj
      dsimp only at a1 a2 ⊢
      rw [a1, a2, (h j hj).1, (h j hj).2, part_succ, part_succ, if_pos c1']
      exact ⟨rfl, rfl⟩
    · have c1' : ¬ (c.val[k.val]!).val = 1 := by rw [← hx']; scalar_tac
      step as ⟨y, hy⟩
      have hy' : y = c.val[k.val]! := by rw [hy, getElem!_pos c.val k.val (by scalar_tac)]
      split_ifs with c2
      · have c2' : ¬ (c.val[k.val]!).val = 0 := by rw [← hy']; scalar_tac
        step with add_term_spec r1 i1 k (-1)#i32 (65536 * 256) hk' (.inr rfl) br bi (by norm_num) as ⟨r2, i2, h2⟩
        refine ⟨_, rfl, fun j hj => ?_⟩
        obtain ⟨a1, a2⟩ := h2 j hj
        dsimp only at a1 a2 ⊢
        rw [a1, a2, (h j hj).1, (h j hj).2, part_succ, part_succ, if_neg c1', if_neg c2']
        exact ⟨rfl, rfl⟩
      · have c2' : (c.val[k.val]!).val = 0 := by rw [← hy']; scalar_tac
        simp only [spec_ok]
        refine ⟨_, rfl, fun j hj => ?_⟩
        dsimp only
        rw [(h j hj).1, (h j hj).2, part_succ, part_succ, if_neg c1', if_pos c2']
        simp
  · rintro it it' ⟨r1, i1⟩ e h
    unfold ledger.charge_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

@[step] theorem unsigned_abs32_spec (x : I32) : core.num.I32.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold core.num.I32.unsigned_abs
  simp only [spec_ok]
  have : x.val.natAbs < 2 ^ 32 := by scalar_tac
  simp only [UScalar.val]
  exact Nat.mod_eq_of_lt this

theorem square_le {a : ℕ} (h : a ≤ 65536 * 256 + 25) : a * a ≤ 2 ^ 49 :=
  (Nat.mul_le_mul h h).trans (by norm_num)

@[step] theorem charge_loop1_spec (re im : Std.Array I32 128#usize) (out : Std.Array U64 128#usize)
    (hre : ∀ j < 128, (re.val[j]!).val.natAbs ≤ 65536 * 256) (him : ∀ j < 128, (im.val[j]!).val.natAbs ≤ 65536 * 256) :
    ledger.charge_loop1 ⟨0#usize, 128#usize⟩ re im out ⦃ r => ∀ j < 128,
      (r.val[j]!).val = ((re.val[j]!).val.natAbs + 25) ^ 2 + ((im.val[j]!).val.natAbs + 25) ^ 2 ⦄ := by
  unfold ledger.charge_loop1
  refine spec_mono (fill_loop _ (fun j (v : U64) => v.val = ((re.val[j]!).val.natAbs + 25) ^ 2 + ((im.val[j]!).val.natAbs + 25) ^ 2)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' y _ hj e _ _
    unfold ledger.charge_loop1.body
    simp only [e, bind_tc_ok]
    have hj' : j.val < 128 := by scalar_tac
    have br := hre j.val hj'
    have bi := him j.val hj'
    have hS : suite.SLACK.val = 25 := by simp [suite.SLACK]
    step as ⟨a, ha⟩
    have ha' : a = re.val[j.val]! := by rw [ha, getElem!_pos re.val j.val (by scalar_tac)]
    rw [← ha'] at br
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have v2 : a2.val = a.val.natAbs := by rw [ha2, ← ha1]; simp
    step as ⟨x, hx⟩
    step as ⟨b, hb⟩
    have hb' : b = im.val[j.val]! := by rw [hb, getElem!_pos im.val j.val (by scalar_tac)]
    rw [← hb'] at bi
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    have w2 : b2.val = b.val.natAbs := by rw [hb2, ← hb1]; simp
    step as ⟨z, hz⟩
    have sx : x.val * x.val ≤ 2 ^ 49 := square_le (by omega)
    have sz : z.val * z.val ≤ 2 ^ 49 := square_le (by omega)
    have : x.val * x.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨p, hp⟩
    have : z.val * z.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨p', hp'⟩
    have : p.val + p'.val ≤ U64.max := by rw [U64.max_eq]; omega
    step as ⟨s, hs⟩
    step as ⟨w, hw⟩
    refine ⟨s, ?_, by rw [hw]⟩
    rw [hs, hp, hp', hx, hz, v2, w2, hS, ← ha', ← hb', sq, sq]
  · intro it it' y e
    unfold ledger.charge_loop1.body
    simp only [e, bind_tc_ok]
    step*
  · intro r ⟨h1, _⟩ j hj
    exact h1 j (by simp) (by simpa using hj)

theorem charge_le (c : Words) (j : Fin 128) : charge (signs c) j ≤ 2 ^ 50 := by
  have a := part_bound c 256 j.val 0
  have b := part_bound c 256 j.val 384
  rw [part_re] at a
  rw [part_im] at b
  have a' := square_le (a := (re (signs c) j).natAbs + 25) (by omega)
  have b' := square_le (a := (im (signs c) j).natAbs + 25) (by omega)
  unfold charge
  rw [sq, sq]; omega

@[step] theorem charge_spec (c : Words) :
    ledger.charge c ⦃ r => ∀ j : Fin 128, (r.val[j.val]!).val = charge (signs c) j ⦄ := by
  unfold ledger.charge
  step as ⟨re1, im1, h⟩
  have br : ∀ j < 128, (re1.val[j]!).val.natAbs ≤ 65536 * 256 := fun j hj => by
    rw [(h j hj).1]; exact part_bound c 256 j 0
  have bi : ∀ j < 128, (im1.val[j]!).val.natAbs ≤ 65536 * 256 := fun j hj => by
    rw [(h j hj).2]; exact part_bound c 256 j 384
  refine spec_mono (charge_loop1_spec re1 im1 _ br bi) fun r hr j => ?_
  rw [hr j.val j.isLt, (h j.val j.isLt).1, (h j.val j.isLt).2, part_re, part_im]
  rfl

@[step] theorem empty_spec : ledger.Ledger.empty ⦃ l => sums l = 0 ⦄ := by
  unfold ledger.Ledger.empty
  simp only [spec_ok]
  funext j
  have := j.isLt
  simp only [sums, Array.repeat_val, Pi.zero_apply]
  rw [getElem!_pos _ j.val (by rw [List.length_replicate]; exact this), List.getElem_replicate]
  rfl

theorem sup_range (l : ledger.Ledger) :
    (Finset.range 128).sup (fun j => (l.sums.val[j]!).val) = Finset.univ.sup (sums l) := by
  apply le_antisymm
  · exact Finset.sup_le fun j hj => Finset.le_sup (f := sums l) (b := ⟨j, Finset.mem_range.1 hj⟩) (Finset.mem_univ _)
  · exact Finset.sup_le fun j _ => Finset.le_sup (f := fun j => (l.sums.val[j]!).val) (Finset.mem_range.2 j.isLt)

@[step] theorem headroom_loop_spec (l : ledger.Ledger) :
    ledger.Ledger.headroom_loop ⟨0#usize, 128#usize⟩ l 0#u64 ⦃ r => r.val = Finset.univ.sup (sums l) ⦄ := by
  unfold ledger.Ledger.headroom_loop
  refine index_loop _ (fun n (x : U64) => x.val = (Finset.range n).sup fun j => (l.sums.val[j]!).val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro j it it' x hj e h
    unfold ledger.Ledger.headroom_loop.body
    simp only [e, bind_tc_ok]
    have hj' : j.val < 128 := by scalar_tac
    step as ⟨a, ha⟩
    have ha' : a = l.sums.val[j.val]! := by rw [ha, getElem!_pos l.sums.val j.val (by scalar_tac)]
    split_ifs with c
    · step as ⟨b, hb⟩
      refine ⟨_, rfl, ?_⟩
      have c' : x.val < a.val := by scalar_tac
      rw [Finset.range_add_one, Finset.sup_insert, ← h, ← ha', hb, ← ha]
      exact (max_eq_left c'.le).symm
    · simp only [spec_ok]
      refine ⟨_, rfl, ?_⟩
      have c' : a.val ≤ x.val := by scalar_tac
      rw [Finset.range_add_one, Finset.sup_insert, ← h, ← ha']
      exact (max_eq_right c').symm
  · intro it it' x e h
    unfold ledger.Ledger.headroom_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, h.trans (sup_range l)⟩

/-- A number below 2^32, shifted left by 32 places in 64 bits. -/
theorem shift32 {a : ℕ} (h : a < 2 ^ 32) : a <<< 32 % U64.size = a * 2 ^ 32 := by
  rw [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)

@[step] theorem headroom_spec (l : ledger.Ledger) (B : U32) (h : ∀ j, sums l j ≤ B.val * 2 ^ 32) :
    ledger.Ledger.headroom l B ⦃ r => r.val = (B.val * 2 ^ 32 - Finset.univ.sup (sums l)) / 2 ^ 32 ⦄ := by
  unfold ledger.Ledger.headroom
  have hs : Finset.univ.sup (sums l) ≤ B.val * 2 ^ 32 := Finset.sup_le fun j _ => h j
  have hB : B.val < 2 ^ 32 := by scalar_tac
  step as ⟨most, hm⟩
  step as ⟨i, hi⟩
  have vi : i.val = B.val := by rw [hi]; simp
  step as ⟨i1, hi1⟩
  rw [vi, shift32 hB] at hi1
  have : most.val ≤ i1.val := by rw [hm, hi1]; exact hs
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [Nat.shiftRight_eq_div_pow, hi2, hi1, hm] at hi3
  rw [UScalar.cast_val_eq, hi3]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

@[step] theorem spend_loop0_spec (l : ledger.Ledger) (cost : Std.Array U64 128#usize) (limit held : U64)
    (h : ∀ j < 128, (l.sums.val[j]!).val + held.val + (cost.val[j]!).val ≤ U64.max) :
    ledger.Ledger.spend_loop0 ⟨0#usize, 128#usize⟩ l cost limit held true ⦃ x => x.1 = l ∧
      (x.2 = true ↔ ∀ j < 128, (l.sums.val[j]!).val + held.val + (cost.val[j]!).val ≤ limit.val) ⦄ := by
  unfold ledger.Ledger.spend_loop0
  refine index_loop _ (fun n (x : Bool) =>
    x = true ↔ ∀ j < n, (l.sums.val[j]!).val + held.val + (cost.val[j]!).val ≤ limit.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' x hj e hx
    unfold ledger.Ledger.spend_loop0.body
    simp only [e, bind_tc_ok]
    have hj' : j.val < 128 := by scalar_tac
    have b := h j.val hj'
    step as ⟨a, ha⟩
    have ha' : a = l.sums.val[j.val]! := by rw [ha, getElem!_pos l.sums.val j.val (by scalar_tac)]
    rw [← ha'] at b
    have : a.val + held.val ≤ U64.max := by omega
    step as ⟨a1, ha1⟩
    step as ⟨c, hc⟩
    have hc' : c = cost.val[j.val]! := by rw [hc, getElem!_pos cost.val j.val (by scalar_tac)]
    rw [← hc'] at b
    have : a1.val + c.val ≤ U64.max := by omega
    step as ⟨s, hs⟩
    have now : (l.sums.val[j.val]!).val + held.val + (cost.val[j.val]!).val = s.val := by rw [← ha', ← hc', hs, ha1]
    split_ifs with g
    · simp only [spec_ok]
      refine ⟨_, rfl, fun f => by simp at f, fun f => ?_⟩
      have := f j.val (by omega)
      scalar_tac
    · simp only [spec_ok]
      refine ⟨_, rfl, fun f u hu => ?_, fun f => hx.2 fun u hu => f u (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with c | rfl
      · exact hx.1 f u c
      · rw [now]; scalar_tac
  · intro it it' x e hx
    unfold ledger.Ledger.spend_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, hx⟩

@[step] theorem spend_loop1_spec (l : ledger.Ledger) (cost : Std.Array U64 128#usize)
    (h : ∀ j < 128, (l.sums.val[j]!).val + (cost.val[j]!).val ≤ U64.max) :
    ledger.Ledger.spend_loop1 ⟨0#usize, 128#usize⟩ l cost ⦃ r =>
      ∀ j < 128, (r.sums.val[j]!).val = (l.sums.val[j]!).val + (cost.val[j]!).val ⦄ := by
  unfold ledger.Ledger.spend_loop1
  refine index_loop _ (fun n (x : ledger.Ledger) =>
    (∀ j < n, (x.sums.val[j]!).val = (l.sums.val[j]!).val + (cost.val[j]!).val) ∧
      ∀ j, n ≤ j → x.sums.val[j]! = l.sums.val[j]!) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h1, h2⟩
    unfold ledger.Ledger.spend_loop1.body
    simp only [e, bind_tc_ok]
    have hj' : j.val < 128 := by scalar_tac
    have b := h j.val hj'
    step as ⟨c, hc⟩
    have hc' : c = cost.val[j.val]! := by rw [hc, getElem!_pos cost.val j.val (by scalar_tac)]
    step as ⟨a, ha⟩
    have ha' : a = l.sums.val[j.val]! := by rw [ha, ← h2 j.val le_rfl, getElem!_pos x.sums.val j.val (by scalar_tac)]
    rw [← ha', ← hc'] at b
    step as ⟨s, hs⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [hw, at_set _ _ _ _ hj]
      split_ifs with g
      · subst g; rw [hs, ha', hc']
      · exact h1 u (by omega)
    · dsimp only
      rw [hw, at_set _ _ _ _ hj, if_neg (by omega)]
      exact h2 u (by omega)
  · rintro it it' x e ⟨h1, -⟩
    unfold ledger.Ledger.spend_loop1.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, fun j hj => h1 j (by simpa using hj)⟩

@[step] theorem spend_spec (l : ledger.Ledger) (c : Words) (o B : U32) (hB : B.val < 2 ^ 20) (ho : o.val < 2 ^ 20)
    (h : ∀ j, sums l j ≤ B.val * 2 ^ 32) :
    ledger.Ledger.spend l c o B ⦃ x => (x.1 = true ↔ Fits (sums l) (signs c) o.val B.val) ∧
      sums x.2 = if x.1 then sums l + charge (signs c) else sums l ⦄ := by
  unfold ledger.Ledger.spend
  have hW : suite.WORST.val = 2402 := by simp [suite.WORST]
  step as ⟨cost, hc⟩
  step as ⟨i, hi⟩
  have vi : i.val = B.val := by rw [hi]; simp
  step as ⟨limit, hl⟩
  rw [vi, shift32 (by omega)] at hl
  step as ⟨i1, hi1⟩
  have vi1 : i1.val = o.val := by rw [hi1]; simp
  have : suite.WORST.val * i1.val ≤ U64.max := by rw [hW, vi1, U64.max_eq]; omega
  step as ⟨i2, hi2⟩
  rw [hW, vi1] at hi2
  step as ⟨held, hh⟩
  rw [hi2, shift32 (by omega)] at hh
  have at_j (j : ℕ) (hj : j < 128) : (l.sums.val[j]!).val ≤ B.val * 2 ^ 32 ∧ (cost.val[j]!).val ≤ 2 ^ 50 :=
    ⟨h ⟨j, hj⟩, (hc ⟨j, hj⟩).trans_le (charge_le c _)⟩
  have room : ∀ j < 128, (l.sums.val[j]!).val + held.val + (cost.val[j]!).val ≤ U64.max := fun j hj => by
    have := at_j j hj; rw [hh, U64.max_eq]; omega
  have room' : ∀ j < 128, (l.sums.val[j]!).val + (cost.val[j]!).val ≤ U64.max := fun j hj => by
    have := room j hj; omega
  step with spend_loop0_spec l cost limit held room as ⟨l1, fits, e1, e2⟩
  subst e1
  have fit : fits = true ↔ Fits (sums l1) (signs c) o.val B.val := by
    rw [e2, hh, hl]
    refine ⟨fun f j => ?_, fun f j hj => ?_⟩
    · have := f j.val j.isLt
      rw [hc j] at this
      simp only [sums]; omega
    · have := f ⟨j, hj⟩
      rw [← hc ⟨j, hj⟩] at this
      simp only [sums] at this; omega
  split_ifs with g
  · step with spend_loop1_spec l1 cost room' as ⟨l2, h2⟩
    refine ⟨⟨fun _ => fit.1 g, fun _ => by trivial⟩, ?_⟩
    funext j
    simp only [if_true, Pi.add_apply, sums]
    rw [h2 j.val j.isLt, hc j]
  · simp only [spec_ok]
    refine ⟨⟨fun f => by simp at f, fun f => absurd (fit.2 f) g⟩, by simp⟩

theorem ledgers : Ledgers :=
  ⟨fun k => spec_mono (cosine_spec k) fun _ h => h.1, charge_spec, empty_spec, spend_spec, headroom_spec⟩

/-! ## The same table and charge as the model's -/

set_option maxRecDepth 100000 in
theorem cosines_eq : cosines = ShortLived.cosines := by decide

theorem cosTab_eq : cosTab = ShortLived.cosTab := by
  funext k
  simp only [cosTab, ShortLived.cosTab, cosines_eq, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem charge_eq : charge = ShortLived.charge := by
  funext c j
  simp only [charge, re, im, ShortLived.charge, ShortLived.re, ShortLived.im, cosTab_eq]

/-- The test of spend is the test of the model's Answer. -/
theorem fits_iff (s : Fin 128 → ℕ) (c : Fin 256 → ℤ) (o B : ℕ) :
    Fits s c o B ↔ ∀ j, s j + ShortLived.worst * o + ShortLived.charge c j ≤ B * 2 ^ 32 := by
  simp only [Fits, charge_eq, ShortLived.worst]

end Refine.Nilas
