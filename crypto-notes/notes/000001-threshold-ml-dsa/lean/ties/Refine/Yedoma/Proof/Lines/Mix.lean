import Refine.Yedoma.Proof.Lines.Codes
/-! # mix forms the rows of a code -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma

/-- The words hold the n residues x modulo m. -/
def Carries (m n : ℕ) (l : List U32) (x : ℕ → ZMod m) : Prop :=
  l.length = n ∧ ∀ i < n, (l[i]!).val < m ∧ ((l[i]!).val : ZMod m) = x i

theorem once_spec (x m : U32) (hm : m.val < 2 ^ 30) (h : x.val < 2 * m.val) :
    lines.once x m ⦃ r => r.val < m.val ∧ (r.val : ZMod m.val) = x.val ⦄ := by
  unfold lines.once
  simp only [lift, bind_tc_ok]
  have hy : (core.num.U32.wrapping_sub x m).val = (x.val + (2 ^ 32 - m.val)) % 2 ^ 32 := by
    rw [core.num.U32.wrapping_sub_val_eq, Scalar.size_eq]; rfl
  generalize core.num.U32.wrapping_sub x m = y at *
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  have key : (core.num.U32.wrapping_add y (m &&& j)).val = if x.val < m.val then x.val else x.val - m.val := by
    rw [core.num.U32.wrapping_add_val_eq, Scalar.size_eq, UScalar.val_and]
    show (_ + _) % 2 ^ 32 = _
    split
    · rw [show j.val = 2 ^ 32 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show j.val = 0 by omega, Nat.and_zero]; omega
  rw [key]
  split
  · exact ⟨by assumption, rfl⟩
  · exact ⟨by omega, by rw [Nat.cast_sub (by omega)]; simp⟩

theorem add_turned_spec {n : ℕ} (m : U32) (hm : m.val < 2 ^ 30) (hn : n < lanes) (a x : Slice U32) (e : Usize) (minus : Bool) {u v}
    (ha : Carries m.val n a.val u) (hx : Carries m.val n x.val v) (he : e.val ≤ n) :
    lines.add_turned a x e minus m ⦃ r => Carries m.val n r.val fun l =>
      if minus then u l - v ((l + n - e.val) % n) else u l + v ((l + n - e.val) % n) ⦄ := by
  unfold lines.add_turned lines.add_turned_loop
  have big := lanes_le
  have big' : 2 * lanes ≤ Usize.max := by have := usize_big; simp only [lanes]; omega
  have len : a.len.val = n := by simp [ha.1]
  refine index_loop _ (fun k (s : Slice U32) => Carries m.val n s.val fun l => if l < k then
    (if minus then u l - v ((l + n - e.val) % n) else u l + v ((l + n - e.val) % n)) else u l) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · rintro l it it' s hl nx hs
    have hl : l.val < n := by omega
    have s1 := hs.1
    have x1 := hx.1
    simp only [lines.add_turned_loop.body, nx, bind_tc_ok]
    have idx : (if l < e then do let i1 ← l + a.len; i1 - e else l - e) ⦃ i => i.val = (l.val + n - e.val) % n ⦄ := by
      split
      · step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        rw [Nat.mod_eq_of_lt (by scalar_tac)]; omega
      · step as ⟨j, hj⟩
        rw [show l.val + n - e.val = j.val + n by scalar_tac, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    step with idx as ⟨i, hi⟩
    have hi' : i.val < n := hi ▸ Nat.mod_lt _ (by omega)
    step as ⟨o, ho⟩
    have ho : o.val < m.val ∧ (o.val : ZMod m.val) = v ((l.val + n - e.val) % n) := by
      have := hx.2 _ hi'
      rwa [getElem!_pos _ _ (by omega), ← ho, hi] at this
    have term : (if minus then ok (core.num.U32.wrapping_sub m o) else ok o : Result U32) ⦃ t => t.val ≤ m.val ∧
        (t.val : ZMod m.val) = if minus then -v ((l.val + n - e.val) % n) else v ((l.val + n - e.val) % n) ⦄ := by
      cases minus
      · simpa using ⟨ho.1.le, ho.2⟩
      · have : (core.num.U32.wrapping_sub m o).val = m.val - o.val := by
          rw [core.num.U32.wrapping_sub_val_eq, Scalar.size_eq]; show (_ + (2 ^ 32 - _)) % 2 ^ 32 = _; omega
        simp only [if_true, spec_ok, this]
        exact ⟨by omega, by rw [Nat.cast_sub ho.1.le, ho.2]; simp⟩
    step with term as ⟨t, ht, ht'⟩
    step as ⟨b, hb⟩
    have hb : b.val < m.val ∧ (b.val : ZMod m.val) = u l.val := by
      have := hs.2 _ hl
      rw [getElem!_pos _ _ (by omega), ← hb] at this
      simpa using this
    simp only [lift, bind_tc_ok]
    have sum : (core.num.U32.wrapping_add b t).val = b.val + t.val := by
      rw [core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
    step with once_spec (core.num.U32.wrapping_add b t) m hm (by omega) as ⟨r, hr, hr'⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', s1], fun j hj => ?_⟩
    by_cases c : j = l.val
    · subst c
      rw [show s'.val[l.val]! = r by simp [hs', s1, hl], hr', sum, Nat.cast_add, hb.2, ht']
      exact ⟨hr, by cases minus <;> simp [sub_eq_add_neg]⟩
    · have := hs.2 j hj
      rw [show s'.val[j]! = s.val[j]! by simp [hs', Ne.symm c]]
      simpa [show j < l.val + 1 ↔ j < l.val by omega] using this
  · rintro it it' s nx hs
    simp only [lines.add_turned_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.1, fun j hj => ?_⟩
    simpa [len, hj] using hs.2 j hj

theorem Carries.congr {m n l x y} (h : Carries m n l x) (e : ∀ i < n, x i = y i) : Carries m n l y :=
  ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
/-- A turn by e groups, for e under the size. -/
theorem turn_eq {α : Type} {size n e g : ℕ} (he : e < size) (hg : g = e * (n / size)) (v : ℕ → α) (l : ℕ) :
    v ((l + n - g) % n) = Code.turn size n e v l := by
  rw [Code.turn, Nat.mod_eq_of_lt he, hg, mul_comm]
theorem groups_le {size n e : ℕ} (he : e < size) : e * (n / size) ≤ n :=
  (Nat.mul_le_mul_right _ he.le).trans (Nat.mul_div_le n size)
@[step] theorem copy_spec (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  rw [e]; simp

variable {n : ℕ} (m : U32) (hm : m.val < 2 ^ 30) (hn : n < lanes) (words : Slice (zeroize.Zeroizing (alloc.vec.Vec U32)))
  (x : ℕ → ℕ → ZMod m.val) (hw : ∀ w (h : w < words.val.length), Carries m.val n words.val[w].val.val (x w))
include hm hn hw

theorem summed_spec (h0 : 0 < words.val.length) :
    lines.summed words m ⦃ r => Carries m.val n r.val (∑ w ∈ Finset.range words.val.length, x w) ⦄ := by
  unfold lines.summed lines.summed_loop
  step as ⟨z, hz⟩
  step as ⟨v, hv⟩
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Carries m.val n s.val (∑ w ∈ Finset.range k, x w)) _ _ _ _ (by simp; omega)
    (by simpa [ho, hv, hz] using hw 0 h0) ?_ ?_
  · rintro i it it' s hi nx hs
    have hi : i.val < words.val.length := by simpa using hi
    simp only [lines.summed_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨z, hz⟩
    step as ⟨v, hv⟩
    have hx : Carries m.val n v.deref.val (x i.val) := by simpa [hv, hz] using hw _ hi
    refine spec_bind (add_turned_spec m hm hn s.slice _ _ _ hs hx (by simp)) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, hr.congr fun l hl => ?_⟩
    simp [Finset.sum_range_succ, Nat.mod_eq_of_lt hl]
  · rintro it it' s nx hs
    simp only [lines.summed_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩

theorem circulated_spec {c k} (h : IsCode (.Circulant c) (.circulant k)) (small : k.Small) (len : words.val.length = (Code.circulant k).words) :
    lines.circulated c words m ⦃ r => Carries m.val n r.val ((Code.circulant k).row n x) ⦄ := by
  obtain ⟨h3, e⟩ := h
  cases e
  obtain ⟨⟨s0, s1⟩, s2, s3, -, -, s4⟩ := small
  dsimp only at s0 s1 s2 s3 s4
  have big := lanes_le
  have two : 2 ≤ words.val.length := by rw [len]; simp [Code.words]
  unfold lines.circulated lines.circulated_loop
  step as ⟨z, hz⟩
  step as ⟨v, hv⟩
  step as ⟨out, ho⟩
  have ho : Carries m.val n out.val (x 0) := by simpa [ho, hv, hz] using hw 0 (by omega)
  step as ⟨z1, hz1⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  step as ⟨u, hu⟩
  have hu : Carries m.val n u.val.val (x 1) := by simpa [hu, hv2, hv1, hz1] using hw 1 (by omega)
  step as ⟨g, hg⟩
  have hg : g.val = n / c.size.val := by simpa [ho.1] using hg
  refine spec_bind (Pₘ := fun u1 : zeroize.Zeroizing (alloc.vec.Vec U32) => Carries m.val n u1.val.val
    (x 1 + (c.third.map (·.val)).elim 0 (Code.turn c.size.val n · (x 2)))) ?_ fun u1 h1 => ?_
  · cases ht : c.third with
    | none => simpa using hu
    | some r =>
      have three : 2 < words.val.length := by rw [len]; simp [Code.words, ht]
      have hr : r.val < c.size.val := s3 _ (by simp [ht])
      have := groups_le (n := n) hr
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      step as ⟨z2, hz2⟩
      step as ⟨v4, hv4⟩
      step as ⟨i, hi⟩
      have hx : Carries m.val n v4.deref.val (x 2) := by simpa [hv4, hz2] using hw 2 three
      rw [hg] at hi
      refine spec_bind (add_turned_spec m hm hn u.val.slice _ _ _ hu hx (by omega)) fun s hs => ?_
      exact (spec_ok _).2 (hs.congr fun l hl => by simp [turn_eq hr hi])
  let L := c.factors.val.map fun e => (e.1.val, e.2)
  change _ ⦃ (r : alloc.vec.Vec U32) => Carries m.val n r.val (x 0 + Code.turn c.size.val n c.shift.val (List.foldl (Code.times c.size.val n) _ _)) ⦄
  generalize (x 1 + (c.third.map (·.val)).elim 0 (Code.turn c.size.val n · (x 2))) = y at h1 ⊢
  refine spec_bind (Pₘ := fun u2 : zeroize.Zeroizing (alloc.vec.Vec U32) => Carries m.val n u2.val.val
    ((L.take c.count.val).foldl (Code.times c.size.val n) y)) ?_ fun u2 h2 => ?_
  · refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U32)) => Carries m.val n s.val.val
      ((L.take k).foldl (Code.times c.size.val n) y)) _ _ _ _ (by simp) (by simpa using h1) ?_ ?_
    · rintro i it it' s hi nx hs
      have i3 : i.val < 3 := by omega
      have i3' : i.val < c.factors.val.length := by simpa using i3
      have tk : L.take (i.val + 1) = L.take i.val ++ [(c.factors.val[i.val].1.val, c.factors.val[i.val].2)] := by
        rw [List.take_add_one]; simp [L, i3]
      have he : c.factors.val[i.val].1.val < c.size.val :=
        s4 (_, c.factors.val[i.val].2) (List.mem_map.2 ⟨_, List.mem_take_iff_getElem.2 ⟨i.val, by simp; omega, rfl⟩, rfl⟩)
      have := groups_le (n := n) he
      simp only [lines.circulated_loop.body, nx, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift,
        alloc.vec.Vec.deref_mut]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨d, hd⟩
      step as ⟨f, hf⟩
      step as ⟨e, y, he'⟩
      obtain ⟨rfl, rfl⟩ : e = c.factors.val[i.val].1 ∧ y = c.factors.val[i.val].2 := by rw [← he']; exact ⟨rfl, rfl⟩
      step as ⟨j, hj⟩
      step as ⟨e, y, he'⟩
      obtain rfl : y = c.factors.val[i.val].2 := by rw [← he']
      have hx : Carries m.val n f.deref.val ((L.take i.val).foldl (Code.times c.size.val n) y) := by simpa [hf, hd, hb, ha] using hs
      rw [hg] at hj
      refine spec_bind (add_turned_spec m hm hn s.val.slice _ _ _ hs hx (by omega)) fun r hr => ?_
      rw [tk, List.foldl_append]
      refine (spec_ok _).2 ⟨_, rfl, hr.congr fun l hl => ?_⟩
      simp only [List.foldl_cons, List.foldl_nil, Code.times, turn_eq he hj]
      split <;> rfl
    · rintro it it' s nx hs
      simp only [lines.circulated_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  have := groups_le (n := n) s2
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step as ⟨a, ha⟩
  step as ⟨j, hj⟩
  have hx : Carries m.val n a.deref.val ((L.take c.count.val).foldl (Code.times c.size.val n) y) := by simpa [ha] using h2
  rw [hg] at hj
  refine spec_bind (add_turned_spec m hm hn out.slice _ _ _ ho hx (by omega)) fun r hr => ?_
  refine (spec_ok _).2 (hr.congr fun l hl => ?_)
  simp only [Bool.false_eq_true, if_false, turn_eq s2 hj, L, ← List.map_take]
  rfl

omit hm hn hw in
theorem Proof.mixes : Mixes := by
  intro c k h known words m n m0 hm hn _ len hw
  have w0 : 0 < words.val.length := by rw [len]; cases k <;> simp [Code.words]
  let x : ℕ → ℕ → ZMod m.val := fun w i => (((words.val.map fun x => nats x.val.val).getD w []).getD i 0 : ℕ)
  have holds (w) (h : w < words.val.length) : Carries m.val n words.val[w].val.val (x w) := by
    obtain ⟨a, b⟩ := hw _ (List.getElem_mem h)
    refine ⟨a, fun i hi => ?_⟩
    rw [getElem!_pos _ _ (by omega)]
    exact ⟨b _ (List.getElem_mem _), by simp [x, h, nats, a, hi]⟩
  have last : lines.mix c words m ⦃ r => Carries m.val n r.val (k.row n x) ⦄ := by
    cases c with
    | Leaders f => cases h; exact spec_mono (summed_spec m hm hn words x holds w0) fun r hr => by rwa [len] at hr
    | Circulant c =>
      cases k with
      | leaders f => exact absurd h.2 nofun
      | circulant k => exact circulated_spec m hm hn words x holds h known.small len
  refine spec_mono last fun r hr => ?_
  have head : (words.val.map fun x => nats x.val.val).headI.length = n := by
    have := (holds 0 w0).1
    cases e : words.val with
    | nil => simp [e] at w0
    | cons a l => simpa [e, nats] using this
  unfold Code.mix
  rw [head]
  refine List.ext_getElem (by simp [nats, hr.1]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  obtain ⟨a, b⟩ := hr.2 i hi
  rw [getElem!_pos _ _ (by rw [hr.1]; exact hi)] at a b
  simp only [nats, List.getElem_map, List.getElem_range]
  exact ((congrArg ZMod.val b).symm.trans (ZMod.val_cast_of_lt a)).symm

end Refine.Yedoma
