import Refine.SeedEngine.Proof.Link.LastsDefs
/-! # The tables of the last row -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)
variable {m slots : ℕ} {u : List K}

theorem root_mul (k : ℕ) (a b : K) : root k (a * b) = root k a * root k b := mul_pow _ _ _
theorem root_eqs (k : ℕ) (u : List K) : eqs (u.map (root k)) = (eqs u).map (root k) := by
  rw [eqs, eqs, List.length_map, List.map_map]
  exact List.map_congr_left fun n _ => frob_eqAt u n _
theorem map_root_sq {k : ℕ} (h : k < 256) (l : List K) : (l.map (root (k + 1))).map (· ^ 2) = l.map (root k) := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => root_sq h a

theorem cloneArray {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem lowClone (l : link.Low) : link.Low.Insts.CoreCloneClone.clone l = ok l := by
  unfold link.Low.Insts.CoreCloneClone.clone
  rw [cloneArray _ fun x => cloneArray core.clone.CloneU64 (fun _ => rfl) x, bind_tc_ok]
theorem put_get {α : Type} [Inhabited α] (l s : List α) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s)[j]! = if i ≤ j ∧ j < i + s.length then s[j - i]! else l[j]! := by
  split
  · simp_lists
  · by_cases c : j < i <;> simp_lists
theorem squared_spec (v : alloc.vec.Vec k.K) : link.squared v ⦃ r => elsK r.val = (elsK v.val).map (· ^ 2) ⦄ := by
  unfold link.squared
  step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO (cloneK _) as ⟨out, ho⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨r, hr⟩
  · have : out.slice.val = out.val := rfl
    simp [this, ho]
  · simpa using hr

theorem squares_spec (n : Usize) (v : alloc.vec.Vec k.K) :
    link.lasts_loop0 ⟨0#usize, n⟩ v ⦃ r => elsK r.val = (elsK v.val).map (· ^ 2 ^ n.val) ⦄ := by
  unfold link.lasts_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec k.K) => elsK r.val = (elsK v.val).map (· ^ 2 ^ i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e I
    simp only [link.lasts_loop0.body, e, bind_tc_ok]
    step with squared_spec as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, I, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp, ← pow_mul, ← pow_succ]
  · intro it it' r e I
    simp only [link.lasts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem spread_spec (n : Usize) (u : Slice k.K) (roots six all : alloc.vec.Vec k.K) (hn : n.val ≤ 8) (hu : u.val.length ≤ 48)
    (hr : roots.val.length = u.val.length + n.val) (hs : six.val.length = 64) (ha : all.val = List.replicate (n.val * 64) k.K.ZERO) :
    link.lasts_loop1 ⟨0#usize, n⟩ u roots six all ⦃ r => r.val.length = n.val * 64 ∧
      ∀ c < n.val, ∀ a < 64, elK r.val[c * 64 + a]! = elK six.val[a]! * elK roots.val[u.val.length + c]! ⦄ := by
  unfold link.lasts_loop1
  refine index_loop _ (fun i (r : alloc.vec.Vec k.K) => r.val.length = n.val * 64 ∧
    (∀ c < i, ∀ a < 64, elK r.val[c * 64 + a]! = elK six.val[a]! * elK roots.val[u.val.length + c]!) ∧
    ∀ j, i * 64 ≤ j → j < n.val * 64 → elK r.val[j]! = 0) _ _ _ _ (by simp) ⟨by simp [ha], by simp, fun j _ hj => by simp [ha, hj]⟩ ?_ ?_
  · rintro c it it' r hc e ⟨h1, h2, h3⟩
    simp only [link.lasts_loop1.body, e, bind_tc_ok, lanes_eq]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, back, hs1, hs2, hb⟩
    step as ⟨i4, hi4⟩
    step as ⟨z, hz⟩
    have ls : s.val.length = 64 := by simp only [Slice.length] at hs2; omega
    step with scale_add_spec s six.deref z (by simp [ls, hs]) as ⟨s2, hs3⟩
    have l2 : s2.val.length = 64 := by simpa [ls, hs] using congrArg List.length hs3
    have g : ∀ a < 64, elK s2.val[a]! = elK six.val[a]! * elK roots.val[u.val.length + c.val]! := fun a ha => by
      have e0 : s.val[a]! = r.val[c.val * 64 + a]! := by rw [hs1, hi]; simp_lists
      rw [← elsK_get (by omega), hs3, Gaps.zip_getD _ _ _ (by omega) (by simpa [hs] using ha), e0, h3 _ (by omega) (by omega),
        get_at (j := u.val.length + c.val) hz (by simpa using hi4), zero_add, mul_comm, deref_val]
    have ev : (back s2).val = r.val.setSlice! i.val s2.val := by rw [hb]; simp [alloc.vec.Vec.setSlice!]; rfl
    refine ⟨_, rfl, by simp [ev, h1], fun d hd a ha => ?_, fun j hj hj' => ?_⟩ <;> rw [ev, put_get _ _ _ _ (by omega)]
    · by_cases c0 : d = c.val
      · rw [if_pos (by omega), show d * 64 + a - i.val = a by omega, g a ha, c0]
      · rw [if_neg (by omega), h2 d (by omega) a ha]
    · rw [if_neg (by omega), h3 j (by omega) hj']
  · rintro it it' r e ⟨h1, h2, -⟩
    simp only [link.lasts_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

/-- Word i of lane a in table c. -/
def lowWord (low : List link.Low) (c i a : ℕ) : U64 := ((low[c]!).val[i]!).val[a]!

theorem copy_words (all : alloc.vec.Vec k.K) (low : alloc.vec.Vec link.Low) (c a : Usize) (hc : c.val < low.val.length) (h8 : c.val < 8)
    (ha : a.val < 64) (hl : c.val * 64 + a.val < all.val.length) :
    link.lasts_loop2_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ all low c a ⦃ r => r.val.length = low.val.length ∧ ∀ d i b, i < 4 →
      lowWord r.val d i b = if d = c.val ∧ b = a.val then (all.val[c.val * 64 + a.val]!).val[i]! else lowWord low.val d i b ⦄ := by
  unfold link.lasts_loop2_loop0_loop0_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec link.Low) => r.val.length = low.val.length ∧ ∀ d i b, i < 4 →
      lowWord r.val d i b = if d = c.val ∧ b = a.val ∧ i < t then (all.val[c.val * 64 + a.val]!).val[i]! else lowWord low.val d i b)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro t it it' r ht e ⟨h1, h2⟩
    have ht : t.val < 4 := ht
    simp only [link.lasts_loop2_loop0_loop0_loop0.body, e, bind_tc_ok, lanes_eq]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨l, back, hl1, hb⟩
    step as ⟨a1, back1, ha1, hb1⟩
    step as ⟨a2, ha2⟩
    subst hb hb1
    refine ⟨_, rfl, by simp [h1], fun d i b hi => ?_⟩
    have ey : y = (all.val[c.val * 64 + a.val]!).val[t.val]! := by rw [← get_at hx (by omega), ← get_at hy rfl]
    have l1 : c.val < r.val.length := by omega
    have l2 : t.val < l.val.length := by have := l.property; scalar_tac
    have l3 : a.val < a1.val.length := by have := a1.property; scalar_tac
    have old := h2 d i b hi
    simp only [lowWord, alloc.vec.Vec.set_val_eq, get_set l1] at old ⊢
    by_cases c1 : d = c.val
    · rw [if_pos c1, Array.set_val_eq, get_set l2]
      rw [c1, ← get_at hl1 rfl] at old
      by_cases c2 : i = t.val
      · rw [if_pos c2, ha2, Array.set_val_eq, get_set l3]
        rw [c2, ← get_at ha1 rfl] at old
        by_cases c3 : b = a.val
        · rw [if_pos c3, if_pos ⟨c1, c3, by omega⟩, ey, c2]
        · rw [if_neg c3, old, if_neg (by omega), if_neg (by omega), c1, c2]
      · rw [if_neg c2, old, c1]; exact if_congr (by omega) rfl rfl
    · rw [if_neg c1, old, if_neg (by omega), if_neg (by omega)]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [link.lasts_loop2_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun d i b hi => ?_⟩
    rw [h2 d i b hi]
    exact if_congr (by simp; omega) rfl rfl

theorem copy_lanes (all : alloc.vec.Vec k.K) (low : alloc.vec.Vec link.Low) (c : Usize) (hc : c.val < low.val.length) (h8 : c.val < 8)
    (hl : c.val * 64 + 64 ≤ all.val.length) :
    link.lasts_loop2_loop0_loop0 ⟨0#usize, 64#usize⟩ all low c ⦃ r => r.val.length = low.val.length ∧ ∀ d i b, i < 4 → b < 64 →
      lowWord r.val d i b = if d = c.val then (all.val[c.val * 64 + b]!).val[i]! else lowWord low.val d i b ⦄ := by
  unfold link.lasts_loop2_loop0_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec link.Low) => r.val.length = low.val.length ∧ ∀ d i b, i < 4 →
      lowWord r.val d i b = if d = c.val ∧ b < t then (all.val[c.val * 64 + b]!).val[i]! else lowWord low.val d i b)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro t it it' r ht e ⟨h1, h2⟩
    have ht : t.val < 64 := ht
    simp only [link.lasts_loop2_loop0_loop0.body, e, bind_tc_ok]
    step with copy_words all r c t (by omega) h8 ht (by omega) as ⟨z, z1, z2⟩
    refine ⟨_, rfl, z1.trans h1, fun d i b hi => ?_⟩
    rw [z2 d i b hi, h2 d i b hi]
    by_cases c1 : d = c.val ∧ b = t.val
    · rw [if_pos c1, if_pos (by omega), c1.2]
    · rw [if_neg c1]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [link.lasts_loop2_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun d i b hi hb => ?_⟩
    rw [h2 d i b hi]
    exact if_congr (by simp; omega) rfl rfl

theorem copy_tables (n : Usize) (all : alloc.vec.Vec k.K) (low : alloc.vec.Vec link.Low) (hn : n.val ≤ 8) (hlow : low.val.length = n.val)
    (hl : all.val.length = n.val * 64) :
    link.lasts_loop2_loop0 ⟨0#usize, n⟩ all low ⦃ r => r.val.length = n.val ∧
      ∀ c (h : c < r.val.length), ∀ a < 64, lowAt r.val[c] a = elK all.val[c * 64 + a]! ⦄ := by
  unfold link.lasts_loop2_loop0
  refine index_loop _ (fun t (r : alloc.vec.Vec link.Low) => r.val.length = n.val ∧ ∀ d < t, ∀ i < 4, ∀ b < 64,
      lowWord r.val d i b = (all.val[d * 64 + b]!).val[i]!) _ _ _ _ (by simp) ⟨hlow, by simp⟩ ?_ ?_
  · rintro t it it' r ht e ⟨h1, h2⟩
    simp only [link.lasts_loop2_loop0.body, e, bind_tc_ok, lanes_eq]
    step with copy_lanes all r t (by omega) (by omega) (by omega) as ⟨z, z1, z2⟩
    refine ⟨_, rfl, z1.trans h1, fun d hd i hi b hb => ?_⟩
    rw [z2 d i b hi hb]
    split
    · subst_vars; rfl
    · exact h2 d (by omega) i hi b hb
  · rintro it it' r e ⟨h1, h2⟩
    simp only [link.lasts_loop2_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun c hc a ha => ?_⟩
    have g := h2 c (by omega)
    simp only [lowWord, getElem!_pos r.val c hc] at g
    obtain ⟨x, y, z, w, e4⟩ := four (all.val[c * 64 + a]!)
    rw [lowAt, g 0 (by omega) a ha, g 1 (by omega) a ha, g 2 (by omega) a ha, g 3 (by omega) a ha, elK, e4]
    rfl

/-- The tables for the root k. -/
def Tabs (m : ℕ) (u : List K) (k : ℕ) (all middle high : List seed_engine.k.K) : Prop :=
  elsK all = ((List.range (m * 64)).map fun j => eqAt (u.take 6) (j % 64) * zeta m ^ (j / 64)).map (root k) ∧
  elsK middle = (eqs ((u.drop 6).take 8)).map (root k) ∧ elsK high = (eqs (u.drop 14)).map (root k)

theorem roots_loop (n slots most top : Usize) (all middle high : alloc.vec.Vec k.K) (hn : n.val ≤ 8) (hm : most.val < 32)
    (ht : top.val = most.val + 1) (h : Tabs n.val u most.val all.val middle.val high.val) :
    link.lasts_loop2 ⟨0#usize, top⟩ n slots most (alloc.vec.Vec.new link.Last) all middle high ⦃ r => r.val.length = most.val + 1 ∧
      ∀ j (hj : j < r.val.length), IsLast r.val[j] n.val slots.val u (most.val - j) 0 ⦄ := by
  unfold link.lasts_loop2
  refine index_loop _ (fun t (s : alloc.vec.Vec link.Last × alloc.vec.Vec k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K) =>
    s.1.val.length = t ∧ (∀ j (hj : j < s.1.val.length), IsLast s.1.val[j] n.val slots.val u (most.val - j) 0) ∧
      Tabs n.val u (most.val - t) s.2.1.val s.2.2.1.val s.2.2.2.val) _ _ _ _ (by simp) ⟨rfl, by simp, h⟩ ?_ ?_
  · rintro t it it' ⟨out, all, middle, high⟩ hlt e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [List.map_map] at h3
    obtain ⟨la, ga⟩ := elK_of_elsK h3
    simp only [link.lasts_loop2.body, e, bind_tc_ok, vecClone_eq k.K.Insts.CoreCloneClone cloneK]
    step with fromElem_spec link.Low.Insts.CoreCloneClone _ (lowClone _) as ⟨low, hlow⟩
    step with copy_tables n all low hn (by simp [hlow]) la as ⟨low1, l1, g1⟩
    step as ⟨w, hw⟩
    step with fromElem_spec k.Wide.Insts.CoreCloneClone w rfl as ⟨sum, hsum⟩
    have := @usize_big
    step as ⟨out1, hout⟩
    have keep : ∀ j (hj : j < out1.val.length), IsLast out1.val[j] n.val slots.val u (most.val - j) 0 := fun j hj => by
      simp only [hout] at hj ⊢
      by_cases c : j < out.val.length
      · rw [List.getElem_append_left c]; exact h2 j c
      · have ej : j = t.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega), List.getElem_singleton, ej]
        refine ⟨⟨l1, fun c hc a ha => ?_⟩, h4, h5, by simp [hsum], fun i hi => by simp [hsum, hi, hw]⟩
        have hc' : c < n.val := l1 ▸ hc
        rw [g1 c hc a ha, ga _ (by omega)]
        simp only [Function.comp]
        rw [show (c * 64 + a) % 64 = a by omega, show (c * 64 + a) / 64 = c by omega]
    have len : out1.val.length = t.val + 1 := by simp [hout, h1]
    split
    · rename_i c
      have c : t.val < most.val := c
      step with squared_spec as ⟨a1, e1⟩
      step with squared_spec as ⟨a2, e2⟩
      step with squared_spec as ⟨a3, e3⟩
      rw [← List.map_map] at h3
      rw [show most.val - t.val = most.val - (t.val + 1) + 1 by omega] at h3 h4 h5
      refine ⟨_, rfl, len, keep, ?_, ?_, ?_⟩
      · rw [e1, h3, map_root_sq (by omega)]
      · rw [e2, h4, map_root_sq (by omega)]
      · rw [e3, h5, map_root_sq (by omega)]
    · rename_i c
      have c : ¬ t.val < most.val := c
      rw [← List.map_map] at h3
      rw [show most.val - t.val = most.val - (t.val + 1) by omega] at h3 h4 h5
      exact (spec_ok _).2 ⟨_, rfl, len, keep, h3, h4, h5⟩
  · rintro it it' ⟨out, all, middle, high⟩ e ⟨h1, h2, -⟩
    simp only [link.lasts_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans ht, h2⟩

theorem lasts_spec (W : Words64) (e : small.Small) (he : IsSmall e m) (slots : Usize) (u : Slice k.K) (most : Usize)
    (h6 : 6 ≤ u.val.length) (h48 : u.val.length ≤ 48) (hm : most.val < 32) :
    link.lasts e slots u most ⦃ r => Tallies r.val m slots.val (elsK u.val) most.val 0 ⦄ := by
  have em : e.m.val = m := he.2.1
  have h8 : m ≤ 8 := by rcases he.1 with c | c | c <;> omega
  unfold link.lasts
  step with toVec_spec k.K.Insts.CoreCloneClone cloneK as ⟨r1, hr1⟩
  refine spec_bind (Pₘ := fun c : Usize => c.val = min u.val.length 14) (by split <;> simp only [spec_ok] <;> scalar_tac) fun cut hcut => ?_
  step with powers_spec e he as ⟨z, hz⟩
  step as ⟨s, hs, ls⟩
  step with extend_spec' k.K.Insts.CoreCloneClone cloneK r1 s (by have := @usize_big; simp only [Slice.length] at ls; rw [hr1]; omega) as ⟨r2, hr2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with squares_spec as ⟨r3, hr3⟩
  have ez : elsK s.val = (List.range m).map (zeta m ^ ·) := by
    refine elsK_eq (by simpa [em] using ls) fun c hc => ?_
    have := power_at hz (c := c) (by omega)
    rw [if_pos hc] at this
    rw [← this, hs, em]; simp_lists
  have e3 : elsK r3.val = (elsK u.val ++ (List.range m).map (zeta m ^ ·)).map (root most.val) := by
    rw [hr3, hr2, hr1, ← ez, show elsK (u.val ++ s.val) = elsK u.val ++ elsK s.val from List.map_append]
    refine List.map_congr_left fun x _ => ?_
    by_cases c : most.val = 0
    · rw [c, root_zero, show i2.val = 0 by omega, pow_zero, pow_one]
    · rw [root, show i2.val = 256 - most.val by omega]
  have l3 : r3.val.length = u.val.length + m := by simpa using congrArg List.length e3
  have part : ∀ a b, a ≤ b → b ≤ u.val.length →
      elsK (List.slice a b r3.val) = (((elsK u.val).drop a).take (b - a)).map (root most.val) := fun a b h1 h2 => by
    have : elsK (List.slice a b r3.val) = ((elsK r3.val).drop a).take (b - a) := by simp [List.slice, elsK, List.map_take, List.map_drop]
    rw [this, e3, ← List.map_drop, ← List.map_take, List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega)]
  step as ⟨s1, hs1, ls1⟩
  step with eq_spec W as ⟨six, hsix⟩
  rw [lanes_eq]
  step as ⟨i3, hi3⟩
  step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO (cloneK _) as ⟨all, hall⟩
  step as ⟨s2, hs2, ls2⟩
  step with eq_spec W as ⟨middle, hmiddle⟩
  step as ⟨s3, hs3, ls3⟩
  step with eq_spec W as ⟨high, hhigh⟩
  rw [hs1, part 0 6 (by omega) h6, root_eqs, List.drop_zero, Nat.sub_zero, eqs, List.map_map, List.length_take, elsK_length,
    min_eq_left h6] at hsix
  obtain ⟨l6, g6⟩ := elK_of_elsK hsix
  step with spread_spec e.m u r3 six all (by omega) h48 (by omega) l6 (by rw [hall, hi3]) as ⟨all1, la, ga⟩
  step as ⟨i5, hi5⟩
  have tabs : Tabs e.m.val (elsK u.val) most.val all1.val middle.val high.val := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      refine elsK_eq la fun j hj => ?_
      have := ga (j / 64) (by omega) (j % 64) (by omega)
      rw [show j / 64 * 64 + j % 64 = j by omega, g6 _ (by omega), ← elsK_get (l := r3.val) (by omega), e3] at this
      rw [this, Function.comp, Function.comp, root_mul, em]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by simp), elsK_length, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    · rw [hmiddle, hs2, part 6 cut.val (by omega) (by omega), root_eqs]
      congr 2
      rw [List.take_eq_take_iff]
      simp only [List.length_drop, elsK_length]
      omega
    · rw [hhigh, hs3, part cut.val _ (by simp; omega) (by simp), root_eqs]
      congr 2
      rw [List.take_of_length_le (by simp), hcut]
      rcases le_total u.val.length 14 with c | c
      · rw [min_eq_left c, List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simpa)]
      · rw [min_eq_right c]
  step with roots_loop e.m slots most i5 all1 middle high (by omega) hm hi5 tabs as ⟨out, lo, go⟩
  simp only [lift, bind_tc_ok]
  have ev : ((alloc.vec.Vec.deref_mut out).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut out).1)).val = out.val.reverse := by
    simp [alloc.vec.Vec.deref_mut, core.slice.Slice.reverse]; rfl
  refine (spec_ok _).2 ?_
  show Tallies ((alloc.vec.Vec.deref_mut out).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut out).1)).val _ _ _ _ _
  rw [ev]
  refine ⟨by simp [lo], fun _ => 0, fun j hj => ?_, fun j _ => by simp⟩
  have hj' : j < out.val.length := by simpa using hj
  have := go (out.val.length - 1 - j) (by omega)
  rw [show most.val - (out.val.length - 1 - j) = j by omega, em] at this
  rwa [List.getElem_reverse]

end Refine.SeedEngine.Batch.Proof.Link
