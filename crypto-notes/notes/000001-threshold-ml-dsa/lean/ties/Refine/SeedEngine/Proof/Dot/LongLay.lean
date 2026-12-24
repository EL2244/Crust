import Refine.SeedEngine.Proof.Dot.Entry
/-! # Units for long entries -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- The entry e has the unit that starts at x. -/
def Starts (size : ℕ) (used : List Usize) (x : Usize) (e : ℕ) : Prop := ∃ k < used.length, x.val = k * size ∧ (used[k]!).val = e
/-- o names the unit of an entry, if there is one. -/
def Names (size : ℕ) (used : List Usize) (o : Option Usize) : Option ℕ → Prop
  | none => o = none
  | some e => ∃ x, o = some x ∧ Starts size used x e
theorem Starts.more {size used x e} (h : Starts size used x e) (l : List Usize) : Starts size (used ++ l) x e := by
  obtain ⟨k, hk, a, b⟩ := h
  refine ⟨k, by simp; omega, a, ?_⟩
  rw [← b, getElem!_pos used k hk, getElem!_pos _ k (by simp; omega), List.getElem_append_left hk]
theorem Names.more {size used o e} (h : Names size used o e) (l : List Usize) : Names size (used ++ l) o e := by
  cases e with
  | none => exact h
  | some e => obtain ⟨x, a, b⟩ := h; exact ⟨x, a, b.more l⟩

theorem unit_of_spec (W : Words64) (entry : Option Usize) (size : Usize) (unit : Slice (Option Usize)) (used : alloc.vec.Vec Usize)
    (hU : ∀ (e : ℕ) x, unit.val[e]! = some x → Starts size.val used.val x e) (he : ∀ e ∈ entry, e.val < unit.val.length)
    (h1 : used.val.length ≤ 2 ^ 40) (h2 : size.val ≤ 2 ^ 23) :
    terms.dot.unit_of entry size unit used ⦃ o unit' used' => unit'.val.length = unit.val.length ∧
      (∀ (e : ℕ) x, unit'.val[e]! = some x → Starts size.val used'.val x e) ∧ Names size.val used'.val o (entry.map (·.val)) ∧
      ∃ l, used'.val = used.val ++ l ∧ l.length ≤ 1 ∧ ∀ x ∈ l, x.val < unit.val.length ⦄ := by
  have big := umax W
  unfold terms.dot.unit_of
  cases entry with
  | none =>
    simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    exact spec_ok _ |>.2 ⟨rfl, hU, rfl, [], by simp, by simp, by simp⟩
  | some e =>
    refine try_some ?_
    have lt := he e rfl
    dsimp only
    step as ⟨old, ho⟩
    have ho' : unit.val[e.val]! = old := by rw [ho, getElem!_pos unit.val _ lt]
    cases old with
    | some x =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      exact spec_ok _ |>.2 ⟨rfl, hU, ⟨x, rfl, hU _ _ ho'⟩, [], by simp, by simp, by simp⟩
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
      have := Nat.mul_le_mul h1 h2
      have lu : used.len.val = used.val.length := by simp
      step as ⟨i1, hi⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have new : Starts size.val v.val i1 e.val := ⟨used.val.length, by simp [hv], by rw [hi, lu], by simp [hv]⟩
      refine ⟨by simp [hu], fun j x hj => ?_, ⟨i1, rfl, new⟩, [e], hv, by simp, by simpa using lt⟩
      by_cases c : j = e.val
      · subst c
        have : some i1 = some x := by simpa [hu, List.getElem!_eq_getElem?_getD, List.getElem?_set_self lt] using hj
        cases this; exact new
      · have : unit.val[j]! = some x := by simpa [hu, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using hj
        rw [hv]; exact (hU j x this).more _

theorem units_spec (W : Words64) (v : View) (count entries size : Usize) (d : Dot) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20)
    (hi : Size d.inner) (he : entries.val < 2 ^ 62) (hs : size.val ≤ 2 ^ 23) :
    terms.dot.units v count entries size d ⦃ starts used => starts.val.length = count.val * d.inner.val ∧
      used.val.length ≤ count.val * d.inner.val ∧ (∀ x ∈ used.val, x.val < entries.val) ∧ ∀ t < count.val * d.inner.val,
        Names size.val used.val starts.val[t]! (entryOf v entries.val (t / d.inner.val) (t % d.inner.val)) ⦄ := by
  have big := umax W
  obtain ⟨i1, i2⟩ := hi
  have all := Nat.mul_le_mul hc i2
  unfold terms.dot.units terms.dot.units_loop
  refine spec_bind (fromElem_spec _ _ rfl entries) fun unit hu => ?_
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Option Usize) × alloc.vec.Vec Usize) =>
    s.1.val.length = k ∧ s.2.1.val.length = entries.val ∧ s.2.2.val.length ≤ k ∧ (∀ x ∈ s.2.2.val, x.val < entries.val) ∧
    (∀ (e : ℕ) x, s.2.1.val[e]! = some x → Starts size.val s.2.2.val x e) ∧
    ∀ t < k, Names size.val s.2.2.val s.1.val[t]! (entryOf v entries.val (t / d.inner.val) (t % d.inner.val))) _ _ _ _ (by simp)
    ⟨by simp, by simp [hu], by simp, by simp, fun e x h => ?_, by simp⟩ ?_ ?_
  · exfalso
    dsimp only at h
    rw [hu] at h
    by_cases c : e < entries.val <;> simp [c] at h
  · rintro t it it' ⟨a, u, w⟩ ht e ⟨g1, g2, g3, g4, g5, g6⟩
    dsimp only at g1 g2 g3 g4 g5 g6
    simp only [terms.dot.units_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨b, hb⟩
    have r1 : r.val ≤ 2 ^ 20 := by
      rw [hr]; exact (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)).trans hc
    have b1 : b.val ≤ 2 ^ 20 := by rw [hb]; have := Nat.mod_lt t.val (show 0 < d.inner.val by omega); omega
    refine spec_bind (entry_spec W v r b entries hv r1 b1 he) fun o ho => ?_
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (unit_of_spec W o size u.slice w g5 (fun x hx => ?_) (by omega) hs) fun ⟨o2, u2, w2⟩ ⟨k1, k2, k3, l, k4, k5, k6⟩ => ?_
    · have : entryOf v entries.val r.val b.val = some x.val := by rw [← ho, show o = some x from hx]; rfl
      exact (entryOf_lt this).trans_eq g2.symm
    dsimp only at k1 k2 k3 k4 k6 ⊢
    step as ⟨a2, ha⟩
    refine ⟨_, rfl, by simp [ha, g1], k1.trans g2, by simp [k4]; omega, fun x hx => ?_, k2, fun j hj => ?_⟩
    · rw [k4] at hx
      rcases List.mem_append.1 hx with h | h
      exacts [g4 x h, (k6 x h).trans_eq g2]
    · dsimp only
      by_cases c : j = t.val
      · subst c
        rw [← hr, ← hb, ← ho, ha, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simpa using k3
      · rw [ha, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos a.val j (by omega), k4]
        exact (g6 j (by omega)).more l
  · rintro it it' ⟨a, u, w⟩ e ⟨g1, g2, g3, g4, g5, g6⟩
    simp only [terms.dot.units_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hn ▸ g1, hn ▸ g3, g4, hn ▸ g6⟩

theorem outer_le {d : Dot} (long : 64 < d.outer.val) : d.outer.val ≤ 64 * width d ∧ 4 ∣ width d := by
  unfold width; rw [if_pos long]; omega

theorem lay_units_spec (W : Words64) (planes : Slice U64) (m : Usize) (used : Slice Usize) (d : Dot) (words : Slice U64) (w : ℕ)
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * w) (hw : w < 2 ^ 32) (hi : Size d.inner) (ho : Size d.outer)
    (long : 64 < d.outer.val) (hu : ∀ x ∈ used.val, x.val * d.outer.val + d.outer.val ≤ 64 * w) (hn : used.val.length ≤ 2 ^ 40)
    (hl : words.val.length = used.val.length * m.val * width d) (hz : ∀ t, bit words.val t = false) :
    terms.dot.lay_units planes m used d words ⦃ r => r.val.length = words.val.length ∧ ∀ j < used.val.length * m.val, ∀ o < d.outer.val,
      bit r.val (64 * (j * width d) + o) = bit planes.val (64 * (j % m.val * w) + ((used.val[j / m.val]!).val * d.outer.val + o)) ⦄ := by
  have big := umax W
  have wl := width_le hi ho
  have ol := (outer_le long).1
  have all := Nat.mul_le_mul hn h8
  have room := words.property
  unfold terms.dot.lay_units terms.dot.lay_units_loop
  step as ⟨w', hw'⟩
  have ew : w'.val = w := by rw [hw']; simp [hp]; exact Nat.mul_div_cancel_left _ (by omega)
  refine spec_bind (width_spec W d hi ho) fun len hlen => ?_
  have lu : used.len.val = used.val.length := by simp
  step as ⟨n, hn'⟩
  rw [lu] at hn'
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = words.val.length ∧ (∀ j < k, ∀ o < d.outer.val,
      bit r.val (64 * (j * width d) + o) = bit planes.val (64 * (j % m.val * w) + ((used.val[j / m.val]!).val * d.outer.val + o))) ∧
      ∀ t, 64 * (k * width d) ≤ t → bit r.val t = false) _ _ _ _ (by simp) ⟨rfl, by simp, fun t _ => hz t⟩ ?_ ?_
  · rintro k it it' s hk e ⟨g1, g2, g3⟩
    simp only [terms.dot.lay_units_loop.body, e, bind_tc_ok]
    have p1 := plane_le (w := width d) (hn' ▸ hk)
    have c1 := Nat.mod_lt k.val (show 0 < m.val by omega)
    have p2 := plane_le (w := w) c1
    have pl := planes.property
    have u1 : k.val / m.val < used.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    step as ⟨c, hc⟩
    have : c.val * w'.val ≤ Usize.max := by rw [hc, ew]; omega
    step as ⟨a, ha⟩
    rw [hc, ew] at ha
    have : k.val * len.val ≤ Usize.max := by rw [hlen]; omega
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have e34 : i3.val * len.val = k.val * width d + width d := by rw [e3, hlen, Nat.add_mul, one_mul]
    step as ⟨i4, e4⟩
    rw [hlen] at e2
    rw [e34] at e4
    step as ⟨into, back, b1, b2, b3⟩
    step as ⟨i5, e5⟩
    step as ⟨src, s1, s2⟩
    step as ⟨i6, e6⟩
    step as ⟨x, hx⟩
    have hx' : used.val[k.val / m.val]! = x := by rw [hx, ← e6, getElem!_pos used.val _ (by omega)]
    have fit := hu x (hx ▸ List.getElem_mem _)
    step as ⟨i8, e8⟩
    have li : into.val.length = width d := by have : into.val.length = _ := b2; omega
    have ls : src.val.length = w := by have : src.val.length = _ := s2; omega
    refine spec_bind (copy_bits_spec W into src 0#usize i8 d.outer (by omega) (by omega) (by simp; omega) (by omega) fun i hi => ?_)
      fun r ⟨r1, r2⟩ => ?_
    · rw [b1, bit_slice (by omega) (by simp; omega)]; exact g3 _ (by omega)
    have hs : (back r).val = s.val.setSlice! i2.val r.val := by rw [b3]; simp
    refine spec_ok _ |>.2 ⟨_, rfl, by rw [hs, List.length_setSlice!, g1], fun j hj o ho => ?_, fun t ht => ?_⟩
    · rw [hs, bit_setSlice (by omega)]
      by_cases c : j = k.val
      · subst c
        rw [if_pos (by omega), r2, if_pos (by simp; omega), s1, bit_slice (by omega) (by simp; omega), hx', ha, e8]
        congr 2
        simp; omega
      · have := plane_le (w := width d) (show j < k.val by omega)
        rw [if_neg (by omega)]
        exact g2 j (by omega) o ho
    · rw [Nat.add_mul, one_mul] at ht
      rw [hs, bit_setSlice (by omega), if_neg (by omega)]
      exact g3 t (by omega)
  · rintro it it' s e ⟨g1, g2, -⟩
    simp only [terms.dot.lay_units_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, g1, hn' ▸ g2⟩

end Refine.SeedEngine.Batch.Proof.Dots
