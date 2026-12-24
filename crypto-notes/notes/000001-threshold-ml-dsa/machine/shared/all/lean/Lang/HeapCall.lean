import Lang.HeapMem
import Lang.Wf
/-! Calls: passing references and copying in and out come to the same. -/
namespace Threshold.Lang
variable {W : Nat → Prop} {ρ : Places} {m t : St} {g : Head} {rs : List Region} {vs : List Nat}

theorem rd_write (s : St) (r : Region) (B : Vec) (c k : Nat) : rd ((s.write r B).arr c) k =
    if r.a = c ∧ r.off ≤ k ∧ k < r.off + B.size ∧ k < (s.arr c).size then rd B (k - r.off) else rd (s.arr c) k := by
  rw [St.write, arr_change]
  split
  · rename_i e; obtain ⟨rfl, -⟩ := e; simp only [rd_splice, true_and]
  · rename_i e
    refine (if_neg ?_).symm
    intro x
    exact e ⟨x.1, by rw [x.1]; exact lt_of_size (by omega)⟩
theorem size_write (s : St) (r : Region) (B : Vec) (c : Nat) : ((s.write r B).arr c).size = (s.arr c).size := by
  rw [St.write, arr_change]; split <;> simp_all

theorem back_same {T : St} : ∀ (j : Nat) (ps : List Arr) (rs : List Region) (s : St), s.vars = T.vars → s.arrs.size = T.arrs.size →
    (∀ c, (s.arr c).size = (T.arr c).size) →
    (∀ c k, (∀ (i : Nat) p r, ps[i]? = some p → rs[i]? = some r → p.out = true → ¬r.has c k) → rd (s.arr c) k = rd (T.arr c) k) →
    (∀ i p r, ps[i]? = some p → rs[i]? = some r → p.out = true →
      (t.arr (j + i)).size = r.len ∧ ∀ k, k < r.len → rd (t.arr (j + i)) k = rd (T.arr r.a) (r.off + k)) → back t j ps rs s = T
  | _, [], _, _, h1, h2, h3, h4, _ => st_ext h1 h2 fun c => vec_ext (h3 c) fun k _ => h4 c k (by simp)
  | _, _ :: _, [], _, h1, h2, h3, h4, _ => st_ext h1 h2 fun c => vec_ext (h3 c) fun k _ => h4 c k (by simp)
  | j, p :: ps, r :: rs, s, h1, h2, h3, h4, h5 => by
    have h6 := fun i q u a b c => Nat.add_right_comm j 1 i ▸ h5 (i + 1) q u a b c
    have h7 : ∀ c k, (p.out = true → ¬r.has c k) → (∀ (i : Nat) p r, ps[i]? = some p → rs[i]? = some r → p.out = true → ¬r.has c k) →
        rd (s.arr c) k = rd (T.arr c) k := fun c k a b => h4 c k fun i q u x y => by
      cases i with
      | zero => cases x; cases y; exact a
      | succ i => exact b i q u x y
    unfold back
    split
    · rename_i o
      obtain ⟨e1, e2⟩ := h5 0 p r rfl rfl o
      refine back_same (j + 1) ps rs _ h1 (by simpa [St.write, St.change] using h2) (fun c => (size_write ..).trans (h3 c)) (fun c k b => ?_) h6
      rw [rd_write]
      rw [Nat.add_zero] at e1 e2
      split
      · rename_i x
        rw [e2 _ (by omega), x.1]; congr 1; omega
      · rename_i x
        by_cases y : r.has c k
        · have : (s.arr c).size ≤ k := Nat.le_of_not_lt fun z => x ⟨y.1, y.2.1, e1 ▸ y.2.2, z⟩
          rw [rd_of_le this, rd_of_le (h3 c ▸ this)]
        · exact h7 c k (fun _ => y) b
    · rename_i o
      exact back_same (j + 1) ps rs _ h1 h2 h3 (fun c k b => h7 c k (fun x => absurd x o) b) h6

/-- What a call needs: slices within bounds, and a written one on an array that may be written and is passed once. -/
structure Passes (W : Nat → Prop) (ρ : Places) (m : St) (g : Head) (rs : List Region) : Prop where
  len : rs.length = g.params.length
  inb : ∀ r ∈ rs, r.off + r.len ≤ ((ρ.view m).arr r.a).size
  once : ∀ (j : Nat) p r, g.params[j]? = some p → rs[j]? = some r → p.out = true →
    W r.a ∧ ∀ (i : Nat) r', rs[i]? = some r' → i ≠ j → r'.a ≠ r.a

abbrev inner (ρ : Places) (m : St) (g : Head) (rs : List Region) : Places := rs.map ρ.ptr ++ fresh m.arrs.size g.locals
abbrev pushed (m : St) (g : Head) (vs : List Nat) : St := ⟨(g.frame vs []).vars, m.arrs ++ (g.frame vs []).arrs⟩

theorem at_parts (l : Places) (n : Nat) (ls : List Arr) (a : Nat) : (∃ r, l[a]? = some r ∧ Places.at (l ++ fresh n ls) a = r) ∨
    (∃ k x, a = l.length + k ∧ ls[k]? = some x ∧ Places.at (l ++ fresh n ls) a = ⟨n + k, 0, x.size.getD 0⟩) ∨
    (l.length + ls.length ≤ a ∧ Places.at (l ++ fresh n ls) a = ⟨0, 0, 0⟩) := by
  by_cases h1 : a < l.length
  · exact .inl ⟨l[a], by simp [h1], by simp [Places.at, List.getElem?_append_left h1, h1]⟩
  · by_cases h2 : a - l.length < ls.length
    · exact .inr (.inl ⟨a - l.length, ls[a - l.length], by omega, by simp [h2], by
        simp [Places.at, fresh, List.getElem?_append_right (Nat.le_of_not_lt h1), h2]⟩)
    · exact .inr (.inr ⟨by omega, at_of_le (by simp [fresh]; omega)⟩)
theorem at_inner (a : Nat) : (∃ r, rs[a]? = some r ∧ (inner ρ m g rs).at a = ρ.ptr r) ∨
    (∃ k x, a = rs.length + k ∧ g.locals[k]? = some x ∧ (inner ρ m g rs).at a = ⟨m.arrs.size + k, 0, x.size.getD 0⟩) ∨
    (rs.length + g.locals.length ≤ a ∧ (inner ρ m g rs).at a = ⟨0, 0, 0⟩) := by
  rcases at_parts (rs.map ρ.ptr) m.arrs.size g.locals a with ⟨r, h1, h2⟩ | h | h
  · rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨u, h1, rfl⟩ := h1
    exact .inl ⟨u, h1, h2⟩
  · exact .inr (.inl (by simpa using h))
  · exact .inr (.inr (by simpa using h))
theorem pushed_old {b : Nat} (h : b < m.arrs.size) : (pushed m g vs).arr b = m.arr b := by
  simp [St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]
theorem pushed_new {k : Nat} {x : Arr} (h : g.locals[k]? = some x) : (pushed m g vs).arr (m.arrs.size + k) = zeros (x.size.getD 0) := by
  simp [St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_append_right, Head.frame, h]
theorem ptr_has {r : Region} {b i : Nat} (h : Apart W ρ m) (hr : r.off + r.len ≤ ((ρ.view m).arr r.a).size) (p : (ρ.ptr r).has b i) :
    (ρ.at r.a).has b i ∧ b < m.arrs.size := by
  have h1 := h.inb r.a
  rw [h.size] at hr
  simp only [Region.has, Places.ptr] at p ⊢
  exact ⟨by omega, p.1 ▸ lt_of_size (by omega)⟩
theorem out_of_writable {a : Nat} {r : Region} (hp : Passes W ρ m g rs) (h : rs[a]? = some r) (hw : g.writable a = true) :
    ∃ p, g.params[a]? = some p ∧ p.out = true := by
  have ha : a < g.params.length := hp.len ▸ (List.getElem?_eq_some_iff.1 h).1
  refine ⟨g.params[a], by simp [ha], ?_⟩
  simpa [Head.writable, Head.arr, Nat.not_le.2 ha, List.getElem?_append_left ha, ha] using hw

theorem Apart.enter (h : Apart W ρ m) (hp : Passes W ρ m g rs) : Apart (g.writable · = true) (inner ρ m g rs) (pushed m g vs) := by
  refine ⟨fun a => ?_, fun a c b i hw hn p q => ?_⟩
  · rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) a with ⟨r, h1, h2⟩ | ⟨k, x, _, h1, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · have e1 := h.inb r.a
      have e2 := h.size r.a ▸ hp.inb r (List.mem_of_getElem? h1)
      simp only [Places.ptr]
      by_cases z : 0 < (m.arr (ρ.at r.a).a).size
      · rw [pushed_old (lt_of_size z)]; omega
      · omega
    · rw [pushed_new h1, size_zeros]; exact Nat.le_of_eq (Nat.zero_add _)
    · exact Nat.zero_le _
  · rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) a with ⟨r, h1, h2⟩ | ⟨k, x, h0, h1, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at p <;>
      rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) c with ⟨r', h3, h4⟩ | ⟨k', x', h5, h3, h4⟩ | ⟨_, h4⟩ <;> rw [h4] at q <;>
      try (simp only [Region.has] at p q; omega)
    · obtain ⟨y, h5, h6⟩ := out_of_writable hp h1 hw
      obtain ⟨h7, h8⟩ := hp.once a y r h5 h1 h6
      exact h.sep r.a r'.a b i h7 (h8 c r' h3 (Ne.symm hn)).symm (ptr_has h (hp.inb r (List.mem_of_getElem? h1)) p).1
        (ptr_has h (hp.inb r' (List.mem_of_getElem? h3)) q).1
    · have := (ptr_has h (hp.inb r (List.mem_of_getElem? h1)) p).2
      simp only [Region.has] at q; omega
    · have := (ptr_has h (hp.inb r' (List.mem_of_getElem? h3)) q).2
      simp only [Region.has] at p; omega

theorem frame_arr (g : Head) (vs : List Nat) (as : List Vec) (a : Nat) :
    (g.frame vs as).arr a = (as ++ g.locals.map fun l => zeros (l.size.getD 0)).getD a #[] := by simp [Head.frame, St.arr]
theorem Apart.enter_view (h : Apart W ρ m) (hp : Passes W ρ m g rs) :
    (inner ρ m g rs).view (pushed m g vs) = g.frame vs (rs.map (ρ.view m).read) := by
  refine st_ext rfl (by simp [view_size, Head.frame, fresh]) fun a => ?_
  rw [view_arr, frame_arr, List.getD_eq_getElem?_getD]
  rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · have hr := hp.inb r (List.mem_of_getElem? h1)
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h1).1), List.getElem?_map, h1]
    show _ = (ρ.view m).read r
    rw [← h.read hr]
    by_cases z : 0 < r.len
    · have := (ptr_has h hr (b := (ρ.ptr r).a) (i := (ρ.ptr r).off) ⟨rfl, Nat.le_refl _, by simp only [Places.ptr]; omega⟩).2
      simp only [St.read, pushed_old this]
    · have : (ρ.ptr r).len = 0 := by simp only [Places.ptr]; omega
      simp only [St.read, this, slice_zero]
  · rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, h1]
    simp only [St.read, pushed_new h1]
    exact slice_all size_zeros
  · rw [List.getElem?_eq_none (by simpa using h1)]; exact slice_zero

theorem Apart.leave (h : Apart W ρ m) (hp : Passes W ρ m g rs) (k : Kept (Open (g.writable · = true) (inner ρ m g rs)) (pushed m g vs) t) :
    Kept (Open W ρ) m ⟨m.vars, t.arrs.extract 0 m.arrs.size⟩ ∧
      back ((inner ρ m g rs).view t) 0 g.params rs (ρ.view m) = ρ.view ⟨m.vars, t.arrs.extract 0 m.arrs.size⟩ := by
  have hn : m.arrs.size ≤ t.arrs.size := by rw [k.n]; simp
  have old : ∀ b, b < m.arrs.size → St.arr ⟨m.vars, t.arrs.extract 0 m.arrs.size⟩ b = t.arr b := fun b hb => by
    simp [St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.min_eq_left hn, hb, Nat.lt_of_lt_of_le hb hn]
  have new : ∀ b, ¬b < m.arrs.size → St.arr ⟨m.vars, t.arrs.extract 0 m.arrs.size⟩ b = m.arr b := fun b hb => by
    simp [St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.min_eq_left hn, hb]
  have k1 : Kept (fun b i => ∃ (j : Nat), ∃ p r, g.params[j]? = some p ∧ rs[j]? = some r ∧ p.out = true ∧ (ρ.ptr r).has b i) m
      ⟨m.vars, t.arrs.extract 0 m.arrs.size⟩ := by
    refine ⟨by simp [Nat.min_eq_left hn], fun b => ?_, fun b i p => ?_⟩ <;> by_cases hb : b < m.arrs.size
    · rw [old b hb, k.size, pushed_old hb]
    · rw [new b hb]
    · rw [old b hb, k.same b i, pushed_old hb]
      rintro ⟨a, hw, q⟩
      rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) a with ⟨r, h1, h2⟩ | ⟨_, _, _, _, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at q
      · obtain ⟨y, h5, h6⟩ := out_of_writable hp h1 hw
        exact p ⟨a, y, r, h5, h1, h6, q⟩
      all_goals (simp only [Region.has] at q; omega)
    · rw [new b hb]
  have h' := h.kept k1
  refine ⟨k1.mono fun b i ⟨j, p, r, h1, h2, h3, h4⟩ => ⟨r.a, (hp.once j p r h1 h2 h3).1, (ptr_has h (hp.inb r (List.mem_of_getElem? h2)) h4).1⟩,
    back_same 0 _ _ _ rfl (by simp [view_size]) (fun c => by rw [h.size, h'.size]) (fun c i q => ?_) fun j p r h1 h2 h3 => ?_⟩
  · rw [rd_view, rd_view]
    split
    · rename_i hi
      refine (k1.same _ _ fun ⟨j, p, r, h1, h2, h3, h4⟩ => ?_).symm
      have hr := hp.inb r (List.mem_of_getElem? h2)
      by_cases e : r.a = c
      · refine q j p r h1 h2 h3 ?_
        simp only [Region.has, Places.ptr, e] at h4
        exact ⟨e, by omega, by omega⟩
      · exact h.sep r.a c _ _ (hp.once j p r h1 h2 h3).1 e (ptr_has h hr h4).1 ⟨rfl, Nat.le_add_right .., by omega⟩
    · rfl
  · have hr := hp.inb r (List.mem_of_getElem? h2)
    have e : (inner ρ m g rs).at j = ρ.ptr r := by
      rcases at_inner (ρ := ρ) (m := m) (g := g) (rs := rs) j with ⟨u, h4, h5⟩ | ⟨_, _, h4, _⟩ | ⟨h4, _⟩
      · rw [h5]; rw [h2] at h4; cases h4; rfl
      all_goals (have := (List.getElem?_eq_some_iff.1 h2).1; omega)
    rw [Nat.zero_add, ((h.enter hp).kept k).size, e]
    refine ⟨rfl, fun i hi => ?_⟩
    have hb := (ptr_has h hr (b := (ρ.ptr r).a) (i := (ρ.ptr r).off) ⟨rfl, Nat.le_refl _, by simp only [Places.ptr]; omega⟩).2
    rw [h.size] at hr
    rw [rd_view, rd_view, e, if_pos (show i < (ρ.ptr r).len from hi), if_pos (by omega), old (ρ.at r.a).a hb]
    simp only [Places.ptr, Nat.add_assoc]

end Threshold.Lang
