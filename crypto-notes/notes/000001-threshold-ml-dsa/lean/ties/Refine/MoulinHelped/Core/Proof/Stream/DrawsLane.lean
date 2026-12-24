import Refine.MoulinHelped.Core.Proof.Stream.DrawsKeep
open Refine.Moulin
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Helped.Code ControlFlow Finset
variable {F : Type} {I : field.Scalar F} {m bits w : ℕ}

theorem add_spec (L : Laws I m) (into values : Slice F) (adds : Bool) (hl : into.val.length = values.val.length)
    (h1 : ∀ x ∈ into.val, L.good x) (h2 : ∀ x ∈ values.val, L.good x) :
    hash.add I into values adds ⦃ r => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧ ∀ i,
      (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 + (if adds then 1 else -1) * (values.val.map L.val).getD i 0 ⦄ := by
  unfold hash.add hash.add_loop
  dsimp only
  rw [show massert (into.len = values.len) = ok () from if_pos (UScalar.eq_of_val_eq (by simpa using hl)), bind_tc_ok]
  refine Turns.span_loop _ (fun k (r : Slice F) => r.val.length = into.val.length ∧ (∀ x ∈ r.val, L.good x) ∧ ∀ i,
    (r.val.map L.val).getD i 0 = (into.val.map L.val).getD i 0 +
      if i < k then (if adds then 1 else -1) * (values.val.map L.val).getD i 0 else 0) _ _ _ _ (Nat.zero_le _) ⟨rfl, h1, by simp⟩ ?_ ?_
  · intro i it it' r hi e ⟨r0, r1, r2⟩
    have hi' : i.val < values.val.length := hi
    simp only [hash.add_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ga := r1 a (ha ▸ List.getElem_mem _)
    have gb := h2 b (hb ▸ List.getElem_mem _)
    refine spec_bind (Pₘ := fun c => L.good c ∧ L.val c = L.val a + (if adds then 1 else -1) * L.val b) ?_ fun c ⟨c1, c2⟩ => ?_
    · unfold hash.signed
      split
      · exact spec_mono (L.add a b ga gb) fun c h => ⟨h.1, by rw [h.2, one_mul]⟩
      · exact spec_mono (L.sub a b ga gb) fun c h => ⟨h.1, by rw [h.2]; ring⟩
    step as ⟨s, es⟩
    refine ⟨_, rfl, by simp [es, r0], fun x hx => ?_, fun j => ?_⟩
    · rw [es, Slice.set_val_eq] at hx
      exact (List.mem_or_eq_of_mem_set hx).elim (r1 x) fun h => h ▸ c1
    · have := r2 j
      rw [es, Slice.set_val_eq, List.map_set]
      by_cases c : j = i.val
      · subst c
        rw [if_neg (lt_irrefl _), add_zero] at this
        rw [if_pos (Nat.lt_succ_self _), ← this, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getD_eq_getElem _ _ (by simpa using hi')]
        simp [c2, ha, hb]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getD_eq_getElem?_getD, this]
        congr 1
        exact if_congr (by omega) rfl rfl
  · intro it it' r e ⟨r0, r1, r2⟩
    simp only [hash.add_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, r0, r1, fun i => ?_⟩
    rw [r2]
    split
    · rfl
    · next c => rw [List.getD_eq_default (values.val.map _) _ (by simpa using c), mul_zero]

structure Added (L : Laws I m) (n count : ℕ) (starts : ℕ → ℕ) (adds : ℕ → Bool) (d : ℕ → ℕ → ZMod m) (base : List F) (c : ℕ → ℕ)
    (into : List F) (left : List Usize) (all : ℕ) : Prop where
  le : ∀ l < n, c l ≤ count
  len : left.length = n
  left : ∀ l < n, left[l]!.val = count - c l
  all : all = ∑ l ∈ range n, (count - c l)
  size : into.length = base.length
  good : ∀ x ∈ into, L.good x
  val : ∀ i < base.length, (into.map L.val).getD i 0 = (base.map L.val).getD i 0 + addedAt n c starts adds d i
theorem Added.congr {L : Laws I m} {n count starts adds d base c c' into left all} (h : Added L n count starts adds d base c into left all)
    (e : ∀ l < n, c' l = c l) : Added L n count starts adds d base c' into left all :=
  ⟨fun l hl => e l hl ▸ h.le l hl, h.len, fun l hl => e l hl ▸ h.left l hl,
    h.all.trans (sum_congr rfl fun l hl => by rw [e l (mem_range.1 hl)]), h.size, h.good,
    fun i hi => (h.val i hi).trans (congrArg _ (sum_congr rfl fun l hl => by rw [e l (mem_range.1 hl)]))⟩

theorem Added.due {L : Laws I m} {n count starts adds d base c into left all} (s : Added L n count starts adds d base c into left all)
    {l : ℕ} (hl : l < n) : count - c l ≤ all := s.all ▸ single_le_sum (f := fun l => count - c l) (fun _ _ => Nat.zero_le _) (mem_range.2 hl)
theorem Added.step {L : Laws I m} {n count starts adds d base c into left all} (s : Added L n count starts adds d base c into left all)
    {l k : ℕ} (hl : l < n) (hk : c l + k ≤ count) (hi : starts l + count ≤ base.length) (new : List F) (h1 : new.length = k)
    (h2 : ∀ x ∈ new, L.good x) (h3 : ∀ j < k, (new.map L.val).getD j 0 =
      (into.map L.val).getD (starts l + c l + j) 0 + (if adds l then 1 else -1) * d l (c l + j))
    (rest : Usize) (hr : rest.val = count - c l - k) {all' : ℕ} (ha : all' + k = all) :
    Added L n count starts adds d base (Function.update c l (c l + k)) (into.setSlice! (starts l + c l) new) (left.set l rest) all' := by
  have up := sum_update hl c hk
  have s3 := s.len
  have s4 := s.size
  refine ⟨fun x hx => ?_, by simp [s3], fun x hx => ?_, by have := s.all; omega, by simp [s4], fun x hx => ?_, fun i hi' => ?_⟩
  · by_cases y : x = l
    · subst y; rwa [Function.update_self]
    · rw [Function.update_of_ne y]; exact s.le x hx
  · by_cases y : x = l
    · subst y; rw [Function.update_self, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; omega
    · rw [Function.update_of_ne y, ← s.left x hx]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm y)]
  · rw [List.setSlice!] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    exacts [s.good x (List.mem_of_mem_take hx), h2 x (List.mem_of_mem_take hx), s.good x (List.mem_of_mem_drop hx)]
  · rw [addedAt_update hl, ← add_assoc, ← s.val i hi', List.map_setSlice!, List.getD_eq_getElem?_getD]
    split
    · next y =>
      rw [List.setSlice!_getElem?_middle _ _ _ _ (by simp only [List.length_map]; omega), ← List.getD_eq_getElem?_getD, h3 _ (by omega),
        show starts l + c l + (i - (starts l + c l)) = i by omega, show c l + (i - (starts l + c l)) = i - starts l by omega]
    · next y =>
      rw [List.setSlice!_getElem?_same _ _ _ _ (by simp only [List.length_map]; omega), add_zero, List.getD_eq_getElem?_getD]
/-- A lane whose next k values are 0 may count them as added. -/
theorem Added.skip {L : Laws I m} {n count starts adds d base c into left all} (s : Added L n count starts adds d base c into left all)
    {l k : ℕ} (hl : l < n) (hk : c l + k ≤ count) (hz : ∀ j < k, d l (c l + j) = 0) (rest : Usize) (hr : rest.val = count - c l - k)
    {all' : ℕ} (ha : all' + k = all) :
    Added L n count starts adds d base (Function.update c l (c l + k)) into (left.set l rest) all' := by
  have up := sum_update hl c hk
  have s3 := s.len
  refine ⟨fun x hx => ?_, by simp [s3], fun x hx => ?_, by have := s.all; omega, s.size, s.good, fun i hi' => ?_⟩
  · by_cases y : x = l
    · subst y; rwa [Function.update_self]
    · rw [Function.update_of_ne y]; exact s.le x hx
  · by_cases y : x = l
    · subst y; rw [Function.update_self, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; omega
    · rw [Function.update_of_ne y, ← s.left x hx]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm y)]
  · rw [addedAt_update hl, ← add_assoc, ← s.val i hi']
    split
    · next y => rw [show i - starts l = c l + (i - (starts l + c l)) by omega, hz _ (by omega), mul_zero, add_zero]
    · rw [add_zero]
theorem getD_slice {R : Type} [Zero R] (f : F → R) (v : List F) {a b j : ℕ} (h : a + j < b) :
    ((v.slice a b).map f).getD j 0 = (v.map f).getD (a + j) 0 := by
  simp only [List.slice, List.getD_eq_getElem?_getD, List.map_take, List.map_drop]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
theorem getD_take_cast (v : List ℕ) {k j : ℕ} (h : j < k) : ((v.map Nat.cast).take k).getD j (0 : ZMod m) = (v.getD j 0 : ℕ) := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt h, List.getElem?_map]
  cases v[j]? <;> simp

set_option maxHeartbeats 600000 in
theorem round_lanes (L : Laws I m) (z : Sizes m bits w) (n count room : Usize) (starts : Slice Usize) (adds : Slice Bool)
    (d : ℕ → ℕ → ZMod m) (base : List F) (c c' : ℕ → ℕ) (words : Slice U64) (t : ℕ → Xof) (last : Bool) (hn : n.val ≤ 4)
    (hs : n.val ≤ starts.val.length) (ha : n.val ≤ adds.val.length) (hi : ∀ l < n.val, starts.val[l]!.val + count.val ≤ base.length)
    (hw : words.val.length = 204) (h : ∀ j < 204, words.val[j]!.val = wordOfFour t j)
    (hc : ∀ l < n.val, let v := (t l).vals' m bits w (min (17 * (24 / w)) room.val)
      c' l = (if last then count.val else c l + min v.length (count.val - c l)) ∧
        ∀ j, c l + j < c' l → d l (c l + j) = (v.getD j 0 : ℕ))
    (into : Slice F) (left : alloc.vec.Vec Usize) (all : Usize) (kept : Slice F) (hk : kept.val.length = 17 * (24 / w))
    (h0 : Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base c into.val left.val all.val) :
    hash.draws_into_loop0_loop0 I ⟨0#usize, n⟩ count into starts adds room left all words kept last ⦃ r =>
      r.2.2.2.val.length = kept.val.length ∧
        Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base c' r.1.val r.2.1.val r.2.2.1.val ⦄ := by
  unfold hash.draws_into_loop0_loop0
  refine Turns.span_loop _ (fun k (r : Slice F × alloc.vec.Vec Usize × Usize × Slice F) => r.2.2.2.val.length = kept.val.length ∧
    Added L n.val count.val (starts.val[·]!.val) (adds.val[·]!) d base (fun l => if l < k then c' l else c l) r.1.val r.2.1.val
      r.2.2.1.val) _ _ _ _ (Nat.zero_le _) ⟨rfl, h0⟩ ?_ ?_
  · rintro l it it' ⟨into, left, all, kp⟩ hl e ⟨k0, s⟩
    dsimp only at k0 s
    obtain ⟨c1, c3⟩ := hc l.val hl
    have s1 := s.le l.val hl
    have s2 := s.left l.val hl
    have s3 := s.len
    have s4 := s.size
    have s5 := hi l.val hl
    rw [if_neg (lt_irrefl _)] at s1 s2
    have := into.property
    simp only [hash.draws_into_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (kept_of_spec L z words t l room kp (by omega) hw h (k0.trans hk)) ?_
    rintro ⟨held, kp'⟩ ⟨k1, k2, k3, k4⟩
    rw [k0, hk] at k1 k2 k4
    generalize (t l.val).vals' m bits w (min (17 * (24 / w)) room.val) = v at *
    dsimp only at k1 k2 k3 k4
    have k5 : held.val ≤ kp'.val.length := by have := congrArg List.length k4; simp at this; omega
    step as ⟨due, hd⟩
    have ed : due.val = count.val - c l.val := by rw [hd, ← s2, getElem!_pos]
    refine spec_bind (Pₘ := fun x : Usize => x.val = min held.val due.val) (by split <;> rw [spec_ok] <;> scalar_tac) fun tk ht => ?_
    step as ⟨st, hst⟩
    have es : starts.val[l.val]!.val = st.val := by rw [hst, getElem!_pos]
    step as ⟨i1, h1⟩
    step as ⟨fr, hfr⟩
    step as ⟨i2, h2⟩
    step as ⟨o, back, o1, o2, o3⟩
    step as ⟨s1', e1, e2⟩
    step as ⟨b, hb⟩
    have eb : adds.val[l.val]! = b := by rw [hb, getElem!_pos]
    have e1' : s1'.val = (kp'.val.take held.val).take tk.val := by rw [e1, List.take_take, min_eq_left (by omega)]; simp [List.slice]
    refine spec_bind (add_spec L o s1' b (by scalar_tac) (fun x hx => s.good x ?_) fun x hx => k3 x (List.mem_of_mem_take (e1' ▸ hx)))
      fun s2' ⟨a1, a2, a3⟩ => ?_
    · rw [o1] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    step as ⟨i3, h3⟩
    have hv : held.val = v.length := by have := congrArg List.length k4; simp at this; omega
    have c0 : c l.val + tk.val ≤ c' l.val ∧ c' l.val ≤ count.val := by rw [c1]; split <;> omega
    refine spec_bind (Pₘ := fun x : Usize => x.val = count.val - c' l.val) ?_ fun rest hr => ?_
    · unfold hash.owed
      rw [c1]
      split
      · exact (spec_ok _).2 (by simp)
      · exact (spec_ok _).2 (by omega)
    step as ⟨_, back1, _, b1⟩
    step as ⟨i4, h4⟩
    have up := s.due hl
    rw [if_neg (lt_irrefl _)] at up
    step as ⟨all', hall⟩
    have lo : o.val.length = tk.val := by scalar_tac
    have := s.step hl (k := tk.val) (by rw [if_neg (lt_irrefl _)]; omega) s5 s2'.val (a1.trans lo) a2 (fun j hj => ?_) i3
      (by rw [if_neg (lt_irrefl _)]; omega) (all' := all.val - tk.val) (by omega)
    · rw [if_neg (lt_irrefl _)] at this
      have := this.skip hl (k := c' l.val - (c l.val + tk.val)) (by rw [Function.update_self]; omega) (fun j hj => by
        rw [Function.update_self, Nat.add_assoc, c3 _ (by omega), List.getD_eq_default _ _ (by omega), Nat.cast_zero]) rest
        (by rw [Function.update_self]; omega) (all' := all'.val) (by omega)
      refine ⟨_, rfl, k1.trans hk.symm, ?_⟩
      dsimp only
      rw [o3, b1, Slice.setSlice!_val, alloc.vec.Vec.set_val_eq, show fr.val = starts.val[l.val]!.val + c l.val by omega]
      rw [List.set_set] at this
      refine this.congr fun x _ => ?_
      by_cases y : x = l.val
      · subst y; rw [Function.update_self, Function.update_self, if_pos (Nat.lt_succ_self _)]; omega
      · rw [Function.update_of_ne y, Function.update_of_ne y]; exact if_congr (by omega) rfl rfl
    · rw [if_neg (lt_irrefl _), a3, o1, e1', List.map_take, k4, c3 _ (by omega), eb,
        show starts.val[l.val]!.val + c l.val = fr.val by omega, getD_slice _ _ (by omega), getD_take_cast _ hj]
  · rintro it it' ⟨into, left, all, kp⟩ e ⟨k0, s⟩
    simp only [hash.draws_into_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, k0, s.congr fun l hl => (if_pos hl).symm⟩
end Refine.Helped
