import NistP.Small.Aeneas.Extra.BatchBase
/-! # The runs PIECES, ROW and JOIN on the crate's memory -/
namespace NistP.Small.Aeneas.Band
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch Dump
variable {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {words : Slice U64}

def pairItems (c x y n h : ℕ) : List Item := (List.range n).flatMap fun j => [.element (x + j) c (h + 2 * j), .element (y + j) 1 (h + 2 * j + 1)]

theorem in_pairs {m ι c x y h} {l : List (C.F × C.F)} (e : Els K m c x y l) (q : Pairs ι h l) : ∀ a ∈ pairItems c x y l.length h, In K m ι a := by
  simp only [pairItems, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons, In]
  exact fun j hj => ⟨by rw [(q j hj).1]; simpa using (e j hj).1, by rw [(q j hj).2]; simpa using (e j hj).2, nofun⟩

theorem out_both {m c x y h} : ∀ n {v}, Out K m (pairItems c x y n h) v → ∃ l : List (C.F × C.F), l.length = n ∧ v = listed l ∧ Els K m c x y l := by
  suffices H : ∀ n s {v}, Out K m ((List.range' s n).flatMap fun j => [.element (x + j) c (h + 2 * j), .element (y + j) 1 (h + 2 * j + 1)]) v →
      ∃ l : List (C.F × C.F), l.length = n ∧ v = listed l ∧ Els K m c (x + s) (y + s) l from fun n v o => H n 0 (by rwa [pairItems, List.range_eq_range'] at o)
  intro n
  induction n with
  | zero => exact fun _ _ o => ⟨[], rfl, o, nofun⟩
  | succ n ih =>
    rintro s _ ⟨a, _, rfl, ea, b, _, rfl, eb, o⟩
    obtain ⟨l, n, rfl, e⟩ := ih _ o
    refine ⟨(a, b) :: l, by simp [n], rfl, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨ea, eb⟩
    | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1, List.getElem_cons_succ] using e j (by simpa using hj)

omit [Routines] in
theorem listed_inj : ∀ {a b : List (C.F × C.F)}, listed a = listed b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [listed, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    rw [Prod.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2.1), listed_inj h.2.2]

theorem _root_.NistP.Small.Aeneas.Same.atB {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') {c e v} (x : El K m c e v) {a} (ha : a ∈ kp) (q : K.D.cells a = K.D.form.element e := by rfl) : El K m' c e v :=
  h.el (fun _ hc => List.mem_flatMap.2 ⟨a, ha, q ▸ hc⟩) x
theorem _root_.NistP.Small.Aeneas.Same.sumB {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') (hx : summed K.D ⊆ kp) {v E} (x : Summed K m v E) : Summed K m' v E :=
  ⟨h.atB x.1 (hx (a := .element 2 2 20) (by simp [summed, Dump.result])), h.atB x.2.1 (hx (a := .element 3 1 21) (by simp [summed, Dump.result])), h.atB x.2.2.1 (hx (a := .element 4 (tight K.D) 22) (by simp [summed, Dump.result])), h.atB x.2.2.2 (hx (a := .element 5 (tight K.D) 23) (by simp [summed, Dump.result]))⟩
theorem in_both {m ι off met} (h : Flagged K m off met) : ∀ x ∈ Dump.both, In K m ι x := by
  simp only [Dump.both, List.forall_mem_cons, In]; exact ⟨Nat.cast_zero (R := C.F) ▸ h.zero, Nat.cast_one (R := C.F) ▸ h.one, nofun⟩
theorem _root_.NistP.Small.Aeneas.Same.elsB {kp : List Item} {m m'} (h : Same (kp.flatMap K.D.cells) m m') {c x y n i l} (s : pairItems c x y n i ⊆ kp) (le : l.length ≤ n) (e : Els K m c x y l) : Els K m' c x y l := fun j hj =>
  have q := fun a ha => s (List.mem_flatMap.2 ⟨j, List.mem_range.2 (hj.trans_le le), (ha : a ∈ _)⟩)
  ⟨h.atB (e j hj).1 (q _ (.head _)), h.atB (e j hj).2 (q _ (.tail _ (.head _)))⟩

/-- The inputs from 1000 and 2000 on are the pairs a and b. -/
def rowed (l : List (ℕ × List ℕ)) (a b : List (C.F × C.F)) : ℕ → List ℕ := laid l fun h => if h < 2000 then (listed a).getD (h - 1000) [0] else (listed b).getD (h - 2000) [0]
omit [Routines] in
theorem rowed_pairs {l : List (ℕ × List ℕ)} (hl : ∀ e ∈ l, e.1 < 1000) (a b : List (C.F × C.F)) (le : a.length < 500) : Pairs (rowed l a b) 1000 a ∧ Pairs (rowed l a b) 2000 b := by
  have n (h) (hh : 1000 ≤ h) : l.lookup h = none := List.lookup_eq_none_iff.2 fun e m => by have := hl e m; simp; omega
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩ <;> rw [rowed, laid, n _ (by omega), Option.getD_none]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left]; exact (listed_get hj).1
  · rw [if_pos (by omega), add_assoc, Nat.add_sub_cancel_left]; exact (listed_get hj).2
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact (listed_get hj).1
  · rw [if_neg (by omega), add_assoc, Nat.add_sub_cancel_left]; exact (listed_get hj).2

variable (k : Kitted K L p words) {m : machine.Memory} {j : Usize} {off met E : C.F} {v : C.F × C.F}
include k

/-- A run without strings, by its items -/
theorem band_step {i} (hi : i ∈ [57, 58, 59]) (hj : j.val + 42 = i) {bef aft kp} (e : Itemized K.D (K.D.run i) bef aft kp []) (z : (K.D.run i).in0 = 0 ∧ (K.D.run i).in1 = 0 ∧ (K.D.run i).out = 0)
    (ι : ℕ → List ℕ) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m ι x) (hm : Meets C K.D.consts ι i) :
    curve.public.Plan.step p words j m ⦃ y => Same (kp.flatMap K.D.cells) m y ∧ Constant K.D y K.free ∧ ∃ b v, Out K y aft v ∧ Says C K.D.consts ι i (st b :: v) ⦄ := by
  have pe : (K.D.run i).prog = K.D.extras.getD j.val [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> [rw [show j.val = 15 by omega]; rw [show j.val = 16 by omega]; rw [show j.val = 17 by omega]] <;>
      (show (batches K.D).getD _ [] = _; unfold batches; dsimp only; split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_take])
  have ne : (K.D.run i).prog ≠ [] := by
    rw [pe]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact (k.filled _ (List.mem_range'_1.2 (by omega))).resolve_right (by omega)
  unfold curve.public.Plan.step
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (batch_items k.fine k.plan (k.further.runs i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> decide)) (by simp at hi; omega) pe ne e ι hc
    (z.1.le.trans (Nat.zero_le _)) (z.2.1.le.trans (Nat.zero_le _)) (by rw [z.2.2]; rfl) hb nofun hm) fun ⟨b, y, o⟩ ⟨l, s, c, v, ov, sy⟩ => ?_
  rw [show o.val = [] from List.eq_nil_of_length_eq_zero l] at sy
  exact (spec_ok _).2 ⟨s, c, b, v, ov, sy⟩

theorem pieces_run (hj : j.val = 15) (h : Flagged K m off met) (s : Summed K m v E) {l} (ll : l.length ≤ strip K.D.consts) (e : Els K m K.D.form.entryClass 32 (32 + strip K.D.consts) l) :
    curve.public.Plan.step p words j m ⦃ y => Flagged K y off met ∧ Summed K y v E ∧ Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) l ∧
      ∀ i < strip K.D.consts, dig y i = if i < 48 then digitAt 48 0 6 (slotOf m 17) i else digitAt (strip K.D.consts - 48) 0 6 (slotOf m 18) (i - 48) ⦄ := by
  have ge : 48 ≤ strip K.D.consts := by unfold strip stripOf; split <;> decide
  refine spec_mono (band_step k (i := 57) (by decide) (by omega) (bef := [.number 0, .number 1]) (aft := [.digits (strip K.D.consts)])
    (kp := .element 12 1 30 :: .element 13 1 31 :: Dump.both ++ summed K.D ++ pairItems K.D.form.entryClass 32 (32 + strip K.D.consts) (strip K.D.consts) 1000) ⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩ ⟨rfl, rfl, rfl⟩
    (laid [(10, [slotOf m 17]), (11, [slotOf m 18])] fun _ => []) h.constant (by simp [In, laid, List.lookup]) fun h => nomatch h [] _ _ rfl rfl) ?_
  rintro y ⟨a, c, b, _, ⟨_, rfl, rfl⟩, sy⟩
  have sy := (List.cons.inj (sy _ _ rfl rfl)).2
  refine ⟨⟨c, a.atB h.zero (a := .fixed 0 0) (by simp [Dump.both]), a.atB h.one (a := .fixed 1 1) (by simp [Dump.both]), a.atB h.off (.head _), a.atB h.met (.tail _ (.head _))⟩,
    a.sumB (by intro _ h; simp [h]) s, a.elsB (List.subset_append_right ..) ll e, fun i hi => ?_⟩
  have := congrArg (·[i]?) sy
  change _ = (List.map _ (_ ++ List.map (digitAt (strip K.D.consts - 48) 0 6 _) (List.range (strip K.D.consts - 48))))[i]? at this
  by_cases c : i < 48
  · simpa [hi, c, List.getElem?_append_left] using this
  · simpa [hi, c, List.getElem?_append, show i - 48 < strip K.D.consts - 48 by omega] using this

theorem row_run (hj : j.val = 16) (h : Flagged K m off met) (s : Summed K m v E) {a b} (la : a.length = strip K.D.consts) (lb : b.length = strip K.D.consts)
    (ea : Els K m K.D.form.entryClass 32 (32 + strip K.D.consts) a) (eb : Els K m (tight K.D) (32 + 2 * strip K.D.consts) (32 + 3 * strip K.D.consts) b) :
    curve.public.Plan.step p words j m ⦃ y => ∃ z l, Flagged K y off (met * z) ∧ Summed K y v E ∧ Els K y K.D.form.entryClass 32 (32 + strip K.D.consts) l ∧ l.length = strip K.D.consts ∧
      ∀ f g : ℕ → C.Point, Plain f (strip K.D.consts) a → Plain g (strip K.D.consts) b → z ≠ 0 → Plain (fun j => f j + g j) (strip K.D.consts) l ⦄ := by
  have le : strip K.D.consts ≤ 96 := by unfold strip stripOf; split <;> decide
  obtain ⟨pa, pb⟩ := rowed_pairs (l := [(31, [met.val])]) (by simp) a b (by omega)
  refine spec_mono (band_step k (i := 58) (by decide) (by omega)
    (bef := .element 13 1 31 :: pairItems K.D.form.entryClass 32 (32 + strip K.D.consts) (strip K.D.consts) 1000 ++ pairItems (tight K.D) (32 + 2 * strip K.D.consts) (32 + 3 * strip K.D.consts) (strip K.D.consts) 2000)
    (aft := .element 13 1 31 :: pairItems K.D.form.entryClass 32 (32 + strip K.D.consts) (strip K.D.consts) 1000) (kp := .element 12 1 30 :: Dump.both ++ summed K.D) ⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩ ⟨rfl, rfl, rfl⟩
    (rowed [(31, [met.val])] a b) h.constant (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by simpa [In, rowed, laid] using h.met, la ▸ in_pairs (la ▸ ea) pa⟩, lb ▸ in_pairs (lb ▸ eb) pb⟩)
    fun h => by obtain ⟨_, _, -, -, ⟨⟩⟩ := h [] met a b rfl la lb pa pb) ?_
  rintro y ⟨q, c, _, _, ⟨u, _, rfl, eu, o⟩, sy⟩
  obtain ⟨l, ll, rfl, el⟩ := out_both _ o
  obtain ⟨z, l', -, g, e⟩ := sy met a b rfl la lb pa pb
  simp only [List.cons.injEq, and_true] at e
  obtain rfl := listed_inj e.2.2
  obtain rfl : u = met * z := ZMod.val_injective _ e.2.1
  exact ⟨z, l, ⟨c, q.atB h.zero (a := .fixed 0 0) (by simp [Dump.both]), q.atB h.one (a := .fixed 1 1) (by simp [Dump.both]), q.atB h.off (.head _), eu⟩, q.sumB (by intro _ h; simp [h]) s, el, ll, g⟩

theorem join_run (hj : j.val = 17) (h : Flagged K m off met) (s : Summed K m v E) {l} (ll : l.length = strip K.D.consts) (e : Els K m K.D.form.entryClass 32 (32 + strip K.D.consts) l) :
    curve.public.Plan.step p words j m ⦃ y => ∃ v' E', Flagged K y off met ∧ Summed K y v' E' ∧
      ∀ (A : C.Point) f, Arrived A E v → Plain f (strip K.D.consts) l → Arrived (climb f (strip K.D.consts) A) E' v' ⦄ := by
  have le : strip K.D.consts ≤ 96 := by unfold strip stripOf; split <;> decide
  obtain ⟨pa, -⟩ := rowed_pairs (l := [(20, [v.1.val]), (21, [v.2.val]), (22, [(E ^ 2).val]), (23, [(E ^ 3).val])]) (by simp) l [] (by omega)
  refine spec_mono (band_step k (i := 59) (by decide) (by omega) (bef := Dump.both ++ summed K.D ++ pairItems K.D.form.entryClass 32 (32 + strip K.D.consts) (strip K.D.consts) 1000) (aft := summed K.D)
    (kp := .element 12 1 30 :: .element 13 1 31 :: Dump.both) ⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩ ⟨rfl, rfl, rfl⟩ (rowed _ l []) h.constant
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨in_both h, by simpa [summed, Dump.result, In, rowed, laid, List.lookup, Summed] using s⟩, ll ▸ in_pairs (ll ▸ e) pa⟩)
    fun h => by obtain ⟨_, _, -, ⟨⟩⟩ := h [] v E l ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ll pa) ?_
  rintro y ⟨q, c, _, _, ⟨a, _, rfl, ea, b, _, rfl, eb, d, _, rfl, ed, f, _, rfl, ef, rfl⟩, sy⟩
  obtain ⟨v', E', g, e⟩ := sy v E l ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ll pa
  obtain ⟨rfl, e, -⟩ : (a, b) = v' ∧ (d, f) = (E' ^ 2, E' ^ 3) ∧ True := by simpa only [List.cons.injEq] using listed_inj (a := [(a, b), (d, f)]) (List.cons.inj e).2
  cases e
  exact ⟨_, E', ⟨c, q.atB h.zero (a := .fixed 0 0) (by simp [Dump.both]), q.atB h.one (a := .fixed 1 1) (by simp [Dump.both]), q.atB h.off (.head _), q.atB h.met (.tail _ (.head _))⟩, ⟨ea, eb, ed, ef⟩, g⟩

end NistP.Small.Aeneas.Band
