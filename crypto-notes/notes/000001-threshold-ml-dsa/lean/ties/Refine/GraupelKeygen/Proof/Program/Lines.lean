import Refine.GraupelKeygen.Proof.Program.Sites
/-! # The calls that open a line -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' p'' : program.Program} {ls ms ms' : List Line} {l : Line} {h c d d' n : ℕ}
  {u v r r' : program.Wires} {X Y : ℕ → Val} {a b : ℕ → ℕ}

theorem before_succ (hn : 4 ≤ n) : before (n + 1) = before n ++ rounds n := by
  rw [before, before, show n + 1 - 4 = (n - 4) + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 4 + (n - 4) = n by omega]
theorem before_prefix (hn : n ≤ 18) : before n <+: order := by
  refine ⟨(List.range' (4 + (n - 4)) (14 - (n - 4))).flatMap rounds, ?_⟩
  rw [before, order, ← List.flatMap_append, List.range'_append_1, show n - 4 + (14 - (n - 4)) = 14 by omega]
theorem before_last : before 18 = order := rfl
theorem not_mem_of (hp : ls ++ [l] <+: order) : l ∉ ls := fun m =>
  (List.nodup_append.1 (hp.sublist.nodup order_nodup)).2.2 l m l (List.mem_singleton_self l) rfl
theorem takeWhile_eq (hp : ls ++ [l] <+: order) : order.takeWhile (· ≠ l) = ls := by
  have n := not_mem_of hp
  obtain ⟨t, e⟩ := hp
  rw [← e, List.append_assoc, List.takeWhile_append_of_pos fun x hx => by simpa using fun h : x = l => n (h ▸ hx)]
  simp
theorem start_eq (hp : ls ++ [l] <+: order) : l.start = shown.length + total ls := by rw [Line.start, takeWhile_eq hp, total]
theorem blind_eq (hp : ls ++ [l] <+: order) : l.blind = 163464 + total (ls.filter Line.Squares) := by
  rw [Line.blind, takeWhile_eq hp, total]
theorem start_le (hp : ls <+: order) (hl : l ∈ ls) : l.start + l.len ≤ shown.length + total ls := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hl
  rw [start_eq (ls := x) ((show x ++ [l] <+: x ++ l :: y from ⟨y, by simp⟩).trans hp)]
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
theorem forms_length (V) (ls) : (forms V ls).length = total ls := by
  simp [forms, total, List.length_flatMap]
theorem forms_append (V) (ls ms) : forms V (ls ++ ms) = forms V ls ++ forms V ms := List.flatMap_append
theorem St.one (s : St R p ls h c) : oneAt p = Layout.one := by
  rw [oneAt, s.layout.cts_eq, s.layout.pairs_len, pairs_len, Layout.one]
theorem St.unit (s : St R p ls h c) : Prog.unit p = Program.unit := by rw [Prog.unit, s.one]; rfl
theorem St.count (s : St R p ls h c) : p.count.val = shown.length + total ls := by
  rw [← s.good.toFormed.opens_length, s.opens, List.length_append, List.length_map, forms_length]
theorem St.room (s : St R p ls h c) (hc : c + d < 2 ^ 31) : Room p d := by have := s.size; unfold Room; omega
theorem St.weaken (s : St R p ls h c) (hc : c ≤ d) : St R p ls h d := { s with size := s.size.trans hc }
theorem St.quiet (s : St R p ls h c) (q : Quiet R p p' d) : Go R p p' ls [] h c d := by
  refine ⟨q.toLater, q.good, q.layout ▸ s.layout, ?_, fun x hx => ?_, q.same ▸ s.heard, q.size.trans (by have := s.size; omega)⟩
  · rw [q.opens, s.opens]; simp
  · simpa using s.used x ((q.used x hx).resolve_right id)
theorem Go.refl (s : St R p ls h c) : Go R p p ls [] h c 0 := ⟨Later.refl R p, by simpa using s⟩
theorem Go.trans (g : Go R p p' ls ms h c d) (g' : Go R p' p'' (ls ++ ms) ms' h (c + d) d') :
    Go R p p'' ls (ms ++ ms') h c (d + d') :=
  ⟨g.later.trans g'.later, by simpa only [List.append_assoc, Nat.add_assoc] using g'.st⟩
theorem Go.weaken (g : Go R p p' ls ms h c d) (hd : d ≤ d') : Go R p p' ls ms h c d' := ⟨g.later, g.st.weaken (by omega)⟩
theorem Go.st0 (g : Go R p p' ls [] h c d) : St R p' ls h (c + d) := by simpa using g.st
/-- Wires at places of ciphertexts or pairs denote these places, and do not wait. -/
theorem St.base (s : St R p ls h c) (hu : At p u n a) (lt : ∀ i < n, a i ≤ Layout.one) :
    Has R p u n (fun i => cell (a i)) ∧ Rdys p u := hu.base s.good.toFormed fun i hi => s.one ▸ lt i hi
theorem St.unused (s : St R p ls h c) (hp : ls ++ [l] <+: order) (hr : At p r l.len a) (hm : ∀ i < l.len, l.mask i = some (a i)) :
    Unused p r l.len a := by
  have m : l ∈ order := hp.subset (by simp)
  refine ⟨hr, fun i hi => s.layout.cts_eq ▸ (once l m i hi _ (hm i hi)).1, fun i hi u => ?_, fun i hi j hj e => ?_⟩
  · obtain ⟨k, hk, j, hj, e⟩ := s.used _ u
    obtain ⟨rfl, -⟩ := (once l m i hi _ (hm i hi)).2.2 k (hp.subset (List.mem_append_left _ hk)) j hj e
    exact not_mem_of hp hk
  · exact ((once l m j hj _ (hm j hj)).2.2 l m i hi (e ▸ hm i hi)).2
theorem St.step (s : St R p ls h c) {m : Set ℕ}
    (t : Prog.Step R p p' d ((List.range l.len).map fun i => value R.vals l i - (l.mask i).elim 0 cell) m)
    (hm : ∀ x ∈ m, ∃ i < l.len, l.mask i = some x) : Go R p p' ls [l] h c d := by
  refine ⟨t.toLater, t.good, t.layout ▸ s.layout, ?_, fun x hx => ?_, t.same ▸ s.heard, t.size.trans (by have := s.size; omega)⟩
  · rw [t.opens, s.opens, forms_append, List.append_assoc]; simp [forms]
  · rcases t.used x hx with u | u
    · obtain ⟨y, hy, z⟩ := s.used x u; exact ⟨y, List.mem_append_left _ hy, z⟩
    · exact ⟨l, by simp, hm x u⟩
/-- The same for a step that opens A less the masks a. -/
theorem St.masked (s : St R p ls h c) {A : ℕ → Val} (t : Prog.Step R p p' d ((List.range l.len).map fun i => A i - Prog.cell (a i))
    (upTo l.len a)) (hA : ∀ i < l.len, value R.vals l i = A i) (hm : ∀ i < l.len, l.mask i = some (a i)) :
    Go R p p' ls [l] h c d := by
  refine s.step (m := upTo l.len a) ?_ ?_
  · rwa [List.map_congr_left fun i hi => by rw [hA i (List.mem_range.1 hi), hm i (List.mem_range.1 hi)]]
  · rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, hm i hi⟩
theorem squares_mask (sq : l.Squares) (i : ℕ) : l.mask i = some (free (l.blind + i)) := by
  cases l <;> first | rfl | cases sq
theorem blind_le : ∀ l ∈ order, l.Squares → l.blind + l.len ≤ 347409 := by decide +kernel
theorem squares_joined (hp : ls ++ [l] <+: order) (sq : l.Squares) : Joined 95 pairs l.len (fun i => free (l.blind + i))
    (fun i => free (l.blind + i)) fun i => prod (free (l.blind + i)) (free (l.blind + i)) :=
  (joined_of fun i hi => meets_free (by have := blind_le l (hp.subset (by simp)) sq; omega)).1

variable [graupel_keygen.Ext] (s : St R p ls h c)
include s
theorem told_spec {x : Usize} {i : ℕ} (e : x.val = l.start + i) (back : l.start + i < shown.length + h) :
    p.opened x ⦃ y => Word y (told R.vals l i) ⦄ := by
  rw [told, ← e]; exact opened_spec s.good.toFormed (by rw [s.heard]; omega)
theorem opened_square {x : Usize} (hx : Source x.val) :
    p.layout.square x ⦃ w => p.opened_product w ⦃ y => Word y (sq R.vals x.val) ⦄ ⦄ := by
  obtain ⟨⟨j, -, hj, -, e⟩, -⟩ := meets_source hx
  refine spec_mono (square_spec s.layout hj) fun w hw => ?_
  exact opened_product_spec s.good.toFormed s.layout (by rw [s.heard]; omega) (by rw [source_shown hx, hw, e])
variable (hp : ls ++ [l] <+: order)
include hp
theorem show_line (bare : ∀ i, l.mask i = none) (hv : Has R p v l.len (value R.vals l)) (rdy : Rdys p v)
    (hc : c + (l.len + 1) < 2 ^ 31) :
    p.open v ⦃ y => Go R p y.2 ls [l] h c (l.len + 1) ∧ y.1.first.val = l.start ∧ y.1.step.val = 1 ⦄ := by
  refine spec_mono (open_spec s.good hv rdy (s.room hc)) fun y ⟨t, f, o⟩ =>
    ⟨s.step (m := ∅) ?_ (by simp), by rw [f, s.count, start_eq hp], o⟩
  simpa [bare] using t
theorem masked_line (hv : Has R p v l.len (value R.vals l)) (rdy : Rdys p v) (hr : At p r l.len a)
    (hm : ∀ i < l.len, l.mask i = some (a i)) (hc : c + (2 * l.len + 4) < 2 ^ 31) :
    p.open_masked v r ⦃ y => Go R p y.2 ls [l] h c (2 * l.len + 4) ∧ y.1.first.val = l.start ∧ y.1.step.val = 1 ⦄ :=
  spec_mono (open_masked_spec s.good hv rdy (s.unused hp hr hm) (s.room hc)) fun y ⟨t, f, o⟩ =>
    ⟨s.masked t (fun _ _ => rfl) hm, by rw [f, s.count, start_eq hp], o⟩
theorem square_line (sq : l.Squares) (hv : Has R p v l.len (value R.vals l)) (rdy : Rdys p v)
    (hr : At p r l.len fun i => free (l.blind + i)) (hc : c + (4 * l.len + 9) < 2 ^ 31) :
    p.square v r ⦃ y => Go R p y.2 ls [l] h c (4 * l.len + 9) ∧ Has R y.2 y.1 l.len (square R.vals l) ⦄ :=
  spec_mono (square_call s.good s.layout hv rdy (s.unused hp hr fun i _ => squares_mask sq i) (squares_joined hp sq) (s.room hc))
    fun y ⟨t, w⟩ => ⟨s.masked t (fun _ _ => rfl) fun i _ => squares_mask sq i, w.congr fun i _ => by
      simp only [s.count, s.unit, ← start_eq hp]; rfl⟩
theorem and_line (sq : l.Squares) (hu : Has R p u l.len X) (hv : Has R p v l.len Y) (ru : Rdys p u) (rv : Rdys p v)
    (hX : ∀ i < l.len, value R.vals l i = X i + Y i) (hr : At p r l.len fun i => free (l.blind + i))
    (hc : c + (6 * l.len + 16) < 2 ^ 31) :
    p.and u v r ⦃ y => Go R p y.2 ls [l] h c (6 * l.len + 16) ∧ Has R y.2 y.1 l.len fun i => both R.vals l i (X i) (Y i) ⦄ :=
  spec_mono (and_call s.good s.layout hu hv ru rv (s.unused hp hr fun i _ => squares_mask sq i) (squares_joined hp sq) (s.room hc))
    fun y ⟨t, w⟩ => ⟨s.masked (A := fun i => X i + Y i) t hX fun i _ => squares_mask sq i, w.congr fun i _ => by
      simp only [s.count, s.unit, ← start_eq hp]; rfl⟩
theorem product_line {t : ℕ} (hl : l.len = n * 2) (ht : t + n ≤ 343680)
    (hm : ∀ i < l.len, l.mask i = some (twin (t + i / 2) (i % 2))) (hu : Has R p u n X) (hv : Has R p v n Y)
    (ru : Rdys p u) (rv : Rdys p v) (hX : ∀ i < n, value R.vals l (2 * i) = X i ∧ value R.vals l (2 * i + 1) = Y i)
    (hr : At p r n fun i => twin (t + i) 0) (hr' : At p r' n fun i => twin (t + i) 1) (hc : c + (8 * n + 14) < 2 ^ 31) :
    p.product u v r r' ⦃ y => Go R p y.2 ls [l] h c (8 * n + 14) ∧ Has R y.2 y.1 n fun i => times R.vals l (t + i) i ⦄ := by
  have m : l ∈ order := hp.subset (by simp)
  have at' (e : ℕ) (he : e < 2) (i) (hi : i < n) : l.mask (2 * i + e) = some (twin (t + i) e) := by
    rw [hm _ (by omega), show (2 * i + e) / 2 = i by omega, show (2 * i + e) % 2 = e by omega]
  have un (e : ℕ) (he : e < 2) {w} (hw : At p w n fun i => twin (t + i) e) : Unused p w n fun i => twin (t + i) e := by
    refine ⟨hw, fun i hi => s.layout.cts_eq ▸ (twin_lt (by omega) he).trans (by norm_num), fun i hi u => ?_,
      fun i hi j hj e => by have := (twin_inj he he e).1; omega⟩
    obtain ⟨k, hk, j, hj, e'⟩ := s.used _ u
    obtain ⟨rfl, -⟩ := (once l m _ (by omega) _ (at' e he i hi)).2.2 k (hp.subset (List.mem_append_left _ hk)) j hj e'
    exact not_mem_of hp hk
  refine spec_mono (product_call s.good s.layout hu hv ru rv (un 0 (by omega) hr) (un 1 (by omega) hr')
    (fun i _ j _ e => by have := (twin_inj (by omega) (by omega) e).2; omega)
    (joined_of fun i hi => meets_twin (by omega)).1 (s.room hc)) fun y ⟨q, w⟩ =>
      ⟨s.step (m := (upTo n fun i => twin (t + i) 0) ∪ upTo n fun i => twin (t + i) 1) ?_ ?_, w.congr fun i _ => ?_⟩
  · rw [hl, List.map_congr_left (g := fun i => if i % 2 = 0 then X (i / 2) - Prog.cell (twin (t + i / 2) 0)
      else Y (i / 2) - Prog.cell (twin (t + i / 2) 1)) fun i hi => ?_]
    · exact q
    have hi := List.mem_range.1 hi
    have x := hX (i / 2) (by omega)
    rw [hm i (hl ▸ hi)]
    split_ifs with c
    · rw [← x.1, c, show 2 * (i / 2) = i by omega]; rfl
    · rw [← x.2, show i % 2 = 1 by omega, show 2 * (i / 2) + 1 = i by omega]; rfl
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    exacts [⟨2 * i + 0, by omega, at' 0 (by omega) i hi⟩, ⟨2 * i + 1, by omega, at' 1 (by omega) i hi⟩]
  · simp only [s.count, s.unit, ← start_eq hp, times, told, Nat.add_assoc]; rfl
omit hp in
/-- One step of thinning. -/
theorem thin_spec {j : ℕ} (hp : ls ++ [.thin j] <+: order) (hj : j < 3) {t} (ht : ThinIs R p t j)
    (hv : Has R p v 61440 (sk R.vals j)) (rdy : Rdys p v) (hc : c + 2 ^ 19 < 2 ^ 31) :
    graupel_keygen.program.Thinning.apply t p v ⦃ y => Go R p y.2 ls [.thin j] h c (2 ^ 19) ∧
      Has R y.2 y.1 61440 (sk R.vals (j + 1)) ⦄ := by
  unfold graupel_keygen.program.Thinning.apply
  have un := s.unused hp (l := .thin j) ht.masks fun _ _ => rfl
  refine spec_bind (times_sign_call s.good s.layout ht.sources ht.inverses hv rdy un
    (joined_of fun i hi => meets_twin (show 159360 + 61440 * j + i < 343680 by omega)).1 (s.room (by omega))) ?_
  rintro ⟨w, q⟩ ⟨t, hw⟩
  have g := s.masked (l := .thin j) t (fun _ _ => rfl) fun _ _ => rfl
  simp only [Std.uncurry_apply_pair]
  refine spec_bind half_spec fun f hf => spec_bind half_spec fun f' hf' => ?_
  refine spec_mono (combine_spec g.st.good (hv.mono g.later) hw hf hf' (g.st.room (by omega))) fun y ⟨q', hy, _⟩ =>
    ⟨by simpa using (g.trans (g.st.quiet q')).weaken (by norm_num), hy.congr fun i _ => ?_⟩
  simp only [s.count, ← start_eq hp]; rfl
end Refine.GraupelKeygen.Program
