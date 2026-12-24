import NistP.Small.Words.Format
import NistP.Small.Check.Groups
import NistP.Small.Ideal
import NistP.Arith.Link
/-! # From the arithmetic checker to lanes -/
namespace NistP.Small
variable [rt : Routines]
open Isa NistP.Arith NistP.SmallBase.Trace

def Group.Holds (x : List W) : Group → ℕ → Prop
  | .limbs pos at' most below, n => Class.Fits ⟨at', most, below⟩ (words x pos) ∧ wsum at' (words x pos) = n
  | .mask i, n => n = 0 ∧ x.getD i 0 = 0 ∨ n = 1 ∧ x.getD i 0 = -1

omit rt in
theorem dec0 (w : W) : dec 0 w = w.toNat := by have := w.isLt; unfold dec; omega

omit rt in
theorem fe_val {rs : Ranges} {x : List W} (c : ℤ) : ∀ (pos at' : List ℕ), (∀ i ∈ pos, i < vbase ∧ (rs.get i).lo = 0) →
    Fe.val rs x ((pos.zip at').map fun e => (e.1, c * 2 ^ e.2)) = c * wsum at' (words x pos)
  | [], _, _ => by simp [Fe.val, wsum, words]
  | _ :: _, [], _ => by simp [Fe.val, wsum]
  | i :: pos, a :: at', h => by
    have := fe_val (x := x) c pos at' fun j hj => h j (.tail _ hj)
    simp only [List.zip_cons_cons, List.map_cons, Fe.val, this, Ranges.int_lt _ _ (h i (.head _)).1, (h i (.head _)).2, dec0, wsum, words, List.sum_cons]
    push_cast; ring

omit rt in
theorem Group.val {rs x g n} (p : Group.plain rs g) (h : g.Holds x n) : Fe.val rs x (g.fe 1) = n := by
  cases g with
  | limbs pos at' most below =>
    simp only [Group.plain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at p
    rw [Group.fe, fe_val 1 _ _ p.2, h.2, one_mul]
  | mask i =>
    simp only [Group.plain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at p
    simp only [Group.fe, Fe.val, Ranges.int_lt _ _ p.1, p.2]
    rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> decide

omit rt in
theorem mem_zip_words {x : List W} {pos most : List ℕ} {e : ℕ × ℕ} (h : e ∈ pos.zip most) : (x.getD e.1 0, e.2) ∈ (words x pos).zip most := by
  rw [words, List.zip_map_left]; exact List.mem_map.2 ⟨e, h, rfl⟩

omit rt in
theorem in_range {I : Side} {gs x ns} (c : linkIn I gs) (h : List.Forall₂ (Group.Holds x) gs ns) :
    I.InRange x ∧ I.vals x = ns.map Nat.cast := by
  simp only [linkIn, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true, List.any_eq_true] at c
  obtain ⟨⟨⟨⟨⟨r, d⟩, e⟩, p⟩, w⟩, s⟩ := c
  have has : ∀ g ∈ gs, ∃ n, g.Holds x n := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨_, List.Forall₂.get h hi (h.length_eq ▸ hi)⟩
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by simp [r], by simp [d]⟩, ?_⟩
  · obtain ⟨g, hg, b⟩ := w a ha
    obtain ⟨n, hn⟩ := has g hg
    have p := p g hg
    cases g with
    | limbs pos at' most below =>
      simp only [Group.plain, Group.bounds, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at p b
      obtain ⟨y, hy, e, le⟩ := b
      have q := p.2 _ (List.of_mem_zip hy).1
      have := hn.1.2.1 _ (mem_zip_words hy)
      rw [← e, Ranges.int_lt _ _ q.1, q.2, dec0] at *
      simp only at this; omega
    | mask i =>
      simp only [Group.plain, Group.bounds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at p b
      rw [← b.1, Ranges.int_lt _ _ p.1, p.2] at *
      refine le_trans ?_ b.2
      rcases hn with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> decide
  · obtain ⟨g, hg, b⟩ := s a ha
    obtain ⟨n, hn⟩ := has g hg
    match g, b, hn, p g hg with
    | .limbs pos at' most (some B), b, hn, p =>
      simp only [Group.sum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at b
      have := hn.1.2.2 B rfl
      rw [b.1.1, Group.val p hn, ← hn.2]
      simp only at this; omega
  · rw [Side.vals, e, List.map_map]
    clear e w s has
    induction h with
    | nil => rfl
    | cons a _ ih => simp only [List.map_cons, Function.comp, Group.val (p _ (.head _)) a]; exact congrArg _ (ih fun g hg => p g (.tail _ hg))

omit rt in
theorem words_range {y : List W} {k : ℕ} {pos : List ℕ} (h : ∀ i ∈ pos, i < k) : words ((List.range k).map (y.getD · 0)) pos = words y pos :=
  List.map_congr_left fun i hi => by simp [h i hi]

omit rt in
theorem out_range {O : Side} {k c gs y} (l : linkOut O k c gs) (h : O.InRange y) :
    ∃ ms, List.Forall₂ (Group.Holds ((List.range k).map (y.getD · 0))) gs ms ∧ O.vals y = ms.map fun m : ℕ => c * m := by
  simp only [linkOut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at l
  rw [Side.vals, l.1]
  replace l := l.2
  induction gs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons g gs ih =>
    obtain ⟨ms, a, b⟩ := ih fun g hg => l g (.tail _ hg)
    match g, l g (.head _) with
    | .limbs pos at' most below, q =>
      simp only [Group.given, Group.plain, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at q
      obtain ⟨⟨⟨⟨⟨-, l2⟩, p⟩, lt⟩, w⟩, s⟩ := q
      refine ⟨wsum at' (words y pos) :: ms, .cons ⟨?_, by rw [words_range lt]⟩ a, by rw [List.map_cons, List.map_cons, b, Group.fe, fe_val c _ _ p]; rfl⟩
      rw [words_range lt]
      refine ⟨by simp [words, l2], fun e he => ?_, fun B hB => ?_⟩
      · rw [words, List.zip_map_left] at he
        obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        replace he : e ∈ pos.zip most := he'
        have := (y.getD e.1 0).isLt
        rcases w e he with w | ⟨⟨z, hz, e1⟩, w⟩
        · simp only [Prod.map, id]; omega
        · have q := p _ (List.of_mem_zip he).1
          have := h.1 z hz
          rw [e1, Ranges.int_lt _ _ q.1, q.2, dec0] at this
          simp only [Prod.map, id]; omega
      · obtain rfl : below = some B := hB
        simp only [Option.all_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at s
        obtain ⟨z, hz, e1, lt⟩ := s
        have := (h.2.1 z hz).2
        rw [e1, Group.fe, fe_val 1 _ _ p] at this
        simp only; omega

omit rt in
/-- Groups that hold ns go to groups that hold ms, with c·ms = g ns modulo m. -/
theorem through {m I O f P g} (h : Refines m I O f P g) {gs os k} {c : ℤ} (i : linkIn I gs) (o : linkOut O k c os) {x ns}
    (hx : List.Forall₂ (Group.Holds x) gs ns) : ∃ ms, List.Forall₂ (Group.Holds ((List.range k).map ((f x).getD · 0))) os ms ∧
      ms.map (fun n : ℕ => (c : ZMod m) * n) = g (ns.map Nat.cast) := by
  obtain ⟨r, v⟩ := in_range i hx
  obtain ⟨-, r', e⟩ := h x r
  obtain ⟨ms, a, b⟩ := out_range o r'
  exact ⟨ms, a, by simpa [Side.res, v, b, Function.comp_def] using e⟩

omit rt in
theorem wsum_number : ∀ (l : List W) (s : ℕ), wsum ((List.range' s l.length).map (64 * ·)) l = 2 ^ (64 * s) * number l
  | [], _ => by simp [wsum, number]
  | w :: l, s => by
    have := wsum_number l (s + 1)
    simp only [wsum, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.sum_cons, number] at this ⊢
    rw [this]; ring

omit rt in
theorem wsum_words (x : List W) (pos : List ℕ) : wsum ((List.range pos.length).map (64 * ·)) (words x pos) = number (words x pos) := by
  have := wsum_number (words x pos) 0
  simpa [words, List.range_eq_range'] using this

omit rt in
theorem word_le_number : ∀ (l : List W) (k : ℕ) (h : k < l.length), l[k].toNat * 2 ^ (64 * k) ≤ number l
  | w :: _, 0, _ => by simp [number]
  | w :: l, k + 1, h => by
    have := word_le_number l k (by simpa using h)
    simp only [List.getElem_cons_succ, number, mul_add, pow_add]
    rw [mul_one, ← mul_assoc, mul_comm _ (2 ^ 64)]
    exact (Nat.mul_le_mul_left _ this).trans (Nat.le_add_left ..)

omit rt in
theorem number_holds {x pos b} (h : number (words x pos) < b) : (Group.number pos b).Holds x (number (words x pos)) := by
  refine ⟨⟨by simp [words], fun e he => ?_, fun B hB => ?_⟩, wsum_words ..⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk : k < (words x pos).length := by simp at hk; omega
    have := word_le_number _ k hk
    have lt := ((words x pos)[k]).isLt
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact le_min (by omega) ((Nat.le_div_iff_mul_le (by positivity)).2 (by omega))
  · cases hB; exact (wsum_words x pos).symm ▸ h

omit rt in
theorem result_holds {y pos b n} (h : (Group.result pos b).Holds y n) : number (words y pos) = n ∧ ∀ B ∈ b, n < B :=
  ⟨(wsum_words ..).symm.trans h.2, fun B hB => h.2 ▸ h.1.2.2 B hB⟩

omit rt in
theorem through1 {m I O f P g} (h : Refines m I O f P g) {gs o k} {c : ℤ} (i : linkIn I gs) (l : linkOut O k c [o]) {x ns}
    (hx : List.Forall₂ (Group.Holds x) gs ns) : ∃ n, o.Holds ((List.range k).map ((f x).getD · 0)) n ∧ [(c : ZMod m) * n] = g (ns.map Nat.cast) := by
  obtain ⟨_, _ | ⟨t, _ | _⟩, e⟩ := through h i l hx
  exact ⟨_, t, e⟩

/-! ## Lanes -/

omit rt in
theorem Lane.named {p} {X : Format p} {D : Ideal} {x y name ins outs fx} (n : name ≠ "")
    (h : ∀ vs, List.Forall₂ (Arg.Holds X x) ins vs → D.pre name (vs.map (·.2)) → ∀ o ∈ outs, o.Holds X y vs ((D.fn name (vs.map (·.2))).getD · [])) :
    Lane.Holds X D x y ⟨name, ins, outs, fx⟩ := fun _ vs hv => by
  simp only [n, if_false]; exact fun pre => h vs hv (pre n)

omit rt in
theorem Lane.plain {p} {X : Format p} {D : Ideal} {x y ins outs fx}
    (h : ∀ vs, List.Forall₂ (Arg.Holds X x) ins vs → ∀ o ∈ outs, o.Holds X y vs ((D.fn "" []).getD · [])) :
    Lane.Holds X D x y ⟨"", ins, outs, fx⟩ := fun _ vs hv => by
  simp only [if_true]; exact fun _ => h vs hv

def Class.group (c : Class) (pos : List ℕ) : Group := .limbs pos c.at' c.most c.below

variable {p : ℕ} {cls place} {D : Ideal} {I O : Side} {f : List W → List W} {P : List W → Prop} {k : ℕ} {x : List W}
local notation "y" => List.map (fun i => List.getD (f x) i 0) (List.range k)

omit rt in
/-- Elements to elements. -/
theorem elems_lane {g} (h : Refines p I O f P g) (ins : List (ℕ × List ℕ)) (outs : List (ℕ × List ℕ × Expr))
    (i : linkIn I (ins.map fun a => (cls a.1).group a.2)) (o : linkOut O k 1 (outs.map fun a => (cls a.1).group a.2.1))
    (hg : ∀ vs : List (ZMod p × List ℕ), vs.length = ins.length → g (vs.map (·.1)) = outs.map (·.2.2.value vs fun _ => [])) (r : ∀ j, (D.fn "" []).getD j [] = []) :
    Lane.Holds (limbFormat p cls place) D x y ⟨"", ins.map fun a => .elem a.1 a.2, outs.map fun a => .elem a.1 a.2.1 a.2.2, []⟩ := by
  refine Lane.plain fun vs hv a ha => ?_
  have l : vs.length = ins.length := by simpa using hv.length_eq.symm
  obtain ⟨ns, h1, h2⟩ : ∃ ns, List.Forall₂ (Group.Holds x) (ins.map fun a => (cls a.1).group a.2) ns ∧ ns.map Nat.cast = vs.map (·.1) := by
    clear hg i l ha
    induction ins generalizing vs with
    | nil => cases hv; exact ⟨[], .nil, rfl⟩
    | cons a ins ih =>
      cases hv with
      | cons a b => obtain ⟨ns, h1, h2⟩ := ih _ b; exact ⟨_ :: ns, .cons ⟨a.1.1, rfl⟩ h1, by simp only [List.map_cons, h2]; exact congrArg (· :: _) a.1.2⟩
  obtain ⟨ms, m1, m2⟩ := through h i o h1
  rw [h2, hg vs l] at m2
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have lm : j < ms.length := by have := m1.length_eq; simp at this; omega
  have t := List.Forall₂.get m1 (i := j) (by simpa using hj) lm
  have e := congrArg (·[j]?) m2
  simp only [List.getElem?_map, List.getElem?_eq_getElem lm, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, Int.cast_one, one_mul] at e
  simp only [List.get_eq_getElem, List.getElem_map] at t
  refine ⟨t.1, ?_⟩
  simp only [funext r]
  rw [← e, ← t.2]

variable {C : Curve} {R : C.S}

theorem set_lane (h : Refines C.p I O f P id) {a c d} (i : linkIn I [.number a C.p]) (o : linkOut O k 1 [(cls c).group d]) :
    Lane.Holds (limbFormat C.p cls place) (ideal C R) x y ⟨"set", [.data 0 a], [.elem c d (.cast 0)], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x a)] := hv
  simp only [List.map, hv, ideal, asks] at pre
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (number_holds pre) .nil)
  refine ⟨t.1, ?_⟩
  simp only [Expr.value, List.map, hv, ideal, gives, List.getD_cons_zero, List.headD_cons]
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  rw [← e, ← t.2]

omit rt in
theorem val_of {m n : ℕ} [NeZero m] {v : ZMod m} (h : n < m) (e : (n : ZMod m) = v) : n = v.val := by rw [← e, ZMod.val_cast_of_lt h]

theorem get_lane (h : Refines C.p I O f P id) {a c d} (i : linkIn I [(cls c).group a]) (o : linkOut O k 1 [.result d (some C.p)]) :
    Lane.Holds (limbFormat C.p cls place) (ideal C R) x y ⟨"id", [.elem c a], [.data 0 d 0], []⟩ := by
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨_, t, e⟩ := through1 h i o (.cons ⟨hv.1.1, rfl⟩ .nil)
  obtain ⟨t1, t2⟩ := result_holds t
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, hv.2, t1]
  rw [val_of (t2 _ rfl) (e.trans hv.1.2)]

/-- WMUL: the result times R is the product. -/
theorem wmul_lane {X : Format C.p} {g} (h : Refines C.n I O f P g) (hg : ∀ a b, g [a, b] = [a * b]) {a b d} {c : ℤ} (hc : (c : C.S) = R) (h0 : R ≠ 0)
    (i : linkIn I [.number a C.n, .number b C.n]) (o : linkOut O k c [.result d (some C.n)]) :
    Lane.Holds X (ideal C R) x y ⟨"mul", [.const C.n, .data 0 a, .data 0 b], [.data 0 d 0], []⟩ := by
  haveI : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [C.n] := h1
  have h2 : _ = [number (words x a)] := h2
  have h3 : _ = [number (words x b)] := h3
  simp only [List.map, h1, h2, h3, ideal, asks] at pre
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (number_holds pre.2.1) (.cons (number_holds pre.2.2) .nil))
  obtain ⟨t1, t2⟩ := result_holds t
  simp only [List.map, hg, List.cons.injEq, and_true, hc] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, t1]
  exact congrArg ([·]) (val_of (t2 _ rfl) (by rw [eq_div_iff h0, mul_comm]; exact e)).symm

end NistP.Small
