import NistP.Small.Step.Walk
/-! # The first state, the functions outside, and the statements -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint Isa.Sym

theorem look_ok {m marked f} : ∀ {l : List (String × Func)} {o}, lookIn m (table m marked l) f = some o → l.lookup f = o.map Prod.fst ∧ (∀ F, o = some (F, .shows) → F = showWords) ∧ ∀ F, o = some (F, .bytes) → F = fromBytes
  | [], o, e => by cases e; exact ⟨rfl, nofun, nofun⟩
  | x :: r, o, e => by
    unfold lookIn at e
    rw [table, Trie.get_set] at e
    rw [List.lookup_cons]
    split at e
    · rename_i h
      split at h
      · cases h; plainly at e; split at e <;> cases e
        rename_i c; rw [beq_iff_eq] at c; subst c
        refine ⟨by simp, fun F e => ?_, fun F e => ?_⟩ <;> (repeat' split at e) <;> cases e <;> simp_all
      · rename_i n
        rw [beq_false_of_ne (by rintro rfl; exact n rfl)]
        exact look_ok (by unfold lookIn; rw [h]; exact e)
    · rename_i h
      split at h <;> [cases h; rename_i n]
      rw [beq_false_of_ne (by rintro rfl; exact n rfl)]
      exact look_ok (by unfold lookIn; rw [h]; exact e)

theorem laid_wrote : ∀ (l : List Init) (B : Blk) (o), o + (l.flatMap Init.cells).length ≤ B.size →
    B.Wrote (laid B o l) o (o + (l.flatMap Init.cells).length) fun j => .known ((l.flatMap Init.cells).getD (j - o) .unset)
  | [], B, o, _ => ⟨⟨rfl, rfl, rfl⟩, fun j => by rw [if_neg (by simp; omega)]; rfl⟩
  | x :: r, B, o, h => by
    have next {C : Blk} (w : B.Wrote C o (o + x.cells.length) fun j => .known (x.cells.getD (j - o) .unset)) :
        B.Wrote (laid C (o + x.cells.length) r) o (o + ((x :: r).flatMap Init.cells).length) fun j => .known (((x :: r).flatMap Init.cells).getD (j - o) .unset) := by
      simp only [List.flatMap_cons, List.length_append] at h ⊢
      obtain ⟨l2, h2⟩ := laid_wrote r C (o + x.cells.length) (by rw [w.1.1]; omega)
      refine ⟨w.1.trans l2, fun j => ?_⟩
      rw [h2, w.2, w.1.1]; dsimp only
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      split
      · rw [if_pos (by omega), if_neg (by omega), Nat.sub_add_eq]
      split
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega)]
    rw [laid]
    split
    · rename_i w e
      unfold asWord at e
      split at e <;> [rename_i n v; cases e]
      plainly at e
      split at e <;> [rename_i al; cases e]
      obtain ⟨l8, c⟩ : (Init.val n v).cells.length = 8 ∧ ∀ i < 8, w.cell i = .known ((Init.val n v).cells.getD i .unset) := by
        cases v <;> simp only [wordOf] at e <;> (try plainly at e) <;> (try split at e) <;> cases e <;> subst n <;> simp +contextual [Init.cells, encode, Word.cell]
      simp only [List.flatMap_cons, List.length_append] at h
      have := B.word_set (o / 8) w (by omega)
      rw [show 8 * (o / 8) = o by omega] at this
      rw [Nat.add_eq, eighth, show o + 8 = o + (Init.val n v).cells.length by omega]
      refine next ⟨this.1, fun j => ?_⟩
      rw [this.2, l8]; dsimp only
      split
      · rw [c _ (by omega), show j % 8 = j - o by omega]
      · rfl
    · rw [force_eq]
      obtain ⟨l1, h1⟩ := Blk.write_wrote (x.cells.map .known) B o
      refine next ⟨l1, fun j => ?_⟩
      rw [h1, List.length_map]; dsimp only
      split
      · simp [show j - o < x.cells.length by omega]
      · rfl

theorem extent_eq (l : List Init) : extent l = (l.flatMap Init.cells).length := by induction l <;> simp_all [extent]
theorem stacked_get : ∀ (l : List Blk) (b t k), b + l.length ≤ room → k < room → (stacked l b t).get k = if b ≤ k ∧ k < b + l.length then l.getD (k - b) default else t.get k
  | [], b, t, k, _, _ => by rw [if_neg (by simp)]; rfl
  | B :: r, b, t, k, h, hk => by
    rw [List.length_cons] at h ⊢
    rw [stacked, setter_eq, stacked_get r _ _ _ (by omega) hk, Many.get_set _ _ _ (show b < room by omega)]
    split
    · rw [if_pos (by omega), show k - b = k - b.succ + 1 by omega]; rfl
    split
    · rw [if_pos (by omega), show k - b = 0 by omega]; rfl
    · rw [if_neg (by omega)]

theorem heapOf_mems {st P own x y} (r : P.data.length + own.length ≤ room) (lx : P.Loaded x) (ly : P.Loaded y) (sx : x.size = P.data.length + own.length) (sy : y.size = P.data.length + own.length)
    (h : ∀ i < own.length, (∀ o, ((own.getD i default).cell o).R (x.cell (P.data.length + i) o) (y.cell (P.data.length + i) o)) ∧
      (st = true → Fit x (P.data.length + i) (own.getD i default) ∧ Fit y (P.data.length + i) (own.getD i default))) : Mems st P.data.length (heapOf P.data.length (constants P) own) x y := by
  have low (b) (hb : b < P.data.length) : (heapOf P.data.length (constants P) own).t.get b = constant P.data[b] := by
    rw [heapOf, stacked_get _ _ _ _ r (by omega), if_neg (by omega), constants, stacked_get _ _ _ _ (by simp; omega) (by omega), if_pos (by simpa using hb)]; simp [hb]
  have high (i) (hi : i < own.length) : (heapOf P.data.length (constants P) own).t.get (P.data.length + i) = own.getD i default := by
    rw [heapOf, stacked_get _ _ _ _ r (by omega), if_pos (by omega)]; simp
  have con (d : ℕ × List Init) := laid_wrote d.2 ⟨extent d.2, false, d.1, .leaf .unset⟩ 0 (by simp [extent_eq])
  have blk {m : Mem} (l : P.Loaded m) (b) (hb : b < P.data.length) := l b _ (List.getElem?_eq_getElem hb)
  have fit {m : Mem} (l : P.Loaded m) (b) (hb : b < P.data.length) : Fit m b (constant P.data[b]) := by
    obtain ⟨a, c, d⟩ := (con P.data[b]).1
    unfold constant Fit
    rw [a, c, d]
    simp +contextual [Mem.extent, Mem.opened, Mem.aligned, blk l b hb, extent_eq, Block.aligned, -List.length_flatMap]
  refine ⟨⟨sx.symm, sy.symm⟩, r, Nat.le_add_right .., fun b hb o => ?_, fun b hb => ?_, fun s b hb => ?_⟩
  · by_cases c : b < P.data.length
    · rw [low b c, constant, (con _).2]
      simp only [Mem.cell, blk lx b c, blk ly b c, Option.bind_some, List.getElem?_toArray, extent_eq]
      split
      · simp [A.R]
      · rw [Blk.cell_eq, if_neg (by simp only [extent_eq]; omega)]; trivial
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
      have hi : i < own.length := Nat.lt_of_add_lt_add_left hb
      rw [high i hi]; exact (h i hi).1 o
  · have a := fit lx b hb; have c := fit ly b hb
    rw [low b hb]; exact ⟨a.2.1.trans (con _).1.2.1, c.2.1.trans (con _).1.2.1, a.1, c.1⟩
  · by_cases c : b < P.data.length
    · rw [low b c]; exact ⟨fit lx b c, fit ly b c⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
      have hi : i < own.length := Nat.lt_of_add_lt_add_left hb
      rw [high i hi]; exact (h i hi).2 s

/-- Without functions outside: so far, calls that differ in these only go the same way. -/
def Env.alone (E : Env) : Env := { E with out := fun _ _ _ => none, fin := fun _ _ => false }
theorem alone_good {P X E Post} (O : Env.Ok E P X Post) : ∀ {n a b}, Isa.Kernel.iter (step E.alone) n a = some b → b.Good P X E Post → a.Good P X E Post
  | 0, _, _, e, g => by cases e; exact g
  | n + 1, a, b, e, g => by
    simp only [Isa.Kernel.iter] at e
    split at e <;> [rename_i c s; cases e]
    have same (a : G) : a.Good P X E.alone Post = a.Good P X E Post := by cases a <;> rfl
    exact same a ▸ step_good (E := E.alone) (P := P) (X := X) (Post := Post) ⟨O.look, fun _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩ s ((same c).symm ▸ alone_good O e g)
def Each (nD m : ℕ) (t : Trie (String × Func × How)) (c : Many Blk) (l : List Job) : Prop := ∀ j ∈ l, ∃ k g₀ n g, j.first nD m t c = some g₀ ∧
  Isa.Kernel.iter (step (j.aim.env nD m t).alone) k g₀ = some g ∧ Isa.Kernel.iter (step (j.aim.env nD m t)) n g = some .done
/-- The machine comes to its end. -/
def Walks (P : Program) (l : List Job) : Prop := ∃ m k, Each P.data.length m (table m k P.funcs) (constants P) l

theorem Walks.intro {P l m k t c nD l'} (_ : Isa.Kernel.Hint (modulus P) m) (_ : Isa.Kernel.Hint (marked P) k) (ht : table m k P.funcs = t) (hc : constants P = c) (hn : P.data.length = nD) (hl : l = l')
    (h : Each nD m t c l') : Walks P l := ⟨m, k, by subst_vars; exact h⟩
theorem Each.nil {nD m t c} : Each nD m t c [] := nofun
theorem Each.cons {nD m t c} {j : Job} {l n g} (hg : j.first nD m t c = some g) (_ : Isa.Kernel.Hint (count (j.aim.env nD m t) g) n) (h : Isa.Kernel.iter (step (j.aim.env nD m t)) n g = some .done)
    (r : Each nD m t c l) : Each nD m t c (j :: l) := List.forall_mem_cons.2 ⟨⟨0, g, n, g, hg, rfl, h⟩, r⟩
def Job.says (j : Job) (v : ℕ) : Bool := match j.aim with | .ends (.says w) .. => Nat.beq v w | _ => false
theorem Each.both {nD m t c} {i j : Job} {l k n n' g₀ g} (hi : i.says 1 = true) (hj : j.says 0 = true) (hg : i.first nD m t c = some g₀) (hg' : j.first nD m t c = some g₀)
    (_ : Isa.Kernel.Hint (count ((Aim.ends .none 0 []).env nD m t).alone g₀) k) (h₀ : Isa.Kernel.iter (step ((Aim.ends .none 0 []).env nD m t).alone) k g₀ = some g)
    (_ : Isa.Kernel.Hint (count (i.aim.env nD m t) g) n) (h : Isa.Kernel.iter (step (i.aim.env nD m t)) n g = some .done)
    (_ : Isa.Kernel.Hint (count (j.aim.env nD m t) g) n') (h' : Isa.Kernel.iter (step (j.aim.env nD m t)) n' g = some .done) (r : Each nD m t c l) : Each nD m t c (i :: j :: l) := by
  have e {j : Job} {v} (h : j.says v = true) : (j.aim.env nD m t).alone = ((Aim.ends .none 0 []).env nD m t).alone := by
    unfold Job.says at h; split at h <;> [(rename_i e; rw [e]; rfl); cases h]
  exact List.forall_mem_cons.2 ⟨⟨k, g₀, n, g, hg, e hi ▸ h₀, h⟩, List.forall_mem_cons.2 ⟨⟨k, g₀, n', g, hg', e hj ▸ h₀, h'⟩, r⟩⟩
theorem steps_eq (E) : ∀ n g, steps E n g = Isa.Kernel.iter (step E) n g
  | 0, _ => rfl
  | n + 1, g => by simp only [steps, Isa.Kernel.iter]; split <;> simp only [*, steps_eq E n]
theorem Each.short {nD m t c} : ∀ {l ns}, short nD m t c l ns = true → Each nD m t c l
  | [], _, _ => .nil
  | j :: l, n :: _, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨g, e, d⟩ := (Option.any_eq_true ..).1 a
    rw [steps_eq] at d
    unfold isDone at d
    split at d <;> [exact .cons e trivial ‹_› (short b); cases d]
theorem Each.quickly {nD m t c l ns} (_ : Isa.Kernel.Hint (l.map (Job.count · nD m t c)) ns) (h : Step.short nD m t c l ns = true) : Each nD m t c l := .short h
theorem Walks.of {P l} (h : accepts P l = true) : Walks P l := ⟨_, _, .short h⟩

theorem Walks.ends {P X Post x y l} {j : Job} (w : Walks P l) (hj : j ∈ l) (O : ∀ m t, (∀ f o, lookIn m t f = some o → P.funcs.lookup f = o.map Prod.fst ∧ (∀ F, o = some (F, .shows) → F = showWords) ∧ ∀ F, o = some (F, .bytes) → F = fromBytes) → (j.aim.env P.data.length m t).Ok P X Post)
    {st} (hs : ∀ m t, (j.aim.env P.data.length m t).strict = st) (M : P.data.length + j.own.length ≤ room → Mems st P.data.length (heapOf P.data.length (constants P) (j.own.map Own.blk)) x y) :
    Ends st (Last Post) (means.call P X j.f j.args ⟨#[], x, []⟩) (means.call P X j.f j.args ⟨#[], y, []⟩) := by
  obtain ⟨m, k, w⟩ := w
  obtain ⟨_, g, n, _, e, h₀, h⟩ := w j hj
  have O := O m _ fun _ _ => look_ok (marked := k)
  have hn : (j.aim.env P.data.length m (table m k P.funcs)).nD = P.data.length := by cases j.aim <;> rfl
  unfold Job.first begin at e; plainly at e
  split at e <;> [rename_i r; cases e]
  split at e <;> cases e
  rename_i c
  have L : ∀ l : List Val, Vals (l.map .of) l l := fun l => by induction l <;> [exact .nil; exact .cons (by unfold V.R; rw [of_toA]; exact ⟨rfl, rfl⟩) ‹_›]
  simpa [den, hs] using calling_good O c (alone_good O h₀ (iter_good O h)).1 (L j.args.reverse) (fun _ _ _ _ e => nomatch e) [] [] ⟨#[], x, []⟩ ⟨#[], y, []⟩ .nil
    ⟨⟨rfl, rfl, Nat.zero_le _, fun i => by rw [Many.get, getter_nil]; exact ⟨rfl, rfl⟩⟩, by rw [hs, hn]; exact M r, rfl⟩

/-! ## The functions outside -/

theorem mark_spec {nD c h} (r : h.top ≤ room) (p : Option Ptr) : (Heap.mark nD c h p).top = h.top ∧ ∀ b < h.top, (h.t.get b).Like ((Heap.mark nD c h p).t.get b) ∧ ∀ o,
    ((Heap.mark nD c h p).t.get b).cell o = (h.t.get b).cell o ∧ (¬ Inside p b o ∨ b < nD ∨ (h.t.get b).cell o = .sec) ∨ ((Heap.mark nD c h p).t.get b).cell o = level c ∧ Inside p b o := by
  have same : ∀ B : Blk, B.Like B := fun _ => ⟨rfl, rfl, rfl⟩
  rcases p with _ | p
  · exact ⟨rfl, fun b _ => ⟨same _, fun o => .inl ⟨rfl, .inl (by simp [Inside])⟩⟩⟩
  simp only [Heap.mark, Inside, Option.some.injEq, exists_eq_left']; plainly
  split
  · split
    · rename_i B e
      obtain ⟨hb, rfl⟩ := get_some e
      obtain ⟨l, w⟩ := Blk.fill_wrote (h.t.get p.blk) p.lo (p.hi - p.lo) (level c) (w := if c = true then .pub else .sec) (by cases c <;> exact fun _ _ => rfl)
      refine ⟨rfl, fun b hb' => ?_⟩
      rw [set_get (by omega) (by omega)]
      split
      · subst b
        refine ⟨l, fun o => ?_⟩
        rw [w]
        split
        · exact .inr ⟨rfl, rfl, by omega⟩
        · refine .inl ⟨rfl, ?_⟩
          by_cases k : o < (h.t.get p.blk).size
          · exact .inl (by omega)
          · exact .inr (.inr (by rw [Blk.cell_eq, if_neg k]))
      · exact ⟨same _, fun o => .inl ⟨rfl, .inl (by omega)⟩⟩
    · rename_i e
      have : ¬ p.blk < h.top := fun k => by simp [Heap.get, show Nat.blt p.blk h.top = true by simpa using k] at e
      exact ⟨rfl, fun b _ => ⟨same _, fun o => .inl ⟨rfl, .inl (by omega)⟩⟩⟩
  · exact ⟨rfl, fun b _ => ⟨same _, fun o => .inl ⟨rfl, by by_cases b < nD <;> [exact .inr (.inl ‹_›); exact .inl (by omega)]⟩⟩⟩

theorem watching_ok {X nD far opens f l h v h' x y} (H : Machine X far opens) (e : watching nD far opens f l h = some (v, h')) (M : Mems false nD h x y) :
    (X f l x = none ∨ X f l y = none) ∨ ∃ u x' w y', X f l x = some (u, x') ∧ X f l y = some (w, y') ∧ v.R u w ∧ Mems false nD h' x' y' := by
  rcases e1 : X f l x with _ | ⟨u, x'⟩ <;> [exact .inl (.inl rfl); skip]
  rcases e2 : X f l y with _ | ⟨w, y'⟩ <;> [exact .inl (.inr rfl); skip]
  unfold watching at e; plainly at e
  split at e <;> [rename_i c; cases e]
  obtain rfl : f = far := by simpa using c
  obtain ⟨s1, f1, c1⟩ := H.frame _ _ _ _ e1; obtain ⟨s2, f2, c2⟩ := H.frame _ _ _ _ e2
  obtain ⟨eq, same, out⟩ := H.same _ _ _ _ _ _ _ e1 e2
  generalize ha : (places l).all h.open = all at e
  have A (k : all = true) := same fun p hp o h1 h2 => by
    have := List.all_eq_true.1 (ha.trans k) p hp
    unfold Heap.open at this
    split at this <;> [rename_i B eB; cases this]
    obtain ⟨hb, rfl⟩ := get_some eB
    exact (M.cells _ hb o).eq (Blk.of_all open_cell this o h1 (by plainly; omega))
  have low {b o} (k : b < nD) : ((h.t.get b).cell o).R (x'.cell b o) (y'.cell b o) := by
    have := M.fixed b k; simpa only [Mem.cell, f1 b this.1, f2 b this.2.1] using M.cells b (Nat.lt_of_lt_of_le k M.low) o
  obtain ⟨rfl, rfl⟩ : v = .pub ∧ h' = (h.mark nD all (memory l)).mark nD (all || opens) (output l) := by cases all <;> cases e <;> exact ⟨rfl, rfl⟩
  obtain ⟨t1, m1⟩ := mark_spec (nD := nD) (c := all) M.room (memory l)
  obtain ⟨t2, m2⟩ := mark_spec (nD := nD) (c := all || opens) (t1 ▸ M.room) (output l)
  rw [t1] at t2 m2
  refine .inr ⟨_, _, _, _, rfl, rfl, eq, by rw [t2, s1, s2]; exact M.size, t2 ▸ M.room, t2 ▸ M.low, fun b hb o => ?_, fun b k => ?_, nofun⟩
  · rw [t2] at hb
    rcases (m2 b hb).2 o with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1]
    · rcases (m1 b hb).2 o with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1] at p2 ⊢
      · rcases p2 with p2 | p2 | p2 <;> [skip; exact low p2; (rw [p2]; trivial)]
        rcases q2 with q2 | q2 | q2 <;> [skip; exact low q2; (rw [q2]; trivial)]
        rw [c1 b o q2 p2, c2 b o q2 p2]; exact M.cells b hb o
      · exact level_R fun h => A h b o (.inl q2)
    · exact level_R fun h => (Bool.or_eq_true_iff.1 h).elim (A · b o (.inr p2)) (out · b o p2)
  · have := M.fixed b k
    have hb := Nat.lt_of_lt_of_le k M.low
    simpa only [Mem.opened, Mem.extent, f1 b this.1, f2 b this.2.1, ((m1 b hb).1.trans (m2 b hb).1).1] using this

theorem zero_ok {nD h h' x y p} (e : Heap.zero h p = some h') (M : Mems true nD h x y) : ∃ x' y', zero p x = some x' ∧ zero p y = some y' ∧ Mems true nD h' x' y' := by
  rcases p with _ | p
  · cases e; exact ⟨_, _, rfl, rfl, M⟩
  simp only [Heap.zero] at e
  split at e <;> [rename_i B eB; cases e]
  obtain ⟨hb, rfl⟩ := get_some eB
  plainly at e
  split at e <;> cases e
  rename_i c
  have o := M.ok (p := { p with off := p.lo }) hb c.1 rfl
  have s := M.shape rfl _ hb
  have k := ok_iff c.1
  refine ⟨_, _, if_pos ((Mem.room_iff ..).2 ⟨o.1, s.1.2.1.trans c.2⟩), if_pos ((Mem.room_iff ..).2 ⟨o.2, s.2.2.1.trans c.2⟩),
    M.wrote (p := { p with off := p.lo }) hb (Blk.fill_wrote _ _ _ _ fun i _ => by simp [Word.cell]) (by simp) (by simp) (fun i hi => by simp [hi, A.R]) ?_ ?_⟩
  · rw [s.1.1]; exact Nat.le_trans k.2.1 k.2.2.1
  · rw [s.2.1]; exact Nat.le_trans k.2.1 k.2.2.1

theorem far_ok {X : Far} {nD f l h v h' x y} (e : X.run f l h = some (v, h')) (M : Mems true nD h x y) :
    ∃ u x' w y', X.outside f l x = some (u, x') ∧ X.outside f l y = some (w, y') ∧ v.R u w ∧ Mems true nD h' x' y' := by
  unfold Far.run at e
  cases c : f == "undefined" <;> rw [c] at e <;> [skip; cases e]
  simp only [Far.outside, if_neg (by simpa using c : ¬ f = "undefined")]
  cases X <;> simp only [cond, Far.reply, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq, reduceCtorEq] at e
  · cases e; exact ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, M⟩
  iterate 2
    obtain ⟨_, ⟨_, e1, e2⟩, rfl, rfl⟩ := e
    obtain ⟨_, _, a, b, M⟩ := zero_ok e1 M; obtain ⟨_, _, c, d, M⟩ := zero_ok e2 M
    exact ⟨_, _, _, _, by simp [Far.answer, Taint.failing, Taint.blank, a, c], by simp [Far.answer, Taint.failing, Taint.blank, b, d], ⟨rfl, rfl⟩, M⟩
  · obtain ⟨_, e, rfl, rfl⟩ := e
    obtain ⟨_, _, a, b, M⟩ := zero_ok e M
    exact ⟨_, _, _, _, by simp [Far.answer, Taint.idle, a], by simp [Far.answer, Taint.idle, b], ⟨rfl, rfl⟩, M⟩

/-! ## The statements -/

theorem shown_cell (n) : ∀ l o, (shown n l).size = n ∧ ((shown n l).cell o = .sec ∨ (shown n l).cell o = .pub ∧ o < n ∧ ∃ r ∈ l, r.1 ≤ o ∧ o < r.1 + r.2)
  | [], o => ⟨rfl, .inl (by rw [Blk.cell_eq]; split <;> rfl)⟩
  | r :: l, o => by
    obtain ⟨a, b⟩ := shown_cell n l o
    obtain ⟨c, d⟩ := Blk.fill_wrote (shown n l) r.1 r.2 .pub (w := .pub) fun _ _ => rfl
    refine ⟨c.1.trans a, ?_⟩
    show ((shown n l).fill ..).cell o = _ ∨ ((shown n l).fill ..).cell o = _ ∧ _
    rw [d]
    split
    · exact .inr ⟨rfl, by omega, r, .head _, by omega⟩
    · exact b.imp id fun ⟨p, q, x, h, k⟩ => ⟨p, q, x, .tail _ h, k⟩

/-- STATUS: if the machine comes to its end, two calls look alike, given functions outside that meet `Machine`. -/
theorem Walks.alike {P X far opens f nIn nOut first l seen} {js} (w : Walks P js) (hj : alike P far opens f nIn nOut first l ∈ js) (hl : ∀ r ∈ l, ∀ o, r.1 ≤ o → o < r.1 + r.2 → o < nIn → seen o = true)
    (H : Machine X far opens) : Alike P X f nIn nOut first seen := by
  intro m k v u m' k' s t lm lk sm sk agree e1 e2
  have := w.ends hj (X := X) (x := m) (y := k) (Post := fun _ a _ b => ∀ o, first ≤ o → o < nOut → a.cell (P.data.length + 1) o = b.cell (P.data.length + 1) o)
    (fun _ _ hl => ⟨hl, fun _ _ _ _ _ _ _ e M => (watching_ok H e M).imp (⟨rfl, ·⟩) id, fun _ h _ _ _ _ e _ M o h1 h2 => by
      obtain ⟨B, eB, e⟩ := (Option.any_eq_true ..).1 e
      obtain ⟨hb, rfl⟩ := get_some eB
      exact (M.cells _ hb o).eq (Blk.of_all open_cell e o h1 (by omega))⟩) (fun _ _ => rfl)
    fun r => heapOf_mems r lm lk sm sk fun i hi => ⟨fun o => ?_, nofun⟩
  · rcases this with ⟨-, n | n⟩ | ⟨_, _, _, _, a, b, q⟩
    · cases (n.symm.trans e1 :)
    · cases (n.symm.trans e2 :)
    · cases (a.symm.trans e1 :); cases (b.symm.trans e2 :); exact ⟨q.2.2.1, q.2.2.2⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
  · show ((shown nIn l).cell o).R _ _
    rcases (shown_cell nIn l o).2 with e | ⟨e, h, r, hr, c⟩ <;> rw [e] <;> [trivial; exact agree o h (hl r hr o c.1 c.2 h)]
  · show ((shown nOut []).cell o).R _ _
    rcases (shown_cell nOut [] o).2 with e | ⟨-, -, _, h, -⟩ <;> [(rw [e]; trivial); cases h]

theorem coloured_cell (n w) : ∀ l, Blk.Like ⟨n, w, 8, .leaf .sec⟩ (coloured n w l) ∧ ∀ o < n, (coloured n w l).cell o = .known (.byte (painted l o))
  | [] => ⟨⟨rfl, rfl, rfl⟩, fun o h => by rw [Blk.cell_eq, if_pos (show o < (coloured n w []).size from h)]; simp [coloured, Word.cell, painted]⟩
  | r :: l => by
    obtain ⟨a, b⟩ := coloured_cell n w l
    obtain ⟨c, d⟩ := Blk.fill_wrote (coloured n w l) r.1 r.2.1 (.known (.byte r.2.2)) (w := eight (.int r.2.2.toNat)) fun i hi => by rw [eight_int _ hi]; simp
    refine ⟨a.trans c, fun o h => ?_⟩
    show ((coloured n w l).fill ..).cell o = .known (.byte (if _ then _ else painted l o))
    rw [d, a.1]
    by_cases k : r.1 ≤ o ∧ o < r.1 + r.2.1
    · rw [if_pos ⟨k.1, k.2, h⟩, if_pos k]
    · rw [if_neg (by omega), if_neg k, b o h]

/-- B stands for the block b. -/
def Stands (B : Blk) (b : Block) : Prop := b.cells.size = B.size ∧ b.writable = B.writable ∧ b.align = B.align ∧ b.addr = none ∧ ∀ o < B.size, B.cell o = .known (b.cells[o]?.getD .unset)
theorem coloured_stands (n w l) : Stands (coloured n w l) (object n w l) := by
  obtain ⟨⟨a, b, c⟩, d⟩ := coloured_cell n w l
  exact ⟨by simp [object, a], b.symm, c.symm, rfl, fun o h => by rw [a] at h; rw [d o h]; simp [object, show o < n from h]⟩
theorem unset_stands (n) : Stands ⟨n, true, 8, .leaf .unset⟩ ⟨.replicate n .unset, true, 8, none⟩ :=
  ⟨by simp, rfl, rfl, rfl, fun o h => by rw [Blk.cell_eq, if_pos h]; simp [Word.cell, show o < n from h]⟩

theorem isInt_R {n v u} (h : isInt n v = true) (r : v.R u u) : u = .int n := by
  cases v <;> simp only [isInt, reduceCtorEq] at h; rw [← Nat.eq_of_beq_eq_true h]; exact r.1

theorem holds_spec {st nD h x b} (M : Mems st nD h x x) (hb : b < h.top) : ∀ {l i}, holds (h.t.get b) i l = true → ∀ j < l.length, ∀ lo hi, decode (x.read ⟨b, lo, hi, 8 * (i + j)⟩ 8) = some (.int (l.getD j 0))
  | a :: l, i, e, j, hj, lo, hi => by
    simp only [holds, Bool.and_eq_true] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    cases j with
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using holds_spec M hb e3 j (by simpa using hj) lo hi
    | zero =>
      split at e1 <;> [rename_i y e; cases e1]
      plainly at e1; plainly at e2; plainly at e
      subst e1
      exact ((load8_spec e (by omega) (by omega) (x.read ⟨b, lo, hi, 8 * i⟩ 8) (x.read ⟨b, lo, hi, 8 * i⟩ 8) (Mem.length_read ..) (Mem.length_read ..) fun k hk => by simpa [Mem.read, hk] using M.cells b hb (8 * i + k)).1 _ rfl).1

def Own.block : Own → Block | .coloured n w l => object n w l | .shown n _ | .unset n => ⟨.replicate n .unset, true, 8, none⟩
def Own.sure : Own → Bool | .shown .. => false | _ => true

/-- STATUS: if the strict machine comes to its end, so does the call on these objects under the outside X, with the value v and the words l at the start of its first object. -/
theorem Walks.runs {P : Program} {X : Far} {v l f args own js} (w : Walks P js) (hj : ⟨.ends X v l, f, args, own⟩ ∈ js) (ho : own.all Own.sure = true) :
    ∃ m seen, Runs P X.outside f args (laidOut P (own.map Own.block)) (.int v) m seen ∧ ∀ j < l.length, ∀ lo hi, decode (m.read ⟨P.data.length, lo, hi, 8 * j⟩ 8) = some (.int (l.getD j 0)) := by
  have ld : P.Loaded (laidOut P (own.map Own.block)) := fun g d e => by
    have := (List.getElem?_eq_some_iff.1 e).1
    simp [laidOut, List.getElem?_append_left, this, (List.getElem?_eq_some_iff.1 e).2]
  have sz : (laidOut P (own.map Own.block)).size = P.data.length + (own.map Own.blk).length := by simp [laidOut]
  have := w.ends hj (X := X.outside) (x := laidOut P (own.map Own.block)) (y := laidOut P (own.map Own.block)) (st := true)
    (Post := fun u x w y => u = w → x = y → u = .int v ∧ ∀ j < l.length, ∀ lo hi, decode (x.read ⟨P.data.length, lo, hi, 8 * j⟩ 8) = some (.int (l.getD j 0)))
    (fun _ _ hl => ⟨hl, fun _ _ _ _ _ _ _ e M => .inr (far_ok e M), fun _ _ _ _ _ _ e r M a b => by
      subst a b
      obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
      refine ⟨isInt_R e1 r, fun j hj lo hi => ?_⟩
      rcases Bool.or_eq_true_iff.1 e2 with e | e
      · simp [List.isEmpty_iff.1 e] at hj
      obtain ⟨B, eB, e⟩ := (Option.any_eq_true ..).1 e
      obtain ⟨hb, rfl⟩ := get_some eB
      simpa using holds_spec M hb e j hj lo hi⟩) (fun _ _ => rfl)
    fun r => heapOf_mems (by simpa using r) ld ld sz sz fun i hi => ?_
  · rcases this with ⟨n, -⟩ | ⟨u, ⟨_, x, s⟩, _, _, a, b, q⟩ <;> [cases n; skip]
    cases (a.symm.trans b :)
    cases (q.1 : _ = _)
    obtain ⟨rfl, h⟩ := q.2.2.2 rfl rfl
    exact ⟨x, s, a, h⟩
  have hi' : i < own.length := by simpa using hi
  obtain ⟨a, b, c, d, e⟩ : Stands own[i].blk own[i].block := by
    have := List.all_eq_true.1 ho _ (List.getElem_mem hi')
    revert this; cases own[i] <;> intro h <;> [cases h; exact coloured_stands ..; exact unset_stands _]
  have at' : (laidOut P (own.map Own.block))[P.data.length + i]? = some own[i].block := by simp [laidOut, List.getElem?_append_right, hi']
  rw [show (List.map Own.blk (Job.mk (.ends X v l) f args own).own).getD i default = own[i].blk by simp [hi']]
  have F : Fit (laidOut P (own.map Own.block)) (P.data.length + i) own[i].blk := by simp +contextual [Fit, Mem.extent, Mem.opened, Mem.aligned, at', a, b, c, d, Block.aligned]
  refine ⟨fun o => ?_, fun _ => ⟨F, F⟩⟩
  by_cases k : o < own[i].blk.size
  · rw [e o k]; simp [Mem.cell, at', A.R]
  · rw [Blk.cell_eq, if_neg k]; trivial

theorem Walks.goes {P f nIn nOut w js} (h : Walks P js) (hj : going P f nIn nOut w ∈ js) : Goes P f nIn nOut w.1 w.2.1 w.2.2 := let ⟨m, s, r, _⟩ := h.runs hj rfl; ⟨m, s, r⟩

/-- For the programs of a table. -/
def All {α : Type} (l : List α) (Q : α → Program) (js : α → Program → List Job) : Prop := ∀ x ∈ l, Walks (Q x) (js x (Q x))
theorem All.intro {α l l' Q js} (e : l = l') (h : @All α l' Q js) : All l Q js := e ▸ h
theorem All.nil {α Q js} : @All α [] Q js := nofun
theorem All.cons {α x l Q js} (h : Walks (Q x) (js x (Q x))) (r : @All α l Q js) : All (x :: l) Q js := List.forall_mem_cons.2 ⟨h, r⟩
/-- Part i of n of a list. -/
def part {α : Type} (i n : ℕ) (l : List α) : List α := (l.zipIdx.filter (·.2 % n == i)).map (·.1)
/-- STATUS: each element of a list lies in one of its n parts. -/
theorem parts_cover {α : Type} {n} (h : 0 < n) {l : List α} : ∀ x ∈ l, ∃ i < n, x ∈ part i n l := fun x hx =>
  let ⟨k, e⟩ := List.mem_iff_getElem?.1 hx; ⟨k % n, Nat.mod_lt _ h, List.mem_map.2 ⟨(x, k), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 e, by simp⟩, rfl⟩⟩
inductive Below (p : ℕ → Prop) : ℕ → Prop | none : Below p 0 | next {n} : Below p n → p n → Below p (n + 1)
theorem Below.all {p n} (h : Below p n) : ∀ i < n, p i := by
  induction h with
  | none => nofun
  | next _ h ih => exact fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (ih i) (· ▸ h)
theorem All.of_parts {α l Q js n} (h : 0 < n) (a : Below (fun i => @All α (part i n l) Q js) n) : All l Q js := fun x hx => let ⟨i, hi, e⟩ := parts_cover h x hx; a.all i hi x e

open Lean Meta in
/- A step is not taken apart. -/
initialize Isa.Kernel.handlers.modify fun m => m.insert ``Isa.Kernel.iter fun prove g l => do
  unless (l.getArg! 1).isAppOf ``step && Isa.Kernel.kernel.budget.get (← getOptions) < 2000000 && (← Isa.Kernel.planning.get).isNone do return ← (m.find? ``Isa.Kernel.iter).elim (pure false) (· prove g l)
  withOptions (Isa.Kernel.kernel.budget.set · 2000000) (prove g)
  return true

open Lean Meta in
initialize Isa.Kernel.statements.modify (·.push fun g t => do
  let (``All, #[α, l, Q, js]) := t.getAppFnArgs | return false
  let l' ← mkFreshExprMVar (← inferType l)
  let e ← mkFreshExprMVar (← mkEq l l')
  unsafe Isa.Kernel.kernelDecide e.mvarId!
  let mut xs := #[]
  let mut r ← whnfD (← instantiateMVars l')
  while r.isAppOf ``List.cons do xs := xs.push (r.appFn!.appArg!, r.appArg!); r ← whnfD r.appArg!
  let mut p := mkApp3 (mkConst ``All.nil) α Q js
  for (x, t) in xs.reverse do
    let P ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} (Q.beta #[x]))
    let h ← mkFreshExprMVar (mkApp2 (mkConst ``Walks) P (js.beta #[x, P]))
    unsafe Isa.Kernel.kernelDecide h.mvarId!
    p := mkApp7 (mkConst ``All.cons) α x t Q js (← Isa.Kernel.addThm (← inferType h) (← instantiateMVars h)) p
  g.assign (mkApp7 (mkConst ``All.intro) α l (← instantiateMVars l') Q js (← instantiateMVars e) p)
  return true)

open Lean Meta in
/-- Lists of more than 32 calls are taken for short calls. -/
initialize Isa.Kernel.statements.modify (·.push fun g t => do
  let rule ← if t.isAppOf ``Walks then pure ``Walks.intro else if t.isAppOf ``Each then do
      let l ← whnfD t.appArg!
      if l.isAppOf ``List.nil then pure ``Each.nil else
      let n ← whnfD (← mkAppM ``Nat.ble #[← mkAppM ``List.length #[l], mkRawNatLit 32])
      let r ← whnfD l.appArg!
      let says (x : Expr) (v : ℕ) := return (← whnfD (mkApp2 (mkConst ``Job.says) x.appFn!.appArg! (mkRawNatLit v))).isConstOf ``true
      if !n.isConstOf ``true then pure ``Each.quickly else if !r.isAppOf ``List.cons then pure ``Each.cons else do
      let (a, b) := (← says l 1, ← says r 0)
      pure (if a && b then ``Each.both else ``Each.cons)
    else return false
  let l ← whnfD t.appArg!
  let g ← if rule == ``Each.both then g.change (mkApp t.appFn! (mkApp l.appFn! (← whnfD l.appArg!))) else if rule == ``Each.cons || rule == ``Each.nil then g.change (mkApp t.appFn! l) else pure g
  for h in ← g.applyConst rule { newGoals := .all } do
    if ← isProp (← h.getType) then withOptions (Isa.Kernel.kernel.piece.set · 40) (unsafe Isa.Kernel.kernelDecide h)
  return true)

end NistP.Small.Step
