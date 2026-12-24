import Cost.Proof.ShapeFold
/-! # Rules that pick cells of a list, and lists from functions -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b i k k' m m' m'' n : ℕ} {r r' r'' : Rep α} {l l' : List α}

theorem run_then {t e : Code} {x y : Val} (h : run E c v = pure (x, m)) (hx : x ≠ num 0) (h' : run E t v = pure (y, n)) :
    run E (.ite c t e) v = pure (y, m + n + 1) := by
  simp only [run, h]; show (if x = num 0 then run E e v else run E t v).bind _ = _; rw [if_neg hx, h']; rfl
theorem run_else {t e : Code} {y : Val} (h : run E c v = pure (num 0, m)) (h' : run E e v = pure (y, n)) :
    run E (.ite c t e) v = pure (y, m + n + 1) := by
  simp only [run, h]; show (if num 0 = num 0 then run E e v else run E t v).bind _ = _; rw [if_pos rfl, h']; rfl
theorem holds_none : maybe r none (num 0) := rfl
theorem holds_some {x : α} (h : r x w) : maybe r (some x) (pair (num 1) w) := ⟨rfl, h⟩
theorem evNone : Ev E v none (maybe r) (.num 0) 1 := ⟨_, _, rfl, holds_none, le_rfl⟩
theorem evSome {x : α} {u : Val} (h : r x u) : Ev E (pair v u) (some x) (maybe r) (.pair (.num 1) .snd) 4 :=
  ⟨_, _, rfl, holds_some h, by simp [Nat.size_one]⟩

/-! ## drop, take and the cell at a place -/
/-- Steps past one cell, or stops at the end. -/
abbrev past : Code := .ite .id (.pair (.num 1) .snd) (.pair (.num 0) .id)
theorem again_past : ∀ (i : ℕ) (l : List α) (u : Val), many r k l u →
    ∃ u' j, again (run E past) i u = pure (u', j) ∧ many r k (l.drop i) u' ∧ j ≤ (l.length + 1) * (i.size + 6) + 1
  | 0, _, u, h => ⟨u, 1, rfl, h, by omega⟩
  | i + 1, [], _, h => by
    obtain rfl := many_nil.1 h
    refine ⟨num 0, 1 + (1 + 1 + 1) + 1 + 0 + (i + 1).size, ?_, h, by simp; omega⟩
    rw [again, run_else (y := pair (num 0) (num 0)) rfl rfl]
    show Prog.bind (if num 0 = num 0 then _ else _) _ = _
    rw [if_pos rfl]; rfl
  | i + 1, x :: l, _, h => by
    obtain ⟨u, t, rfl, -, h'⟩ := h.split
    obtain ⟨u', j, g1, g2, g3⟩ := again_past i l t h'
    refine ⟨u', 1 + (Nat.size 1 + 1 + 1 + 1) + 1 + j + (i + 1).size, ?_, g2, ?_⟩
    · rw [again, run_then (x := pair u t) (y := pair (num 1) t) rfl (by simp) rfl]
      show Prog.bind (if num 1 = num 0 then _ else again _ i t) _ = _
      rw [if_neg (by simp), g1]; rfl
    · have := Nat.mul_le_mul_left (l.length + 1) (Nat.add_le_add_right (Nat.size_le_size (Nat.le_add_right i 1)) 6)
      simp only [List.length_cons, Nat.size_one, Nat.succ_mul (l.length + 1)] at *; omega
instance (priority := 900) [h : Ev E v l (many r k) c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v (l.drop i) (many r k) (.comp (.loop past) (.pair c' c)) (m' + m + 1 + ((k + 1) * (b + 6) + 1) + 1) :=
  (h'.two h).comp fun _ ⟨_, u, e, g, g'⟩ => by
    obtain ⟨rfl, g⟩ := (sized_num (x := i)).1 g; subst e
    obtain ⟨u', j, g1, g2, g3⟩ := again_past (E := E) i l u g'
    exact ⟨u', j, g1, g2, g3.trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ g'.1) (by omega)))⟩
instance (priority := 900) {s} {f : Held s → Rep (List α)} [h : Ev E v (l, i) s c m] [h' : ∀ z : Held s,
    Ev E (under v z.w) (z.a.1.reverse.drop (z.a.1.length - z.a.2)).reverse (f z) c' m'] [e : Const f (many r k)] :
    Ev E v (l.take i) (many r k) (.comp c' c) (m + m' + 1) := by
  obtain rfl := e.out
  exact h.comp fun w g => (h' ⟨(l, i), w, g⟩).as fun _ t => by simpa [← List.reverse_take] using t
instance [h : Ev E v l (many r k) c m] :
    Ev E v l.head? (maybe r) (.comp (.ite .id (.pair (.num 1) .fst) (.num 0)) c) (m + 6 + 1) := h.comp fun u g => by
  cases l with
  | nil => obtain rfl := many_nil.1 g; exact ⟨_, _, run_else rfl rfl, holds_none, by decide⟩
  | cons x l => obtain ⟨_, _, rfl, g, -⟩ := g.split; exact ⟨_, _, run_then rfl (by simp) rfl, holds_some g, by simp [Nat.size_one]⟩
instance (priority := 900) [h : Ev E v (l.drop i).head? (maybe r) c m] : Ev E v l[i]? (maybe r) c m := List.head?_drop ▸ h
instance (priority := 900) {e : i < l.length} [h : Ev E v (l.drop i) (many r k) c m] : Ev E v l[i] r (.comp .fst c) (m + 1 + 1) :=
  h.comp fun u g => by
    rw [List.drop_eq_getElem_cons e] at g; obtain ⟨_, _, rfl, g, -⟩ := g.split; exact ⟨_, _, rfl, g, le_rfl⟩
instance (priority := 900) {j : Fin l.length} [h : Ev E v l[j.val] r c m] : Ev E v l[j] r c m := h
instance (priority := 900) {d : α} [h : Ev E v (l.drop i) (many r k) c m] [h' : Ev E v d r' c' m'] [j : Join r r' r''] :
    Ev E v (l.getD i d) r'' (.comp (.ite .fst (.comp .fst .fst) .snd) (.pair c c')) (m + m' + 1 + 5 + 1) :=
  (h.two h').comp (m' := 5) (e' := l.getD i d) fun _ ⟨u, t, e, g, g'⟩ => by
    subst e; rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
    change many r k (l.drop i) u at g
    cases e : l.drop i with
    | nil => rw [e] at g; obtain rfl := many_nil.1 g; exact ⟨t, _, run_else rfl rfl, j.right _ _ g', by omega⟩
    | cons x l => rw [e] at g; obtain ⟨_, _, rfl, g, -⟩ := g.split; exact ⟨_, _, run_then rfl (by simp [fst]) rfl, j.left _ _ g, le_rfl⟩
instance [h : Ev E v l (many r k) c m] : Ev E v (l = []) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  h.branch (p := ¬ l = []) (fun u g => by
    cases l with
    | nil => simpa using many_nil.1 g
    | cons x l => obtain ⟨_, _, rfl, -⟩ := g.split; simp) ev_false fun e => ev_true (not_not.1 e)

/-! ## find?, findIdx, filter and filterMap -/
theorem test_bool {x : Bool} (h : sized b x w) : w = num 0 ↔ ¬ x = true := by rw [h.1]; cases x <;> simp [code]
variable {p : α → Bool}
instance [h : Ev E v l (many r k) c m] [h' : ∀ z : Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m'] :
    Ev E v (l.find? p) (maybe r) (walk c (.num 0) (.ite (.comp .snd .fst) (.comp .snd .fst)
      (.ite (atCell c') (.pair (.num 1) .snd) (.num 0)))) (m + 1 + k * (3 + max 3 (5 + m' + 1 + max 4 1 + 1) + 1 + k.size + 23) + 16) :=
  h.walk (x := ()) (s₀ := fun _ s => s = num 0) (fun d => maybe r (d.find? p)) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ => id)
    (fun d y _ _ u s g g' => Ev.as (r := maybe r) (e := (d ++ [y]).find? p)
      ((Ev.soFar g').branch (p := (d.find? p).isSome) (fun t e => by
          cases e' : d.find? p <;> rw [e'] at e
          · exact ⟨fun _ => by simp, fun _ => e⟩
          · simpa using fun e'' => by subst e''; exact absurd e.1 (by simp [fst]))
        (fun e => (Ev.soFar g').as fun _ t => by rwa [List.find?_append, Option.or_of_isSome e])
        fun e => (h' ⟨y, u, g⟩).atCell.branch (fun _ => test_bool)
          (fun e' => by rw [List.find?_append, Option.not_isSome_iff_eq_none.1 e]; simpa [e'] using evSome g)
          fun e' => by rw [List.find?_append, Option.not_isSome_iff_eq_none.1 e]; simpa [e'] using evNone)
      fun _ => id) fun _ => id
theorem findIdx_count : ∀ l : List α, l.findIdx p = (l.foldl (fun (s : Bool × ℕ) x => (s.1 || p x, s.2 + (!(s.1 || p x)).toNat)) (false, 0)).2 := by
  have key : ∀ (l : List α) (n : ℕ), (l.foldl (fun (s : Bool × ℕ) x => (s.1 || p x, s.2 + (!(s.1 || p x)).toNat)) (true, n)).2 = n ∧
      (l.foldl (fun (s : Bool × ℕ) x => (s.1 || p x, s.2 + (!(s.1 || p x)).toNat)) (false, n)).2 = n + l.findIdx p := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => intro n; have := ih n; have := ih (n + 1); cases e : p x <;> simp_all [List.findIdx_cons]; omega
  exact fun l => by simpa using (key l 0).2.symm
/-- The kept results, last first. -/
theorem Ev.revKeep {f : α → Option β} {s : Rep β} (h : Ev E v l (many r k) c m)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (maybe s) c' m') :
    Ev E v (l.filterMap f).reverse (many s k) (Cost.walk c (.num 0) (.comp (.ite .fst (.pair (.comp .snd .fst) .snd) .snd)
      (.pair (Cost.atCell c') (.comp .snd .fst)))) (m + 1 + k * (5 + m' + 1 + 3 + 1 + 7 + 1 + k.size + 23) + 16) :=
  h.walk (fun d => many s d.length (d.filterMap f).reverse) (evNil (r := s) (k := 0)) (fun _ => id)
    (fun d y t e u x g g' => ((h' ⟨y, u, g⟩).atCell.two (Ev.soFar (e := ()) (s := fun _ t => t = x) rfl)).comp (m' := 7)
      fun _ ⟨o, _, e, g1, g2⟩ => by
        subst e; subst g2; change maybe s (f y) o at g1
        cases e' : f y <;> rw [e'] at g1
        · obtain rfl : o = num 0 := g1
          exact ⟨_, _, run_else rfl rfl, by simpa [e', snd] using g'.le (g'.1.trans (Nat.le_succ _)), by omega⟩
        · cases o with
          | num => exact absurd g1.1 (by simp [fst])
          | pair o o' => exact ⟨_, _, run_then rfl (by simp [fst]) rfl, by simpa [e', fst, snd] using many.cons g1.2 g', le_rfl⟩)
    fun _ g => g.le (by simpa using (List.length_filterMap_le ..).trans h.long)
instance {f : α → Option β} {s : Held r → Rep β} {s'} [h : Ev E v l (many r k) c m]
    [h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) (maybe (s z)) c' m'] [e : Const s s'] :
    Ev E v (l.filterMap f) (many s' k) (walk (walk c (.num 0) (.comp (.ite .fst (.pair (.comp .snd .fst) .snd) .snd)
      (.pair (atCell c') (.comp .snd .fst)))) (.num 0) (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + m' + 1 + 3 + 1 + 7 + 1 + k.size + 23) + 16 + 1 + k * (5 + k.size + 23) + 16) := by
  obtain rfl := e.out
  have := h.revKeep h'
  simpa using (inferInstance : Ev E v (l.filterMap f).reverse.reverse _ _ _)
instance [h : Ev E v l (many r k) c m] [h' : ∀ z : Held r, Ev E (pair v z.w) (p z.a) (sized b) c' m'] :
    Ev E v (l.filter p) (many r k) (walk (walk c (.num 0) (.comp (.ite .fst (.pair (.comp .snd .fst) .snd) .snd)
      (.pair (atCell (.ite c' (.pair (.num 1) .snd) (.num 0))) (.comp .snd .fst)))) (.num 0) (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + (m' + max 4 1 + 1) + 1 + 3 + 1 + 7 + 1 + k.size + 23) + 16 + 1 + k * (5 + k.size + 23) + 16) := by
  have := h.revKeep (f := fun x => if p x then some x else none) (s := r) fun z => (h' z).branch (fun _ => test_bool)
    (fun e => by simpa [e] using evSome z.ok) fun e => by simpa [e] using evNone
  have e : l.filterMap (fun x => if p x then some x else none) = l.filter p := by
    rw [← List.filterMap_eq_filter]; rfl
  simpa [e] using (inferInstance : Ev E v (l.filterMap fun x => if p x then some x else none).reverse.reverse _ _ _)
instance [h : Ev E v l (many r k) c m] [h' : ∀ z : Held (both (both (sized 2) (upto k)) r),
    Ev E (pair v z.w) (z.a.1.1 || p z.a.2, z.a.1.2 + (!(z.a.1.1 || p z.a.2)).toNat) (both (sized 2) (sized b)) c' m'] :
    Ev E v (l.findIdx p) (upto k) (.comp .snd (walk c (.pair (.num 0) (.num 0))
      (.comp c' (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))))) (m + 3 + k * (9 + m' + 1 + k.size + 23) + 16 + 1 + 1) := by
  let f (s : Bool × ℕ) (x : α) := (s.1 || p x, s.2 + (!(s.1 || p x)).toNat)
  refine Ev.comp (m' := 1) (e := ()) (r := fun _ s => upto k (l.findIdx p) s.snd) (h.walk (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 0))
    (fun d => both (sized 2) (upto d.length) (d.foldl f (false, 0))) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => e ▸ ⟨⟨rfl, by decide⟩, rfl, le_rfl⟩) (fun d y t e u s g g' => ?_)
    fun _ g => findIdx_count l ▸ ⟨g.2.1, g.2.2.trans h.long⟩) fun _ g => ⟨_, _, rfl, g, le_rfl⟩
  refine Ev.comp (e := ()) (r := fun _ w => w = pair v (pair s u)) ⟨_, 9, rfl, rfl, le_rfl⟩ fun _ e' => e' ▸
    (h' ⟨(d.foldl f (false, 0), y), pair s u, ⟨g'.1, g'.2.1, g'.2.2.trans (done_lt e h.long).le⟩, g⟩).as fun _ t => ?_
  rw [List.foldl_append]
  exact ⟨t.1, t.2.1, by simpa using Nat.add_le_add g'.2.2 (Bool.toNat_le _)⟩

/-! ## Lists from functions -/
theorem many_spine {N : ℕ} : ∀ {n : ℕ} {f : Fin n → α} {w}, listed r f w → n ≤ N → many r N (List.ofFn f) w
  | 0, _, _, ⟨_, e, _⟩, _ => by subst e; exact many_nil.2 rfl
  | n + 1, f, _, ⟨g, e, h⟩, hN => by
    subst e; rw [List.ofFn_succ, List.ofFn_succ]
    exact (many.cons (h 0) (many_spine (N := n) ⟨_, rfl, fun i => h i.succ⟩ le_rfl)).le (by simpa using hN)
instance (priority := 900) {f : Fin n → α} {N : ℕ} [h : Ev E v f (table r) c m] [hn : Up E v n N c' m'] :
    Ev E v (List.ofFn f) (many r N) (.comp (upToBy .snd (.num 0) storeRound) (.pair c c'))
      (m + m' + 1 + (N * (5 * N.size + 30 + 2 * N.size + 17) + 1 + 1 + 9) + 1) :=
  h.unload.as fun _ g => many_spine g hn.ev.most
instance {s} [h : Ev E v (List.ofFn fun i : Fin n => i) s c m] : Ev E v (List.finRange n) s c m := List.ofFn_id n ▸ h
instance {s} [h : Ev E v (List.ofFn fun i : Fin n => i.val) s c m] : Ev E v (List.range n) s c m := by
  rw [← List.map_coe_finRange_eq_range, ← List.ofFn_eq_map]; exact h
/-- A list as a table on its places. -/
theorem listed_of_many : ∀ {l : List α} {w}, many r k l w → listed r (fun i : Fin l.length => l[i]) w
  | [], _, h => ⟨Fin.elim0, many_nil.1 h, fun i => i.elim0⟩
  | x :: l, _, h => by
    obtain ⟨u, t, rfl, g, g'⟩ := h.split; obtain ⟨f, rfl, e⟩ := listed_of_many g'
    exact ⟨Fin.cons u f, by rw [List.ofFn_succ]; rfl, fun i => by cases i using Fin.cases; exacts [g, e _]⟩
end Cost
