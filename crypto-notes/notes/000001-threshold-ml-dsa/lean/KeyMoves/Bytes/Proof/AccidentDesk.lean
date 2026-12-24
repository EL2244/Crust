import KeyMoves.Bytes.Proof.Spy

/-! # What the desk of the translator reads and logs -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {G : Scene F} {α β η σ Q : Type} {R : Q → Type} {ω : (z : Spot T) → Spot.Val F z}

theorem serve_noDraw' {Z : Type} {V : Z → Type} {h : (c : Q) → σ → Prog Z V (R c × σ)} (hh : ∀ c s, NoDraw (h c s)) {p : Prog Q R α} (hp : NoDraw p) (s : σ) :
    NoDraw (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact hp.elim
  | ask c k ih => exact noDraw_bind (hh c s) fun r => ih _ (hp _) _
theorem serve_avoids {Z : Type} {V : Z → Type} {S : Z → Prop} {h : (c : Q) → σ → Prog Z V (R c × σ)} (hh : ∀ c s, Avoids S (h c s)) (p : Prog Q R α) (s : σ) :
    Avoids S (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask c k ih => exact (hh c s).bind fun r => ih _ _
theorem solve_serve_ask {Z : Type} {V : Z → Type} (ω : (z : Z) → V z) (h : (c : Q) → σ → Prog Z V (R c × σ)) (c : Q) (k : R c → Prog Q R α) (s : σ) :
    solve ω ((Prog.ask c k).serve h s) = solve ω ((k (solve ω (h c s)).1).serve h (solve ω (h c s)).2) := solve_bind ω (h c s) _
theorem serve_tracks {h : (c : Q) → σ → Deck F (R c × σ)} {I : σ → Seen F → Prop} (hh : ∀ c s l, I s l → I (solve ω (h c s)).2 (order ω (h c s) l))
    (p : Prog Q R α) {s l} (i : I s l) : I (solve ω (p.serve h s)).2 (order ω (p.serve h s) l) := by
  induction p generalizing s l with
  | ret a => exact i
  | draw l k ih => exact ih _ i
  | ask c k ih => rw [solve_serve_ask]; exact (order_bind (h c s) _ l).symm ▸ ih _ (hh c s l i)

/-- The term can be found by its string. -/
def Scene.finds (G : Scene F) (t : Term T) : Bool := (G.shown t (Raw.zero F)).isSome
theorem Scene.finds_of {t : Term T} {r s} (e : G.shown t r = some s) : G.finds t = true := by cases t <;> first | rfl | cases e
/-- The entries of the book are those of the table. -/
def Book.Of (ω : (z : Spot T) → Spot.Val F z) (b : Book F) : Prop := ∀ t r, b.got t = some r → r = ω (.inr t)
def Desk.keep (e : Desk F) (t : Term T) (r : Raw F) : Desk F := match t with
  | .sig .. => e
  | t => { e with book.got := update e.book.got t (some r) }
def Desk.log (b : Bool) (e : Desk F) : List ℕ := if b then e.miss else e.lost
def Book.Fails (G : Scene F) (b : Bool) (x : Book F) (s : ℕ) : Prop := if b then x.find G s = none else x.sum G s = none
theorem Desk.keep_cases (e : Desk F) (t r) : (e.keep t r = e ∧ G.finds t = false) ∨ e.keep t r = { e with book.got := update e.book.got t (some r) } := by
  cases t <;> first | exact .inr rfl | exact .inl ⟨rfl, rfl⟩

variable {h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)} {y : Desk F × η}
theorem inner_act (x) : inner G h (.act x) y = (fun r => (r.1, y.1, r.2)) <$> (h x y.2).via readPos := by
  simp only [inner, desk, serve_map, serve_call, outer, Functor.map_map]
theorem inner_read (t) : inner G h (.read t) y = if ∃ k, t = .sec k then pure (Raw.zero F, y) else (fun r => (r, y.1.keep t r, y.2)) <$> readTerm t := by
  cases t <;> simp [inner, desk, outer, Desk.keep]
theorem via_avoids (p : KeyMoves.Tab (On T) α) : Avoids (fun z => ∃ t, z = .inr t) (p.via (readPos (F := F))) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨by simp, ih⟩
theorem via_noDraw {p : KeyMoves.Tab (On T) α} (hp : NoDraw p) : NoDraw (p.via (readPos (F := F))) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem via_order (p : KeyMoves.Tab (On T) α) (l) : order ω (p.via readPos) l = l := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih => exact ih _
theorem Avoids.mono {Z : Type} {V : Z → Type} {S S' : Z → Prop} {p : Prog Z V α} (hp : Avoids S p) (i : ∀ z, S' z → S z) : Avoids S' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨fun e => hp.1 (i z e), fun v => ih v (hp.2 v)⟩
theorem inner_noDraw (hh : ∀ x z, NoDraw (h x z)) (c y) : NoDraw (inner G h c y) := by
  rcases c with x | t | _
  · rw [inner_act]; exact noDraw_map _ (via_noDraw (hh _ _))
  · rw [inner_read]; split; exacts [trivial, fun _ => trivial]
  · trivial
theorem inner_avoids (c y) : Avoids (fun z => ∃ k, z = .inr (.sec k)) (inner G h c y) := by
  rcases c with x | t | _
  · rw [inner_act]; exact ((via_avoids _).mono fun _ ⟨_, e⟩ => ⟨_, e⟩).map _
  · rw [inner_read]; split
    · trivial
    · rename_i n; exact ⟨fun ⟨k, e⟩ => n ⟨k, Sum.inr.inj e⟩, fun _ => trivial⟩
  · trivial
/-- What one call does to the desk and to the list of terms that were read. -/
theorem inner_cases (c y) (l : Seen F) : let e := (solve ω (inner G h c y)).2.1
    (e = y.1 ∧ order ω (inner G h c y) l = l ∧ Avoids (fun z => ∃ t, z = .inr t) (inner G h c y)) ∨
    (∃ t, e = y.1.keep t (ω (.inr t)) ∧ order ω (inner G h c y) l = Seen.add (.inr t) (ω (.inr t)) l ∧ Avoids (· ≠ .inr t) (inner G h c y)) ∨
    ∃ m m' g, c = .note m m' g ∧ order ω (inner G h c y) l = l ∧ e = { y.1 with
      miss := y.1.miss ++ m.filter fun s => y.1.book.find G s = none, lost := y.1.lost ++ m'.filter fun s => y.1.book.sum G s = none, guess := y.1.guess ++ g } := by
  rcases c with x | t | ⟨m, m', g⟩
  · exact .inl (by rw [inner_act, solve_map, order_map, via_order]; exact ⟨rfl, rfl, (via_avoids _).map _⟩)
  · rw [inner_read]; split
    exacts [.inl ⟨rfl, rfl, trivial⟩, .inr (.inl ⟨t, rfl, rfl, by simp, fun _ => trivial⟩)]
  · exact .inr (.inr ⟨m, m', g, rfl, rfl, rfl⟩)
structure Desk.Later (e e' : Desk F) (n : ℕ) : Prop where
  has : ∀ t, e.book.Has t → e'.book.Has t
  log : ∀ b, e.log b ⊆ e'.log b
  guess : e.guess ⊆ e'.guess
  logs : e'.miss.length + e'.lost.length ≤ e.miss.length + e.lost.length + n
  miss : e'.miss.length ≤ e.miss.length + n
  guesses : e'.guess.length ≤ e.guess.length + n
theorem Desk.Later.refl (e : Desk F) (n) : e.Later e n := ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, by omega, by omega, by omega⟩
theorem Desk.Later.trans {e e' e'' : Desk F} {n m} (a : e.Later e' n) (b : e'.Later e'' m) : e.Later e'' (n + m) :=
  ⟨fun t h => b.has t (a.has t h), fun x _ h => b.log x (a.log x h), fun _ h => b.guess (a.guess h), by have := a.logs; have := b.logs; omega,
    by have := a.miss; have := b.miss; omega, by have := a.guesses; have := b.guesses; omega⟩
theorem has_update {g : Term T → Option (Raw F)} {t t' r} : (update g t (some r) t').isSome ↔ t' = t ∨ (g t').isSome := by
  by_cases e : t' = t <;> simp [e]
theorem inner_later (c : Beg T) (y : Desk F × η) : y.1.Later (solve ω (inner G h c y)).2.1 c.cost := by
  rcases inner_cases (G := G) (h := h) (ω := ω) c y [] with ⟨e, -⟩ | ⟨t, e, -⟩ | ⟨m, m', g, rfl, -, e⟩ <;> rw [e]
  · exact .refl ..
  · rcases y.1.keep_cases (G := G) t (ω (.inr t)) with e | e
    · rw [e.1]; exact .refl ..
    · rw [e]; exact { Desk.Later.refl y.1 _ with has := fun _ x => has_update.2 (.inr x) }
  · have a := List.length_filter_le (fun s => y.1.book.find G s = none) m
    have b := List.length_filter_le (fun s => y.1.book.sum G s = none) m'
    refine ⟨fun _ h => h, fun b => by cases b <;> exact List.subset_append_left .., List.subset_append_left .., ?_, ?_, ?_⟩ <;>
      simp only [List.length_append, Beg.cost] <;> omega
theorem inner_of (c) (o : y.1.book.Of ω) : (solve ω (inner G h c y)).2.1.book.Of ω := by
  rcases inner_cases (G := G) (h := h) (ω := ω) c y [] with ⟨e, -⟩ | ⟨t, e, -⟩ | ⟨m, m', g, rfl, -, e⟩ <;> rw [e]
  · exact o
  · rcases y.1.keep_cases (G := G) t (ω (.inr t)) with e | e
    · rwa [e.1]
    · rw [e]; intro t' r x
      by_cases n : t' = t
      · subst n; simpa using x.symm
      · exact o t' r (by simpa [n] using x)
  · exact o
theorem inner_reset (c) {t d} (f : G.finds t) (n : ¬ (solve ω (inner G h c y)).2.1.book.Has t) :
    solve (reset ω (.inr t) d) (inner G h c y) = solve ω (inner G h c y) := by
  rcases inner_cases (G := G) (h := h) (ω := ω) c y [] with ⟨-, -, a⟩ | ⟨t', e, -, a⟩ | ⟨m, m', g, rfl, -⟩
  · exact (a.mono fun _ e => ⟨t, e⟩).solve ..
  · refine (a.mono ?_).solve ..
    rintro _ rfl ⟨⟩
    rcases y.1.keep_cases (G := G) t (ω (.inr t)) with x | x
    · simp [x.2] at f
    · rw [e, x] at n; exact n (has_update.2 (.inl rfl))
  · rfl

/-- The desk after a program. -/
def last (G : Scene F) (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (ω : (z : Spot T) → Spot.Val F z) (p : Tr F α) (y : Desk F × η) : Desk F :=
  (solve ω (p.serve (inner G h) y)).2.1
theorem last_later {p : Tr F α} {n} (hp : p.Spent Beg.cost n) (y : Desk F × η) : y.1.Later (last G h ω p y) n := by
  induction p generalizing y n with
  | ret a => exact .refl ..
  | draw l k ih => exact ih _ (hp _) y
  | ask c k ih =>
    have := (inner_later (G := G) (h := h) (ω := ω) c y).trans (ih _ (hp.2 (solve ω (inner G h c y)).1) _)
    rw [Nat.add_sub_cancel' hp.1] at this
    rwa [last, solve_serve_ask]
theorem last_log (p : Tr F α) (y : Desk F × η) (b) : y.1.log b ⊆ (last G h ω p y).log b := by
  induction p generalizing y with
  | ret a => exact fun _ h => h
  | draw l k ih => exact ih _ y
  | ask c k ih => rw [last, solve_serve_ask]; exact fun _ x => ih _ _ ((inner_later c y).log b x)
/-- A string is logged before the terms that it misses are read. -/
theorem logged (p : Tr F α) {b s} (o : y.1.book.Of ω) (m : s ∈ (last G h ω p y).log b) : s ∈ y.1.log b ∨ ∃ x : Book F, x.Of ω ∧ x.Fails G b s ∧
    (∀ t, y.1.book.Has t → x.Has t) ∧ ∀ t d, G.finds t → ¬ x.Has t → s ∈ (last G h (reset ω (.inr t) d) p y).log b := by
  induction p generalizing y with
  | ret a => exact .inl m
  | draw l k ih => exact ih _ o m
  | ask c k ih =>
    rw [last, solve_serve_ask] at m
    rcases ih _ (inner_of c o) m with a | ⟨x, o', f, up, a⟩
    · rcases inner_cases (G := G) (h := h) (ω := ω) c y [] with ⟨e, -⟩ | ⟨t, e, -⟩ | ⟨l, l', g, rfl, -, e⟩
      · exact .inl (e ▸ a)
      · refine .inl ?_
        rw [e] at a
        rcases y.1.keep_cases (G := G) t (ω (.inr t)) with x | x
        exacts [x.1 ▸ a, by rw [x] at a; exact a]
      · by_cases old : s ∈ y.1.log b
        · exact .inl old
        refine .inr ⟨y.1.book, o, ?_, fun _ x => x, fun t d _ _ => by rw [last, solve_serve_ask]; exact last_log _ _ b a⟩
        rw [e] at a
        cases b <;> simp_all [Desk.log, Book.Fails]
    · refine .inr ⟨x, o', f, fun t m => up t ((inner_later c y).has t m), fun t d f n => ?_⟩
      rw [last, solve_serve_ask, inner_reset c f fun m => n (up t m)]
      exact a t d f n

end KeyMoves.Bytes
