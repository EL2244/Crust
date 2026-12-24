import KeyMoves.Bytes.Proof.AccidentDesk

/-! # What the namer reads, and both worlds as one program -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {G : Scene F} {α η σ τ : Type} {ω : (z : Spot T) → Spot.Val F z}

/-- The book of the namer against the list of terms that were read. The terms in `E` were read by the translator. -/
structure Tracks (G : Scene F) (ω : (z : Spot T) → Spot.Val F z) (g : Term T → Option (Raw F)) (n : List (Term T)) (E : Term T → Prop) (l : Seen F) : Prop where
  true : l.True ω
  of : ∀ t r, g t = some r → r = ω (.inr t)
  named : ∀ t, (g t).isSome → t ∈ n ∧ t ∈ l.map (·.1)
  back : ∀ t ∈ l.map (·.1), G.finds t → (g t).isSome ∨ E t
variable {g₀ : Term T → Option (Raw F)} {n : List (Term T)} {E E' : Term T → Prop} {l : Seen F}
theorem mem_add {t t' : Term T} {r} : t' ∈ (Seen.add (.inr t) r l).map (·.1) ↔ t' = t ∨ t' ∈ l.map (·.1) := by
  simp only [Seen.add]; split
  · exact ⟨.inr, fun h => h.elim (· ▸ ‹_›) id⟩
  · simp
theorem Tracks.add (a : Tracks G ω g₀ n E l) {t} (up : ∀ x, E x → E' x) (e : G.finds t → E' t) : Tracks G ω g₀ n E' (Seen.add (.inr t) (ω (.inr t)) l) :=
  ⟨a.true.order (readTerm t), a.of, fun x h => ⟨(a.named x h).1, mem_add.2 (.inr (a.named x h).2)⟩,
    fun x h f => (mem_add.1 h).elim (fun h => .inr (h ▸ e (h ▸ f))) fun h => (a.back x h f).imp_right (up x)⟩
theorem Tracks.fresh {u : Store F} (a : Tracks G ω u.book.got u.named E l) (t) :
    Tracks G ω (solve ω (u.fresh t)).2.book.got (solve ω (u.fresh t)).2.named E (order ω (u.fresh t) l) := by
  unfold Store.fresh
  generalize (if u.book.Has t then Term.spare u.named.length else t) = t
  refine ⟨a.true.order _, fun x r h => ?_, fun x h => ?_, fun x h f => ?_⟩
  · replace h : update u.book.got t (some (ω (.inr t))) x = some r := h
    by_cases e : x = t
    · subst e; simpa using h.symm
    · exact a.of x r (by simpa [e] using h)
  · exact (has_update.1 h).elim (fun e => ⟨e ▸ List.mem_cons_self, mem_add.2 (.inl e)⟩) fun h => ⟨List.mem_cons_of_mem _ (a.named x h).1, mem_add.2 (.inr (a.named x h).2)⟩
  · exact (mem_add.1 h).elim (fun e => .inl (has_update.2 (.inl e))) fun h => (a.back x h f).imp_left fun h => has_update.2 (.inr h)
theorem fresh_noDraw (u : Store F) (t) : NoDraw (u.fresh t) := fun _ => trivial
theorem namer_noDraw (c u) : NoDraw (namer G c u) := by
  rcases c with (z | o | ⟨p, K, j, m⟩ | (x | _) | _ | _ | _) | f <;> simp only [namer, Store.answer]
  · split
    · trivial
    · split
      · split; exacts [noDraw_map _ (fresh_noDraw _ _), fun _ => trivial]
      · exact noDraw_map _ (fresh_noDraw _ _)
  · split; exacts [trivial, noDraw_map _ (fresh_noDraw _ _)]
  · split; exacts [trivial, noDraw_map _ (fresh_noDraw _ _)]
  · split; exacts [trivial, noDraw_bind (fresh_noDraw _ _) fun _ => noDraw_bind (fresh_noDraw _ _) fun _ => trivial]
  all_goals first | trivial | exact fun _ => trivial
theorem namer_tracks (c) (u : Store F) (l) (a : Tracks G ω u.book.got u.named E l) :
    Tracks G ω (solve ω (namer G c u)).2.book.got (solve ω (namer G c u)).2.named E (order ω (namer G c u) l) := by
  rcases c with (z | o | ⟨p, K, j, m⟩ | (x | _) | _ | ⟨p, d⟩ | _) | f <;> simp only [namer, Store.answer]
  · split
    · exact a
    · split
      · split; exacts [a.fresh _, a]
      · exact a.fresh _
  · split; exacts [a, a.fresh _]
  · split; exacts [a, a.fresh _]
  · split; exacts [a, (a.fresh _).fresh _]
  · exact a
  · exact a
  · exact a.add (t := .sig u.signed.length p d) (fun _ h => h) nofun
  · exact a
  · exact a

variable {h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)} {g : @Move T → σ → Prog (Told F) Told.Ans (@Answer T × σ)}
  {g' : @Move T → τ → Tr F (@Answer T × τ)}
theorem inner_tracks (c) (y : Desk F × η) (l) (a : Tracks G ω g₀ n y.1.book.Has l) :
    Tracks G ω g₀ n (solve ω (inner G h c y)).2.1.book.Has (order ω (inner G h c y) l) := by
  have up := (inner_later (G := G) (h := h) (ω := ω) c y).has
  rcases inner_cases (G := G) (h := h) (ω := ω) c y l with ⟨e, o, -⟩ | ⟨t, e, o, -⟩ | ⟨m, m', x, rfl, o, e⟩ <;> rw [o]
  · rwa [e]
  · refine a.add up fun f => ?_
    rcases y.1.keep_cases (G := G) t (ω (.inr t)) with x | x
    · simp [x.2] at f
    · rw [e, x]; exact has_update.2 (.inl rfl)
  · rwa [e]
theorem last_guess (p : Tr F α) (y : Desk F × η) : y.1.guess ⊆ (last G h ω p y).guess := by
  induction p generalizing y with
  | ret a => exact fun _ h => h
  | draw l k ih => exact ih _ y
  | ask c k ih => rw [last, solve_serve_ask]; exact fun _ x => ih _ _ ((inner_later c y).guess x)

variable (G h g g') in
/-- One move in both worlds, with the reply of the translator. -/
def joint (m : @Move T) (z : (σ × Store F) × τ × Desk F × η) : Deck F (@Answer T × (σ × Store F) × τ × Desk F × η) := do
  let r ← onBytes G g m z.1; let r' ← onTable G h g' m z.2; pure (r'.1, r.2, r'.2)
variable {A : Prog (@Move T) (fun _ => @Answer T) α}
theorem solve_joint (m z) : solve ω (joint G h g g' m z) =
    ((solve ω (onTable G h g' m z.2)).1, (solve ω (onBytes G g m z.1)).2, (solve ω (onTable G h g' m z.2)).2) := by
  simp only [joint, solve_bind, solve_pure]
theorem joint_noDraw (hh : ∀ x z, NoDraw (h x z)) (hg : ∀ m z, NoDraw (g m z)) (hg' : ∀ m z, NoDraw (g' m z)) (m z) : NoDraw (joint G h g g' m z) :=
  noDraw_bind (noDraw_map _ (serve_noDraw' namer_noDraw (hg _ _) _)) fun _ =>
    noDraw_bind (noDraw_map _ (serve_noDraw' (inner_noDraw hh) (hg' _ _) _)) fun _ => trivial
theorem table_last (y : τ × Desk F × η) : (solve ω (A.serve (onTable G h g') y)).2.2.1 = last G h ω (A.serve g' y.1) y.2 := by
  rw [last, serve_serve_pair, solve_map]; rfl
theorem joint_last (z) : (solve ω (A.serve (joint G h g g') z)).2.2.2.1 = last G h ω (A.serve g' z.2.1) z.2.2 := by
  rw [← table_last]
  induction A generalizing z with
  | ret a => rfl
  | draw l k ih => exact ih _ z
  | ask m k ih => rw [solve_serve_ask, solve_serve_ask, ih, solve_joint]
theorem dies_shape {N M z y} (d : Dies G h g g' N M ω A z y) (a : Tracks G ω z.2.book.got z.2.named y.2.1.book.Has l) : ∃ (u : Store F) (e : Desk F) (L : Seen F),
    L <:+ order ω (A.serve (joint G h g g') (z, y)) l ∧ Tracks G ω u.book.got u.named (fun _ => False) L ∧ u.found G ≤ N ∧ u.caps ≤ M ∧
    ¬ (G.case ω e).Good u.book ∧ (∀ b, e.log b ⊆ (last G h ω (A.serve g' y.1) y.2).log b) ∧ e.guess ⊆ (last G h ω (A.serve g' y.1) y.2).guess := by
  induction A generalizing z y l with
  | ret a => exact d.elim
  | draw q k ih => exact ih _ d a
  | ask m k ih =>
    obtain ⟨pre, d⟩ := d
    have a₁ : Tracks G ω (solve ω (onBytes G g m z)).2.2.book.got (solve ω (onBytes G g m z)).2.2.named (fun _ => False) (order ω (onBytes G g m z) l) := by
      rw [onBytes, solve_map, order_map]
      exact serve_tracks (I := fun (u : Store F) l => Tracks G ω u.book.got u.named (fun _ => False) l) namer_tracks _
        { a with back := fun t x f => .inl ((a.back t x f).elim id (pre t)) }
    have o : order ω ((Prog.ask m k).serve (joint G h g g') (z, y)) l = order ω ((k (solve ω (onTable G h g' m y)).1).serve (joint G h g g')
        ((solve ω (onBytes G g m z)).2, (solve ω (onTable G h g' m y)).2)) (order ω (onTable G h g' m y) (order ω (onBytes G g m z) l)) := by
      refine (order_bind (joint G h g g' m (z, y)) _ l).trans ?_
      rw [solve_joint, joint, order_bind, order_bind]; rfl
    have t : last G h ω ((Prog.ask m k).serve g' y.1) y.2 =
        last G h ω ((k (solve ω (onTable G h g' m y)).1).serve g' (solve ω (onTable G h g' m y)).2.1) (solve ω (onTable G h g' m y)).2.2 := by
      rw [← table_last, ← table_last, solve_serve_ask]
    rw [o, t]
    split at d
    · refine ih _ d ?_
      rw [onTable, solve_map, order_map]
      exact serve_tracks (I := fun (y : Desk F × η) l => Tracks G ω _ _ y.1.book.Has l) inner_tracks _ { a₁ with back := fun t x f => (a₁.back t x f).imp_right False.elim }
    · exact ⟨_, _, _, (suffix_order ..).trans (suffix_order ..), a₁, d.1, d.2, ‹_›, fun b => last_log _ _ b, last_guess _ _⟩

end KeyMoves.Bytes
