import KeyMoves.Proof.ShiftTools
import KeyMoves.Proof.Noting

/-! # A shift commutes with the reads of the adversary and of the signer, and from steps to courses -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k k' : ℕ → T.V} {σ : Shift T} {st : State T} {t t' δ : Pos T → Val T} {A : Prop} {p n : ℕ}

theorem look_shift {key w} (h : A → δ (some key, D.H w) = 0) : Moved σ t (t + δ) A (step D C k (.look key w) st) (step D C k' (.look key w) (st.shift σ)) :=
  .guard .rfl fun _ => .get (val_read ..) (val_read ..) <| .done (fun hA => by rw [Pi.add_apply, h hA, add_zero]) fun _ => rfl
theorem unwrap_shift {w} : Moved σ t t' A (step D C k (.unwrap w) st) (step D C k' (.unwrap w) (st.shift σ)) :=
  .guard .rfl fun _ => .done (fun _ => rfl) fun _ => rfl
theorem openSeal_shift {salt} (h : A → σ.bound salt = 0) : Moved σ t t' A (step D C k (.openSeal salt) st) (step D C k' (.openSeal salt) (st.shift σ)) :=
  .guard .rfl fun _ => .done (fun hA => by
    simp only [State.shift, List.filter_map, List.map_map, comp_def]
    exact List.map_congr_left fun y hy => by rw [show y.1 = salt by simpa using (List.mem_filter.1 hy).2, h hA, add_zero]) fun _ => rfl
theorem weights_shift {o e} (h : A → δ (some .common, D.H (.weights (D.H (.chain (D.H (.order o)) e)))) = 0) :
    Moved σ t (t + δ) A (step D C k (.weights o e) st) (step D C k' (.weights o e) (st.shift σ)) :=
  .guard .rfl fun _ => .get (val_read ..) (val_read ..) <| .done (fun hA => by rw [Pi.add_apply, h hA, add_zero]) fun _ => rfl
theorem showSeed_shift {su U} : Moved σ t t' A (step D C k (.showSeed p su U) st) (step D C k' (.showSeed p su U) (st.shift σ)) :=
  .same (seed_shift p su U) fun ⟨_, _⟩ _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => rfl
theorem sign_shift {body} : Moved σ t t' A (step D C k (.sign p n body) st) (step D C k' (.sign p n body) (st.shift σ)) :=
  .same (seat_shift p) fun ⟨_, _⟩ _ => .done (fun _ => rfl) fun _ => rfl
theorem point_shift {R} (h : A → σ.stored p R = 0) : Moved σ t t' A (step D C k (.point p R) st) (step D C k' (.point p R) (st.shift σ)) :=
  .same (member_shift p) fun _ _ => .bind (f := fun y : Stored T => y.shift σ p R) (Local.shift_lookup _ p R) fun _ _ =>
    .done (fun hA => by simp only [Stored.shift, h hA, add_zero]) fun _ => rfl
theorem piece_shift {kid U} (h : A → ∀ w ∈ (st.place p).works kid, ∀ s ∈ (st.place p).setups w.su, (δ (some (s.node U), D.H (.seed w.su U w.use))).1.1 = 0) :
    Moved σ t (t + δ) A (step D C k (.piece p kid U) st) (step D C k' (.piece p kid U) (st.shift σ)) :=
  .same rfl fun w hw => .same (seed_shift p _ U) fun ⟨s, _⟩ hs => .get (val_read ..) (val_read ..) <|
    .done (fun hA => by simp only [Pi.add_apply, Prod.fst_add, h hA w hw s (seed_of hs).1, add_zero]) fun _ => rfl
theorem stream_shift {su U use} (h : A → ∀ s ∈ (st.place p).setups su, δ (some (s.node U), D.H (.seed su U use)) = 0) :
    Moved σ t (t + δ) A (step D C k (.stream p su U use) st) (step D C k' (.stream p su U use) (st.shift σ)) :=
  .same (seed_shift p su U) fun ⟨s, _⟩ hs => .guard .rfl fun _ => .get (val_read ..) (val_read ..) <|
    .done (fun hA => by rw [Pi.add_apply, h hA s (seed_of hs).1, add_zero]) fun _ => rfl
theorem link_shift {su l} (h : A → ∀ s ∈ (st.place p).setups su, ∀ K j, (st.place p).seat = some (K, j) →
      δ (some (s.pair l), D.H (.link su (min j l) (max j l) (.other n))) = 0) :
    Moved σ t (t + δ) A (step D C k (.link p su l n) st) (step D C k' (.link p su l n) (st.shift σ)) :=
  .same (admitted_shift p su) fun ⟨s, j, _⟩ hs => .guard .rfl fun _ => .get (val_read ..) (val_read ..) <| .done (fun hA => by
    obtain ⟨⟨K, hK⟩, h₁, -⟩ := admitted_of hs
    rw [Pi.add_apply, h hA s h₁ K j hK, add_zero]) fun _ => rfl

/-! ## The reads that are answered from what was named -/
variable {nm : Named T} {k₀ k₁ : ℕ → T.V}
/-- The state of the places moves, and what was named stays. -/
abbrev MovedMid (σ : Shift T) (t t' : Pos T → Val T) (c c' : Code T (List (Val T) × State T × Named T)) : Prop :=
  Moves t t' True (fun r => (r.1, r.2.1.shift σ, r.2.2)) c c'
theorem midPoint_shift {name} (h : CompatMid D C σ k₀ t δ st (.point p name)) :
    MovedMid σ t t' (midStep D C k k₀ false (.point p name) (st, nm)) (midStep D C k k₁ false (.point p name) (st.shift σ, nm)) :=
  .same (member_shift p) fun ⟨K, j, G⟩ hm => .bind (f := fun y : Stored T => y.shift σ p name) (Local.shift_lookup _ p name) fun row hr =>
    .pure fun _ => by rw [h K j G (member_of hm).1 (member_of hm).2 row hr]
theorem midPiece_shift {kid U} (h : CompatMid D C σ k₀ t δ st (.piece p kid U)) :
    MovedMid σ t (t + δ) (midStep D C k k₀ false (.piece p kid U) (st, nm)) (midStep D C k k₁ false (.piece p kid U) (st.shift σ, nm)) := by
  refine .same (member_shift p) fun ⟨K, j, G⟩ _ => .same rfl fun w hw => .same (seed_shift p _ U) fun ⟨s, y⟩ hs => ?_
  let F (X : Finset ℕ) := (X, (t (some ((nm.seeds w.su).getD (namedSeeds D st w.su s) X), D.H (.seed w.su X w.use))).1.1)
  refine .get (val_mapM _ _ _ F fun X _ => rfl) (val_mapM _ _ _ F fun X hX => ?_) (.pure fun _ => rfl)
  rw [val_map, val_read, Option.map_some, Pi.add_apply, Prod.fst_add, Prod.fst_add,
    h w hw s (seed_of hs).1 (seed_of hs).2.1 X (by simpa using (List.mem_filter.1 hX).2), add_zero]
  rfl
theorem midStream_shift {su U use} (h : CompatMid D C σ k₀ t δ st (.stream p su U use)) :
    MovedMid σ t (t + δ) (midStep D C k k₀ false (.stream p su U use) (st, nm)) (midStep D C k k₁ false (.stream p su U use) (st.shift σ, nm)) :=
  .same (seed_shift p su U) fun ⟨s, _⟩ hs => .guard .rfl fun hr => .get (val_read ..) (val_read ..) <| .pure fun _ => by
    rw [Pi.add_apply, h s (seed_of hs).1 (seed_of hs).2.1 hr, add_zero]; rfl
theorem mid_of_step {c c' : Step T} (h : val t' c' = (val t c).map fun r => (r.1, r.2.shift σ)) :
    val t' ((fun r => (r.1, r.2, nm)) <$> c') = (val t ((fun r => (r.1, r.2, nm)) <$> c)).map fun r => (r.1, r.2.1.shift σ, r.2.2) := by
  rw [val_map, val_map, h, Option.map_map, Option.map_map]; rfl

/-! ## Courses -/
theorem host_shift {X : Type} {logs : X → Logs T} {f f' : Act T → X → Code T (List (Val T) × X)} (hf : ∀ x s, Plain (f x s)) (hf' : ∀ x s, Plain (f' x s))
    {g : X → X} (hg : ∀ s, logs (g s) = logs s) {s₀ : X} (h₀ : g s₀ = s₀) {xs : List (Act T)}
    (h : ∀ x ys, x :: ys <:+ xs → let s := stateAfter (host logs f) s₀ t ys; val t' (f' x (g s)) = (val t (f x s)).map fun r => (r.1, g r.2)) :
    stateAfter (host logs f') s₀ t' xs = g (stateAfter (host logs f) s₀ t xs) ∧ replies (host logs f') s₀ t' xs = replies (host logs f) s₀ t xs := by
  induction xs with
  | nil => exact ⟨h₀.symm, rfl⟩
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := ih fun y ys hy => h y ys (hy.trans (List.suffix_cons ..))
    simp only [stateAfter, replies, h₁, h₂, tabVal_host _ _ (hf ..), tabVal_host _ _ (hf' ..), h x xs (List.suffix_refl _)]
    cases val t (f x (stateAfter (host logs f) s₀ t xs)) <;> simp [hg]
theorem states_shift {xs : List (Act T)} (h : ∀ ys, ys <:+ xs → after D C k' t' ys = (after D C k t ys).shift σ) :
    states D C k' t' xs = (states D C k t xs).map (·.shift σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [states, states, List.map_cons, h _ (List.suffix_refl _), ih fun ys hy => h ys (hy.trans (List.suffix_cons ..))]

end KeyMoves
