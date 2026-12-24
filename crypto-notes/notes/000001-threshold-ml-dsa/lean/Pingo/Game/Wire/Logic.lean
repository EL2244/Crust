import Pingo.Game.Wire.Run

/-! # Pingo: rules for pieces of a step

`Tri` speaks of a piece of the mirror alone, `Both` of a real piece beside it, and `Runs` of public steps on both sides. The rules
take any claim on the end. A rule for a sequence asks that the rest of the piece is `Steady`, which it finds by itself. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β γ δ ι : Type}

theorem coupled_self (p : PMF α) : Coupled (fun a b => a = b ∧ a ∈ p.support) 1 0 p p := fun F F' _ h => by
  simpa using mean_mono p fun a ha => h a a ⟨rfl, ha⟩
theorem coupled_seq {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF γ} {f' : β → PMF δ}
    (c : Coupled Rel 1 0 p p') (c' : ∀ a b, Rel a b → Coupled Rel' 1 0 (f a) (f' b)) : Coupled Rel' 1 0 (p.bind f) (p'.bind f') := by
  simpa using c.bind c'

theorem coupled_support {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') :
    Coupled (fun a b => Rel a b ∧ b ∈ p'.support) 1 0 p p' := fun F F' h1 h => by
  refine (c F (fun b => if b ∈ p'.support then F' b else 1) h1 fun a b r => ?_).trans ?_
  · split; exacts [h a b ⟨r, ‹_›⟩, h1 a]
  · gcongr; exact mean_mono p' fun b hb => (if_pos hb).le
theorem finRange_split {n : ℕ} {l₁ l₂ : List (Fin n)} {i} (e : List.finRange n = l₁ ++ i :: l₂) : l₁.length = i := by
  have h : l₁.length < (List.finRange n).length := by simp [e]
  have : (List.finRange n)[l₁.length] = i := by simp [e]
  rw [← this, List.getElem_finRange]; rfl

namespace Ctx
variable {X : Ctx Γ} {s : Mir Γ} {L : Rec Γ}
/-- Each run of the piece `m` of the mirror ends the likeness or meets `Q`. -/
def Tri (X : Ctx Γ) (m : M Γ α) (s : Mir Γ) (L : Rec Γ) (Q : α → Mir Γ → Rec Γ → Prop) : Prop :=
  ∀ r ∈ (M.run X.g m s L).support, Broken X.C r.1.2 r.2 ∨ Q r.1.1 r.1.2 r.2

namespace Tri
variable {Q Q' : α → Mir Γ → Rec Γ → Prop} {m : M Γ α}
theorem mono (h : X.Tri m s L Q) (k : ∀ a s' L', Q a s' L' → Q' a s' L') : X.Tri m s L Q' :=
  fun r hr => (h r hr).imp_right (k _ _ _)
theorem and (h : X.Tri m s L Q) (h' : X.Tri m s L Q') : X.Tri m s L fun a s' L' => Q a s' L' ∧ Q' a s' L' :=
  fun r hr => (h r hr).elim .inl fun a => (h' r hr).imp_right (⟨a, ·⟩)
/-- The claim may use that the likeness has not ended, and that the state has grown. -/
theorem whole (h : X.Tri m s L fun a s' L' => ¬ Broken X.C s' L' → Grows s L s' L' → Q a s' L') (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Tri m s L Q := fun r hr => (Classical.em _).imp_right fun n => ((h r hr).resolve_left n) n (st.grows _ _ _ r hr)
theorem broken (h : Broken X.C s L) (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri m s L Q :=
  fun r hr => .inl (h.grows (st.grows _ _ _ r hr))
/-- The proof may use that the likeness has not ended at the start. -/
theorem unbroken (h : ¬ Broken X.C s L → X.Tri m s L Q) (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri m s L Q :=
  (Classical.em _).elim (broken · st) h
theorem sure {a s' L'} (e : M.run X.g m s L = .pure ((a, s'), L')) (h : Q a s' L') : X.Tri m s L Q := fun r hr => by
  rw [e, PMF.mem_support_pure_iff] at hr; subst hr; exact .inr h
theorem drawn {p : PMF β} {φ} (e : M.run X.g m s L = p.map φ) (h : ∀ x ∈ p.support, Q (φ x).1.1 (φ x).1.2 (φ x).2) :
    X.Tri m s L Q := fun r hr => by
  rw [e, PMF.mem_support_map_iff] at hr; obtain ⟨x, hx, rfl⟩ := hr; exact .inr (h x hx)
theorem pure {a : α} (h : Q a s L) : X.Tri (pure a) s L Q := sure rfl h
theorem bind {m : M Γ β} {f : β → M Γ α} (h : X.Tri m s L fun b s' L' => X.Tri (f b) s' L' Q) (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Tri (m >>= f) s L Q := fun r hr => by
  rw [M.run_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  exact (h u hu).elim (fun b => broken b (st _) r hr) fun k => k r hr
theorem seq {m : M Γ β} {f : β → M Γ α} {P} (h : X.Tri m s L P) (k : ∀ b s' L', P b s' L' → X.Tri (f b) s' L' Q)
    (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri (m >>= f) s L Q := bind (h.mono k) st
theorem map {m : M Γ β} {f : β → α} (h : X.Tri m s L fun b => Q (f b)) : X.Tri (f <$> m) s L Q := fun r hr => by
  rw [M.run_map, PMF.mem_support_map_iff] at hr; obtain ⟨x, hx, rfl⟩ := hr; exact h x hx
/-- A first piece with a certain end. -/
theorem after {m : M Γ β} {f : β → M Γ α} {b s' L'} (e : M.run X.g m s L = .pure ((b, s'), L')) (h : X.Tri (f b) s' L' Q) :
    X.Tri (m >>= f) s L Q := fun r hr => by
  rw [M.run_bind, e, PMF.pure_bind] at hr; exact h r hr
theorem get_seq {f : Mir Γ → M Γ α} (h : X.Tri (f s) s L Q) : X.Tri (get >>= f) s L Q := h
theorem book_seq {f : Book Γ → M Γ α} (h : X.Tri (f s.book) s L Q) : X.Tri (M.book >>= f) s L Q := h
theorem change_seq {k} {f : Unit → M Γ α} (h : X.Tri (f ()) { s with book := k s.book } L Q) : X.Tri (M.change k >>= f) s L Q := h
theorem alter_seq {k} {f : Unit → M Γ α} (h : X.Tri (f ()) { s with truth := k s.truth } L Q) : X.Tri (M.alter k >>= f) s L Q := h
theorem change {k} {Q : Unit → Mir Γ → Rec Γ → Prop} (h : Q () { s with book := k s.book } L) : X.Tri (M.change k) s L Q := sure rfl h
theorem mint {z : Ora Γ} {Q : z.Ans → Mir Γ → Rec Γ → Prop} (b : ¬ s.truth.bad) (h : Q (X.g z) s (⟨.mint z, X.g z⟩ :: L)) :
    X.Tri (M.mint z) s L Q := sure (M.run_mint _ _ b z) h
/-- An allowed call of the inner game. -/
theorem inner {x : Inner Γ} {Q : x.Ans → Mir Γ → Rec Γ → Prop} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick x)
    (h : X.Tri (M.truth X.C X.p.key X.part s.ledger x) s L fun a s' L' => Q a { s' with ledger := ⟨x, a⟩ :: s'.ledger } L') :
    X.Tri (M.inner X.C X.p.key X.part x) s L Q := fun r hr => by
  rw [M.run_inner _ _ ok, PMF.mem_support_map_iff] at hr; obtain ⟨u, hu, rfl⟩ := hr; exact h u hu
/-- An allowed call with a certain answer. -/
theorem inner_sure {x : Inner Γ} {Q : x.Ans → Mir Γ → Rec Γ → Prop} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick x) (st : Straight x) {a t}
    (e : Game.truth X.C X.p.key X.part s.ledger x s.truth = Pure.pure (a, t))
    (h : Q a { s with truth := t, ledger := ⟨x, a⟩ :: s.ledger } L) : X.Tri (M.inner X.C X.p.key X.part x) s L Q :=
  sure (M.run_sure _ _ ok st e) h
/-- Loops, with an invariant that reads the items so far and the value so far. -/
theorem foldlM {f : α → ι → M Γ α} (I : List ι → α → Mir Γ → Rec Γ → Prop) {l : List ι} {a : α} (h : I [] a s L)
    (step : ∀ l₁ i l₂ a s L, l = l₁ ++ i :: l₂ → I l₁ a s L → X.Tri (f a i) s L (I (l₁ ++ [i]))) (k : ∀ a s L, I l a s L → Q a s L)
    (st : ∀ a i, Steady (f a i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri (l.foldlM f a) s L Q := by
  suffices ∀ l₂ l₁ a s L, l = l₁ ++ l₂ → I l₁ a s L → X.Tri (l₂.foldlM f a) s L Q from this l [] a s L rfl h
  intro l₂
  induction l₂ with
  | nil => exact fun l₁ a s L e h => pure (k _ _ _ (by simpa [e] using h))
  | cons i l₂ ih =>
    intro l₁ a s L e h
    rw [List.foldlM_cons]
    exact seq (step l₁ i l₂ a s L e h) (fun b s' L' h => ih _ b s' L' (by simp [e]) h) fun b => Steady.folds st _ _
theorem forM {f : ι → M Γ PUnit} {Q : PUnit → Mir Γ → Rec Γ → Prop} (I : List ι → Mir Γ → Rec Γ → Prop) {l : List ι} (h : I [] s L)
    (step : ∀ l₁ i l₂ s L, l = l₁ ++ i :: l₂ → I l₁ s L → X.Tri (f i) s L fun _ => I (l₁ ++ [i])) (k : ∀ s L, I l s L → Q ⟨⟩ s L)
    (st : ∀ i, Steady (f i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri (l.forM f) s L Q := by
  suffices ∀ l₂ l₁ s L, l = l₁ ++ l₂ → I l₁ s L → X.Tri (l₂.forM f) s L Q from this l [] s L rfl h
  intro l₂
  induction l₂ with
  | nil => exact fun l₁ s L e h => pure (k _ _ (by simpa [e] using h))
  | cons i l₂ ih =>
    intro l₁ s L e h
    exact seq (f := fun _ => l₂.forM f) (step l₁ i l₂ s L e h) (fun _ s' L' h => ih _ s' L' (by simp [e]) h) fun b => Steady.fors st _
theorem mapM {f : ι → M Γ β} {Q : List β → Mir Γ → Rec Γ → Prop} (I : List ι → List β → Mir Γ → Rec Γ → Prop) {l : List ι} (h : I [] [] s L)
    (step : ∀ l₁ i l₂ v s L, l = l₁ ++ i :: l₂ → v.length = l₁.length → I l₁ v s L →
      X.Tri (f i) s L fun b => I (l₁ ++ [i]) (v ++ [b]))
    (k : ∀ v s L, v.length = l.length → I l v s L → Q v s L) (st : ∀ i, Steady (f i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri (l.mapM f) s L Q := by
  suffices ∀ l₂ l₁ v s L, l = l₁ ++ l₂ → v.length = l₁.length → I l₁ v s L → X.Tri (l₂.mapM f) s L fun u => Q (v ++ u) from
    this l [] [] s L rfl rfl h
  intro l₂
  induction l₂ with
  | nil => exact fun l₁ v s L e n h => pure (k _ _ _ (by simpa [e] using n) (by simpa [e] using h))
  | cons i l₂ ih =>
    intro l₁ v s L e n h
    rw [List.mapM_cons]
    have := fun b => Steady.seq (Steady.maps st l₂) fun u => Steady.pure (b :: u)
    exact seq (step l₁ i l₂ v s L e n h) (fun b s' L' h => seq (ih _ _ s' L' (by simp [e]) (by simp [n]) h) fun u _ _ h =>
      pure (by simpa using h)) this
/-- The same over all numbers below `n`. The invariant reads the count of passes. -/
theorem foldlM_range {n : ℕ} {f : α → Fin n → M Γ α} (I : ℕ → α → Mir Γ → Rec Γ → Prop) {a : α} (h : I 0 a s L)
    (step : ∀ (i : Fin n) a s L, I i a s L → X.Tri (f a i) s L (I (i + 1))) (k : ∀ a s L, I n a s L → Q a s L)
    (st : ∀ a i, Steady (f a i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri ((List.finRange n).foldlM f a) s L Q :=
  foldlM (fun l => I l.length) h (fun l₁ i l₂ a s L e h => by simpa [finRange_split e] using step i a s L (finRange_split e ▸ h))
    (fun a s L h => k a s L (by simpa using h)) st
theorem forM_range {n : ℕ} {f : Fin n → M Γ PUnit} {Q : PUnit → Mir Γ → Rec Γ → Prop} (I : ℕ → Mir Γ → Rec Γ → Prop) (h : I 0 s L)
    (step : ∀ (i : Fin n) s L, I i s L → X.Tri (f i) s L fun _ => I (i + 1)) (k : ∀ s L, I n s L → Q ⟨⟩ s L)
    (st : ∀ i, Steady (f i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Tri ((List.finRange n).forM f) s L Q :=
  forM (fun l => I l.length) h (fun l₁ i l₂ s L e h => by simpa [finRange_split e] using step i s L (finRange_split e ▸ h))
    (fun s L h => k s L (by simpa using h)) st
/-- The values so far are the first places of a vector, which starts at any `v`. -/
theorem mapM_range {n : ℕ} {f : Fin n → M Γ β} {Q : List β → Mir Γ → Rec Γ → Prop} (I : ℕ → (Fin n → β) → Mir Γ → Rec Γ → Prop) {v} (h : I 0 v s L)
    (step : ∀ (i : Fin n) v s L, I i v s L → X.Tri (f i) s L fun b => I (i + 1) (update v i b))
    (k : ∀ v s L, I n v s L → Q (List.ofFn v) s L) (st : ∀ i, Steady (f i) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Tri ((List.finRange n).mapM f) s L Q := by
  refine mapM (fun l u s L => ∃ v, I l.length v s L ∧ ∀ i : Fin n, ∀ e : i < u.length, u[i.val] = v i) ⟨v, h, by simp⟩
    (fun l₁ i l₂ u s L e m ⟨v, h, q⟩ => (step i v s L (finRange_split e ▸ h)).mono fun b s' L' h => ⟨update v i b, ?_, fun i' e' => ?_⟩)
    (fun u s L m ⟨v, h, q⟩ => ?_) st
  · simpa [finRange_split e] using h
  · have := finRange_split e
    by_cases c : i' = i
    · subst c; simp [List.getElem_append, m, this]
    · have c' : i'.val < u.length := by simp at e'; have := Fin.val_ne_of_ne c; omega
      rw [update_of_ne c, List.getElem_append_left c', q i' c']
  · have : u = List.ofFn v := List.ext_getElem (by simpa using m) fun i a b => by simpa using q ⟨i, by simpa using b⟩ a
    exact this ▸ k v s L (by simpa using h)
end Tri

namespace Both
variable {Q Q' : α → β → Mir Γ → Rec Γ → Prop} {r : PMF α} {m : M Γ β}
theorem mono (h : X.Both r m s L Q) (k : ∀ a b s' L', Q a b s' L' → Q' a b s' L') : X.Both r m s L Q' :=
  Coupled.mono h (fun _ _ h => h.imp_right (k _ _ _ _)) le_rfl le_rfl
/-- A claim that holds for each real value. -/
theorem of_all (h : X.Tri m s L fun b s' L' => ∀ a, Q a b s' L') : X.Both r m s L Q :=
  Coupled.of_forall r fun b hb a => (h b hb).imp_right (· a)
theorem broken (h : Broken X.C s L) (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Both r m s L Q := of_all (.broken h st)
theorem unbroken (h : ¬ Broken X.C s L → X.Both r m s L Q) (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Both r m s L Q := (Classical.em _).elim (broken · st) h
/-- The claim may use what holds of each run of the mirror's piece. -/
theorem and {P} (h : X.Both r m s L Q) (t : X.Tri m s L P) : X.Both r m s L fun a b s' L' => Q a b s' L' ∧ P b s' L' :=
  (coupled_support h).mono (fun _ b k => k.1.elim .inl fun q => (t b k.2).imp_right (⟨q, ·⟩)) le_rfl le_rfl
theorem whole (h : X.Both r m s L fun a b s' L' => ¬ Broken X.C s' L' → Grows s L s' L' → Q a b s' L') (st : Steady m := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Both r m s L Q :=
  (coupled_support h).mono (fun _ b k => (Classical.em _).imp_right fun n => k.1.resolve_left n n (st.grows _ _ _ b k.2)) le_rfl le_rfl
/-- A certain real value. -/
theorem of_tri {a} (h : X.Tri m s L (Q a)) : X.Both (.pure a) m s L Q := fun F F' _ k => by
  simpa using le_mean _ fun b hb => k a b (h b hb)
theorem of_eq {a} (e : r = .pure a) (h : X.Tri m s L (Q a)) : X.Both r m s L Q := e ▸ of_tri h
theorem bind {r : PMF γ} {m : M Γ δ} {k : γ → PMF α} {f : δ → M Γ β}
    (h : X.Both r m s L fun a b s' L' => X.Both (k a) (f b) s' L' Q) (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Both (r.bind k) (m >>= f) s L Q := by
  unfold Both; rw [M.run_bind]
  exact coupled_seq h fun a b h => h.elim (fun x => broken x (st _)) id
theorem seq {r : PMF γ} {m : M Γ δ} {k : γ → PMF α} {f : δ → M Γ β} {P} (h : X.Both r m s L P)
    (h' : ∀ a b s' L', P a b s' L' → X.Both (k a) (f b) s' L' Q) (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) :
    X.Both (r.bind k) (m >>= f) s L Q := bind (h.mono h') st
/-- The mirror moves first, and the real piece waits. -/
theorem first {m : M Γ δ} {f : δ → M Γ β} (h : X.Tri m s L fun b s' L' => X.Both r (f b) s' L' Q)
    (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Both r (m >>= f) s L Q := by
  have := bind (k := fun _ : Unit => r) (of_tri (a := ()) h) st
  rwa [PMF.pure_bind] at this
/-- The real piece ends with the first piece of the mirror. -/
theorem last {m : M Γ δ} {f : δ → M Γ β} (h : X.Both r m s L fun a b s' L' => X.Tri (f b) s' L' (Q a))
    (st : ∀ b, Steady (f b) := by repeat' first | infer_instance | with_reducible refine Steady.seq ?_ ?_ | with_reducible refine Steady.fmap ?_ | with_reducible refine Steady.option ?_ ?_ | with_reducible refine Steady.cond ?_ ?_ | with_reducible refine Steady.fors ?_ _ | with_reducible refine Steady.maps ?_ _ | with_reducible refine Steady.folds ?_ _ _ | intro _ | split | dsimp only | exact Steady.alter fun _ => ⟨rfl, rfl, id⟩ | exact Steady.mint _ | exact Steady.inner .. | exact Steady.oracle .. | exact Steady.other ..) : X.Both r (m >>= f) s L Q := by
  have := bind (k := PMF.pure) (h.mono fun _ _ _ _ => of_tri) st
  rwa [PMF.bind_pure] at this
theorem after {m : M Γ δ} {f : δ → M Γ β} {b s' L'} (e : M.run X.g m s L = .pure ((b, s'), L')) (h : X.Both r (f b) s' L' Q) :
    X.Both r (m >>= f) s L Q := by
  unfold Both; rw [M.run_bind, e, PMF.pure_bind]; exact h
theorem get_seq {f : Mir Γ → M Γ β} (h : X.Both r (f s) s L Q) : X.Both r (get >>= f) s L Q := h
theorem book_seq {f : Book Γ → M Γ β} (h : X.Both r (f s.book) s L Q) : X.Both r (M.book >>= f) s L Q := h
theorem map_real {r : PMF γ} {φ : γ → α} (h : X.Both r m s L fun a => Q (φ a)) : X.Both (r.map φ) m s L Q := by
  have := Coupled.map (g := id) (f := φ) (Rel := fun a (b : (β × Mir Γ) × Rec Γ) => Broken X.C b.1.2 b.2 ∨ Q a b.1.1 b.1.2 b.2) h
  rwa [PMF.map_id] at this
theorem map {m : M Γ δ} {φ : δ → β} (h : X.Both r m s L fun a b => Q a (φ b)) : X.Both r (φ <$> m) s L Q := by
  have := Coupled.map (f := id) (g := fun r : (δ × Mir Γ) × Rec Γ => ((φ r.1.1, r.1.2), r.2))
    (Rel := fun a b => Broken X.C b.1.2 b.2 ∨ Q a b.1.1 b.1.2 b.2) h
  rwa [PMF.map_id, ← M.run_map] at this
/-- Both sides are images of one draw. -/
theorem drawn {p : PMF γ} {ψ φ} (e : r = p.map ψ) (e' : M.run X.g m s L = p.map φ)
    (h : ∀ x ∈ p.support, Q (ψ x) (φ x).1.1 (φ x).1.2 (φ x).2) : X.Both r m s L Q := by
  unfold Both; rw [e, e']
  exact Coupled.map ((coupled_self p).mono (fun a b k => k.1 ▸ .inr (h a k.2)) le_rfl le_rfl)
/-- Both sides begin with one draw. -/
theorem shared {p : PMF γ} {k : γ → PMF α} {m : M Γ δ} {f : δ → M Γ β} {φ} (e : M.run X.g m s L = p.map φ)
    (h : ∀ x ∈ p.support, X.Both (k x) (f (φ x).1.1) (φ x).1.2 (φ x).2 Q) : X.Both (p.bind k) (m >>= f) s L Q := by
  unfold Both; rw [M.run_bind, e, PMF.bind_map]
  exact coupled_seq (coupled_self p) fun a b k => k.1 ▸ h a k.2
theorem draw {p : PMF γ} {k : γ → PMF α} {f : γ → M Γ β} (h : ∀ x ∈ p.support, X.Both (k x) (f x) s L Q) :
    X.Both (p.bind k) (M.draw p >>= f) s L Q := shared (M.run_draw ..) h
theorem inner {x : Inner Γ} {Q : α → x.Ans → Mir Γ → Rec Γ → Prop} (ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick x)
    (h : X.Both r (M.truth X.C X.p.key X.part s.ledger x) s L fun a b s' L' => Q a b { s' with ledger := ⟨x, b⟩ :: s'.ledger } L') :
    X.Both r (M.inner X.C X.p.key X.part x) s L Q := by
  have := Coupled.map (f := id) (g := fun r : (x.Ans × Mir Γ) × Rec Γ =>
    ((r.1.1, { r.1.2 with ledger := ⟨x, r.1.1⟩ :: r.1.2.ledger }), r.2))
    (Rel := fun a b => Broken X.C b.1.2 b.2 ∨ Q a b.1.1 b.1.2 b.2)
    (Coupled.mono h (fun _ _ k => k.imp_left fun k => by unfold Broken at k ⊢; exact k) le_rfl le_rfl)
  rwa [PMF.map_id, ← M.run_inner _ _ ok] at this
end Both

/-! ## Real code -/
section Real
variable (X) (i : Party Γ) (w : Ideal Γ)
theorem real_pure (a : α) : X.real i (pure a) w = .pure (a, w) := rfl
theorem real_bind (c : Code Γ α) (f : α → Code Γ β) : X.real i (c >>= f) w = (X.real i c w).bind fun r => X.real i (f r.1) r.2 :=
  (congrArg (fixed X.g) (serve_seq ..)).trans (fixed_seq ..)
theorem real_map (f : α → β) (c : Code Γ α) : X.real i (f <$> c) w = (X.real i c w).map fun r => (f r.1, r.2) :=
  (congrArg (fixed X.g) (serve_map ..)).trans (fixed_map ..)
theorem real_sample (p : PMF α) : X.real i (sample p) w = p.map (·, w) := rfl
theorem real_call (z : Ora Γ) : X.real i (call (R := Two Ora.Ans Ask.Ans) (.inl z)) w = .pure (X.g z, w) := rfl
theorem real_ora (z : Other Γ) : X.real i (ora z) w = .pure (X.g (.other z), w) := rfl
theorem real_ask (x : Ask Γ) : X.real i (ask x) w = .pure (w.answer (· ∈ X.C) (some i) x) := rfl
theorem real_onOracles (p : Common.Prog (Ora Γ) Ora.Ans α) : X.real i (onOracles p) w = (fixed X.g p).map (·, w) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, w) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
end Real

/-! ## Public steps on both sides -/
section Runs
variable (X) (Y : Layout Γ) (j : Place Γ) (y : Option (In Γ)) (u : Stage Γ) (msg : Bytes)
/-- The steps give one result on both sides, and `Q` holds of it, the vault, the resources and the mirror, or the likeness ends. -/
def Runs (code : Acts Γ α) (v : Vault Γ) (w : Ideal Γ) (s : Mir Γ) (L : Rec Γ)
    (Q : α → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop) : Prop :=
  X.Both (X.vaulted Y j code v w) (X.mirrored Y j y u msg code) s L fun a b s' L' => a.1.1 = b ∧ Q b a.1.2 a.2 s' L'
theorem vaulted_bind (c : Acts Γ α) (f : α → Acts Γ β) (v w) :
    X.vaulted Y j (c >>= f) v w = (X.vaulted Y j c v w).bind fun r => X.vaulted Y j (f r.1.1) r.1.2 r.2 := by
  simp only [vaulted, serve_seq, real_bind]
theorem mirrored_bind (c : Acts Γ α) (f : α → Acts Γ β) :
    X.mirrored Y j y u msg (c >>= f) = X.mirrored Y j y u msg c >>= fun a => X.mirrored Y j y u msg (f a) :=
  funext fun s => serve_seq _ c f s
theorem vaulted_act (x : Act Γ) (v : Vault Γ) (w) :
    X.vaulted Y j (act x) v w = X.real (Y.S j) (v.answer X.p.key.1.2 (X.part (Y.S j)) Y j x) w :=
  congrArg (X.real _ · w) (serve_call ..)
theorem mirrored_act (x : Act Γ) : X.mirrored Y j y u msg (act x) = M.vault X.C X.p.key X.part Y j y u msg x :=
  funext fun _ => serve_call ..
theorem vaulted_call (z : Ora Γ) (v w) :
    X.vaulted Y j (call (R := Two Ora.Ans Act.Ans) (.inl z)) v w = .pure ((X.g z, v), w) := rfl
theorem mirrored_call (z : Ora Γ) :
    X.mirrored Y j y u msg (call (R := Two Ora.Ans Act.Ans) (.inl z)) = M.oracle X.C X.p.key X.part z := funext fun _ => serve_call ..
end Runs

namespace Runs
variable {Y : Layout Γ} {j : Place Γ} {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes} {v : Vault Γ} {w : Ideal Γ}
  {Q Q' : α → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} {c : Acts Γ α}
theorem mono (h : X.Runs Y j y u msg c v w s L Q) (k : ∀ a v w s' L', Q a v w s' L' → Q' a v w s' L') :
    X.Runs Y j y u msg c v w s L Q' := Both.mono h fun _ _ _ _ => And.imp_right (k _ _ _ _ _)
theorem broken (h : Broken X.C s L) : X.Runs Y j y u msg c v w s L Q := Both.broken h
theorem unbroken (h : ¬ Broken X.C s L → X.Runs Y j y u msg c v w s L Q) : X.Runs Y j y u msg c v w s L Q := Both.unbroken h
theorem whole (h : X.Runs Y j y u msg c v w s L fun a v w s' L' => ¬ Broken X.C s' L' → Grows s L s' L' → Q a v w s' L') :
    X.Runs Y j y u msg c v w s L Q := Both.whole (Both.mono h fun _ _ _ _ k a b => ⟨k.1, k.2 a b⟩)
theorem pure {a : α} (h : Q a v w s L) : X.Runs Y j y u msg (pure a) v w s L Q := Coupled.pure (.inr ⟨rfl, h⟩)
theorem bind {c : Acts Γ β} {f : β → Acts Γ α}
    (h : X.Runs Y j y u msg c v w s L fun b v' w' s' L' => X.Runs Y j y u msg (f b) v' w' s' L' Q) :
    X.Runs Y j y u msg (c >>= f) v w s L Q := by
  unfold Runs; rw [vaulted_bind, mirrored_bind]
  exact Both.seq h fun _ _ _ _ k => k.1 ▸ k.2
theorem seq {c : Acts Γ β} {f : β → Acts Γ α} {P} (h : X.Runs Y j y u msg c v w s L P)
    (k : ∀ b v' w' s' L', P b v' w' s' L' → X.Runs Y j y u msg (f b) v' w' s' L' Q) :
    X.Runs Y j y u msg (c >>= f) v w s L Q := bind (h.mono k)
theorem map {c : Acts Γ β} {f : β → α} (h : X.Runs Y j y u msg c v w s L fun b => Q (f b)) :
    X.Runs Y j y u msg (f <$> c) v w s L Q := by
  rw [← bind_pure_comp]; exact h.seq fun _ _ _ _ _ => pure
/-- A call of the vault. -/
theorem act {x : Act Γ} {Q : x.Ans → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (h : X.Both (X.real (Y.S j) (v.answer X.p.key.1.2 (X.part (Y.S j)) Y j x) w) (M.vault X.C X.p.key X.part Y j y u msg x) s L
      fun a b s' L' => a.1.1 = b ∧ Q b a.1.2 a.2 s' L') : X.Runs Y j y u msg (act x) v w s L Q := by
  unfold Runs; rw [vaulted_act, mirrored_act]; exact h
/-- A call of the vault with a certain real answer. -/
theorem act_sure {x : Act Γ} {Q : x.Ans → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} {a v' w'}
    (e : X.real (Y.S j) (v.answer X.p.key.1.2 (X.part (Y.S j)) Y j x) w = .pure ((a, v'), w'))
    (h : X.Tri (M.vault X.C X.p.key X.part Y j y u msg x) s L fun b s' L' => a = b ∧ Q b v' w' s' L') :
    X.Runs Y j y u msg (Pingo.act x) v w s L Q := act (Both.of_eq e h)
/-- A call of an oracle. -/
theorem call {z : Ora Γ} {Q : z.Ans → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (h : X.Tri (M.oracle X.C X.p.key X.part z) s L fun b s' L' => X.g z = b ∧ Q b v w s' L') :
    X.Runs Y j y u msg (call (R := Two Ora.Ans Act.Ans) (.inl z)) v w s L Q := by
  unfold Runs; rw [vaulted_call, mirrored_call]; exact Both.of_tri h
/-- Loops. The values so far are entries of a vector, which starts at any `a`, and at the constant `z` for `below`. -/
theorem each {n : ℕ} {f : Fin n → Acts Γ β} {Q : (Fin n → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (I : ℕ → (Fin n → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop) {a} (h : I 0 a v w s L)
    (step : ∀ (i : Fin n) a v w s L, I i a v w s L → X.Runs Y j y u msg (f i) v w s L fun b => I (i + 1) (update a i b))
    (k : ∀ a v w s L, I n a v w s L → Q a v w s L) : X.Runs Y j y u msg (each n f) v w s L Q := by
  induction n generalizing v w s L with
  | zero => exact pure (k _ _ _ _ _ (Subsingleton.elim a Fin.elim0 ▸ h))
  | succ n ih =>
    rw [each_succ]
    refine (step 0 a v w s L h).seq fun b v w s L h => bind (ih (fun i a => I (i + 1) (Fin.cons b a)) (a := Fin.tail a) ?_
      (fun i a v w s L h => ?_) fun a v w s L h => pure (k _ _ _ _ _ h))
    · rwa [← Fin.update_cons_zero (a 0), Fin.cons_self_tail]
    · simpa only [Fin.cons_update, Fin.val_succ] using step i.succ _ v w s L h
theorem every [Fintype ι] {f : ι → Acts Γ β} {Q : (ι → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (I : Set ι → (ι → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop) {a} (h : I ∅ a v w s L)
    (step : ∀ D i a v w s L, i ∉ D → I D a v w s L →
      X.Runs Y j y u msg (f i) v w s L fun b => I (insert i D) fun i' => if i' = i then b else a i')
    (k : ∀ a v w s L, I Set.univ a v w s L → Q a v w s L) : X.Runs Y j y u msg (every f) v w s L Q := by
  let e := Fintype.equivFin ι
  refine map (each (fun i a => I {x | (e x).val < i} (a ∘ e)) (a := a ∘ e.symm) (by simpa [comp_def] using h)
    (fun i a v w s L h => (step _ (e.symm i) _ v w s L (by simp) h).mono fun b v w s L h => ?_) fun a v w s L h => k _ _ _ _ _ ?_)
  · convert h using 1
    · ext x; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Equiv.eq_symm_apply, Fin.ext_iff]; omega
    · funext x; simp [update_apply, Equiv.eq_symm_apply]
  · simpa using h
theorem below {n : Serial} {z : β} {f : Serial → Acts Γ β} {Q : (Serial → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop}
    (I : ℕ → (Serial → β) → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop) (h : I 0 (fun _ => z) v w s L)
    (step : ∀ i < n, ∀ a v w s L, I i a v w s L → X.Runs Y j y u msg (f i) v w s L fun b => I (i + 1) (update a i b))
    (k : ∀ a v w s L, I n a v w s L → Q a v w s L) : X.Runs Y j y u msg (below n z f) v w s L Q := by
  refine map (each (fun i a => I i fun k => if h : k.val < n.val then a ⟨k, h⟩ else z) (a := fun _ => z) (by simpa using h)
    (fun i a v w s L h => (step (i.castLE n.2.le) i.2 _ v w s L h).mono fun b v w s L h => ?_) fun a v w s L h => k _ _ _ _ _ h)
  refine (congrArg (I _ · v w s L) (funext fun x => ?_)).mpr h
  by_cases c : x = i.castLE n.2.le
  · subst c; simp
  · rw [update_of_ne c]; split
    · exact update_of_ne (fun q => c (by subst q; rfl)) ..
    · rfl
end Runs
end Ctx

/-! ## Calls of oracles -/
theorem Quiet.same (C) (s : Mir Γ) (L : Rec Γ) : Quiet C s L s L :=
  ⟨List.suffix_rfl, fun _ _ h => h, rfl, ⟨[], rfl, by simp⟩, fun _ _ => .inl, rfl, rfl⟩
theorem Quiet.then {C} {s s' s'' : Mir Γ} {L L' L'' : Rec Γ} (a : Quiet C s L s' L') (b : Quiet C s' L' s'' L'') :
    Quiet C s L s'' L'' := by
  obtain ⟨l, e, k⟩ := a.ledger; obtain ⟨l', e', k'⟩ := b.ledger
  refine ⟨a.record.trans b.record, fun z v h => b.table z v (a.table z v h), by rw [b.book, a.book], ⟨l' ++ l, by simp [e, e'],
    fun x h => (List.mem_append.1 h).elim (k' x) (k x)⟩, fun G c h => (b.reads G c h).elim (a.reads G c) .inr, b.foul.trans a.foul,
    by rw [b.truth, a.truth]⟩
/-- The call was made: the record holds it, or the visible table does. -/
def Knows (g : Table Γ) (s : Mir Γ) (L : Rec Γ) : Ora Γ → Prop
  | .other (.fips y) => ⟨.fips y, hashOn g y⟩ ∈ L
  | z => s.book.table z = some (g z) ∧ L.Has z (g z)
theorem Knows.quiet {C} {g : Table Γ} {s s' : Mir Γ} {L L' : Rec Γ} {z} (h : Knows g s L z) (q : Quiet C s L s' L') :
    Knows g s' L' z := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact q.record.subset h
  all_goals exact ⟨q.table _ _ h.1, h.2.mono q.record⟩
/-- No secret stands in the input. -/
def Bare (z : Ora Γ) : Prop := ∀ y, z = .other y → ∀ C (s : Mir Γ), ¬ s.Hit C y
/-- On the table, a program draws nothing, makes the calls `l` and returns `a`. -/
inductive Trace {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Common.Prog Z V α → α → List Z → Prop
  | ret (a : α) : Trace g (.ret a) a []
  | ask (z : Z) {k a l} : Trace g (k (g z)) a l → Trace g (.ask z k) a (z :: l)
/-- The same for public steps that call oracles alone. -/
inductive Pub (g : Table Γ) : Acts Γ α → α → List (Ora Γ) → Prop
  | ret (a : α) : Pub g (.ret a) a []
  | ask (z : Ora Γ) {k a l} : Pub g (k (g z)) a l → Pub g (.ask (.inl z) k) a (z :: l)
namespace Trace
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem pure (a : α) : Trace g (pure a) a [] := ret a
theorem call (z : Z) : Trace g (call z) (g z) [z] := ask z (ret _)
theorem bind {p : Common.Prog Z V α} {f : α → Common.Prog Z V β} {a l b l'} (h : Trace g p a l) (h' : Trace g (f a) b l') :
    Trace g (p >>= f) b (l ++ l') := by
  induction h with
  | ret a => exact h'
  | ask z _ ih => exact ask z (ih h')
theorem map {p : Common.Prog Z V α} (f : α → β) {a l} (h : Trace g p a l) : Trace g (f <$> p) (f a) l := by
  simpa using h.bind (f := fun a => Pure.pure (f a)) (ret _)
theorem each {n : ℕ} {f : Fin n → Common.Prog Z V α} {a l} (h : ∀ i, Trace g (f i) (a i) (l i)) :
    Trace g (each n f) a (List.ofFn l).flatten := by
  induction n with
  | zero => exact Subsingleton.elim a Fin.elim0 ▸ ret _
  | succ n ih =>
    have := (h 0).bind (f := fun b => Common.each n (fun i => f i.succ) >>= fun v => Pure.pure (Fin.cons b v : Fin (n + 1) → α))
      ((ih fun i => h i.succ).bind (ret _))
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a] at this
    simpa [each_succ] using this
theorem fixed_eq {p : Common.Prog Z V α} {a l} (h : Trace g p a l) : fixed g p = .pure a := by
  induction h with
  | ret a => rfl
  | ask z _ ih => exact ih
end Trace
namespace Pub
variable {g : Table Γ}
theorem pure (a : α) : Pub g (pure a) a [] := ret a
theorem hash (z : Other Γ) : Pub g (hash z) (g (.other z)) [.other z] := ask _ (ret _)
theorem dig (p : Point Γ) : Pub g (dig p) (g (.other (.digest p))) [.other (.digest p)] := ask _ (ret _)
theorem bind {p : Acts Γ α} {f : α → Acts Γ β} {a l b l'} (h : Pub g p a l) (h' : Pub g (f a) b l') :
    Pub g (p >>= f) b (l ++ l') := by
  induction h with
  | ret a => exact h'
  | ask z _ ih => exact ask z (ih h')
theorem map {p : Acts Γ α} (f : α → β) {a l} (h : Pub g p a l) : Pub g (f <$> p) (f a) l := by
  simpa using h.bind (f := fun a => Pure.pure (f a)) (ret _)
theorem each {n : ℕ} {f : Fin n → Acts Γ α} {a l} (h : ∀ i, Pub g (f i) (a i) (l i)) :
    Pub g (each n f) a (List.ofFn l).flatten := by
  induction n with
  | zero => exact Subsingleton.elim a Fin.elim0 ▸ ret _
  | succ n ih =>
    have := (h 0).bind (f := fun b => Common.each n (fun i => f i.succ) >>= fun v => Pure.pure (Fin.cons b v : Fin (n + 1) → α))
      ((ih fun i => h i.succ).bind (ret _))
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a] at this
    simpa [each_succ] using this
theorem every [Fintype ι] {f : ι → Acts Γ α} {a : ι → α} {l : ι → List (Ora Γ)} (h : ∀ i, Pub g (f i) (a i) (l i)) :
    ∃ l', Pub g (every f) a l' ∧ ∀ z, z ∈ l' ↔ ∃ i, z ∈ l i := by
  have := (each fun n => h ((Fintype.equivFin ι).symm n)).map (· ∘ Fintype.equivFin ι)
  refine ⟨_, by simpa [comp_def, Pingo.every] using this, fun z => ?_⟩
  simp only [List.mem_flatten, List.mem_ofFn]
  exact ⟨fun ⟨_, ⟨_, e⟩, m⟩ => ⟨_, e ▸ m⟩, fun ⟨i, m⟩ => ⟨_, ⟨Fintype.equivFin ι i, rfl⟩, by simpa using m⟩⟩
theorem onOracles {p : Common.Prog (Ora Γ) Ora.Ans α} {a l} (h : Trace g p a l) : Pub g (onOracles p) a l := by
  induction h with
  | ret a => exact ret a
  | ask z _ ih => exact ask z ih
theorem fips {p : Common.P α} {a l} (h : Trace (hashOn g) p a l) : Pub g (fips p) a (l.map fun y => .other (.fips y)) := by
  induction h with
  | ret a => exact ret a
  | ask z _ ih => exact ask _ ih
end Pub

namespace Ctx
variable {X : Ctx Γ} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}
/-- What holds between the calls of a step. -/
structure Held (X : Ctx Γ) (h : Ghost Γ) (s : Mir Γ) (L : Rec Γ) : Prop where
  fine : ¬ s.truth.bad
  tabs : Tabs X.g X.C X.p.key s L
  names : Names X.g X.C X.p.key s L h
theorem Tri.oracle (hc : Calls) (hu : Unmoved) {z : Ora Γ} {Q : z.Ans → Mir Γ → Rec Γ → Prop} (H : X.Held h s L)
    (safe : Shut X.C s ∨ ∀ y, z = .other y → ¬ s.Hit X.C y)
    (k : ∀ s' L', X.Held h s' L' → Quiet X.C s L s' L' → Knows X.g s' L' z → Q (X.g z) s' L') :
    X.Tri (M.oracle X.C X.p.key X.part z) s L Q := fun r hr => by
  refine (hc Γ X z s L h H.fine H.tabs H.names safe r hr).imp_right fun ⟨e, f, T, q, m⟩ =>
    e ▸ k _ _ ⟨f, T, (hu Γ X _ _ _ _ h q).1 H.names⟩ q ?_
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact m
  all_goals exact ⟨m, T.table _ _ m⟩
theorem Tri.other (hc : Calls) (hu : Unmoved) {z : Other Γ} {Q : z.Ans → Mir Γ → Rec Γ → Prop} (H : X.Held h s L)
    (safe : Shut X.C s ∨ ¬ s.Hit X.C z)
    (k : ∀ s' L', X.Held h s' L' → Quiet X.C s L s' L' → Knows X.g s' L' (.other z) → Q (X.g (.other z)) s' L') :
    X.Tri (M.other X.C X.p.key X.part z) s L Q :=
  Tri.oracle hc hu H (safe.imp_right fun n _ e => by cases e; exact n) k
namespace Runs
variable {Y : Layout Γ} {j : Place Γ} {y : Option (In Γ)} {u : Stage Γ} {msg : Bytes} {v : Vault Γ} {w : Ideal Γ}
theorem hash (hc : Calls) (hu : Unmoved) {z : Other Γ} {Q : z.Ans → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} (H : X.Held h s L)
    (safe : Shut X.C s ∨ ¬ s.Hit X.C z)
    (k : ∀ s' L', X.Held h s' L' → Quiet X.C s L s' L' → Knows X.g s' L' (.other z) → Q (X.g (.other z)) v w s' L') :
    X.Runs Y j y u msg (hash z) v w s L Q := call (z := .other z) (Tri.other hc hu H safe fun s' L' a b c => ⟨rfl, k s' L' a b c⟩)
theorem dig (hc : Calls) (hu : Unmoved) {p : Point Γ} {Q : Dig → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} (H : X.Held h s L)
    (safe : Shut X.C s ∨ ¬ s.Hit X.C (.digest p))
    (k : ∀ s' L', X.Held h s' L' → Quiet X.C s L s' L' → Knows X.g s' L' (.other (.digest p)) →
      Q (X.g (.other (.digest p))) v w s' L') : X.Runs Y j y u msg (dig p) v w s L Q := hash hc hu H safe k
/-- Steps that call oracles alone. -/
theorem pub (hc : Calls) (hu : Unmoved) {c : Acts Γ α} {a l} {Q : α → Vault Γ → Ideal Γ → Mir Γ → Rec Γ → Prop} (P : Pub X.g c a l)
    (H : X.Held h s L) (safe : Shut X.C s ∨ ∀ z ∈ l, Bare z)
    (k : ∀ s' L', X.Held h s' L' → Quiet X.C s L s' L' → (∀ z ∈ l, Knows X.g s' L' z) → Q a v w s' L') :
    X.Runs Y j y u msg c v w s L Q := by
  induction P generalizing s L with
  | ret a => exact pure (k _ _ H (.same ..) (by simp))
  | @ask z f a l P ih =>
    refine bind (c := Common.call (R := Two Ora.Ans Act.Ans) (.inl z)) (f := f) (call (Tri.oracle hc hu H
      (safe.imp_right fun b y e => b z List.mem_cons_self y e _ _) fun s' L' H' q m => ⟨rfl, ih H' (safe.imp
        (hu Γ X _ _ _ _ h q).2.1 fun b z m => b z (List.mem_cons_of_mem _ m)) fun s'' L'' H'' q' m' => k _ _ H'' (q.then q') ?_⟩))
    exact List.forall_mem_cons.2 ⟨m.quiet q', m'⟩
end Runs
end Ctx

/-! ## From a move to its steps -/
/-- The real game after a step. -/
def stepped (c : Config (scheme Γ)) (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) (out : Option (Said Γ)) (d : Desk Γ)
    (v : Vault Γ) (w : Ideal Γ) : Config (scheme Γ) :=
  ⟨c.log.add (.step i n x out []), update c.state i { c.state i with desk := d, vault := update (c.state i).vault n v }, w⟩
/-- The mirror after it. -/
def Mir.stepped (s : Mir Γ) (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) (d : Desk Γ) : Mir Γ :=
  { s with book := { s.book with desk := update s.book.desk i d, begun := fun l m => s.book.begun l m ∨ x.isLeft ∧ (l, m) = (i, n) } }
/-- The mark on a name whose signer is ready. -/
def Mir.readied (s : Mir Γ) : Stage Γ → Mir Γ
  | .ready y .. => { s with book := { s.book with late := fun q => s.book.late q ∨ q = y.pid } }
  | _ => s
theorem Mir.readied_late {s : Mir Γ} {y m tr} (h : s.book.late y.pid) : s.readied (.ready y m tr) = s := by
  have : (fun q => s.book.late q ∨ q = y.pid) = s.book.late := funext fun q => propext ⟨fun k => k.elim id (· ▸ h), .inl⟩
  rw [Mir.readied, this]
/-- The approved message that a step names. -/
def msgOf (d : Desk Γ) : Command (types Γ) ⊕ In Γ → Bytes
  | .inr (.reveal m ..) => (d.approved m).elim [] fun r => format r.2
  | _ => []
/-- The record at the start of the steps. -/
def noted (L : Rec Γ) : Command (types Γ) ⊕ In Γ → Rec Γ
  | .inr (.reveal _ _ cm _) => ⟨.note (List.ofFn cm), ()⟩ :: L
  | _ => L

theorem Mir.stepped_approved (s : Mir Γ) (i n x Y j u i') :
    ((s.stepped i n x ((s.book.desk i).after n Y j u)).book.desk i').approved = (s.book.desk i').approved := by
  by_cases q : i' = i
  · subst q; simp [Mir.stepped, Desk.after]
  · simp [Mir.stepped, q]
theorem Mir.stepped_pool (s : Mir Γ) (i n x Y j u i' n') : ((s.stepped i n x ((s.book.desk i).after n Y j u)).book.desk i').pool n' =
    if (i', n') = (i, n) then some ⟨Y, j, u⟩ else (s.book.desk i').pool n' := by
  by_cases q : i' = i
  · subst q; simp [Mir.stepped, Desk.after, update_apply]
  · simp [Mir.stepped, q]
theorem BlockOk.stepped {g} {s : Mir Γ} {L Y j pid tr b u i n x d} (H : BlockOk g s L Y j pid tr b u) :
    BlockOk g (s.stepped i n x d) L Y j pid tr b u := by cases u <;> exact H
theorem StageOk.stepped {g} {s : Mir Γ} {L h n Y j u i n' x Y' j' u'} (H : StageOk g s L h n Y j u) (fresh : ∀ x, u' ≠ .named x) :
    StageOk g (s.stepped i n' x ((s.book.desk i).after n' Y' j' u')) L h n Y j u := by
  have k {pid tr b v} : BlockOk g (s.stepped i n' x ((s.book.desk i).after n' Y' j' u')) L Y j pid tr b v ↔
      BlockOk g s L Y j pid tr b v := by cases v <;> rfl
  cases u
  · refine ⟨H.1, fun i n r e q => ?_⟩
    rw [Mir.stepped_pool] at e; split_ifs at e
    · cases e; exact (fresh _ q).elim
    · exact H.2 i n r e q
  · exact H
  all_goals simp only [StageOk, k] at H ⊢; try exact H
theorem VaultOk.stepped {s : Mir Γ} {r v i n x d} (H : VaultOk s r v) : VaultOk (s.stepped i n x d) r v := by
  rcases r with _ | ⟨_, _, u⟩
  · exact H
  cases u <;> exact H

namespace Ctx
variable {X : Ctx Γ} {i : Party Γ} {n : ℕ}
theorem run_stepping {x s L Y j code} (e : (s.book.desk i).step X.p i n x = .inr (Y, j, code)) :
    M.run X.g (M.stepping X.C X.p X.part i n x) s L = (M.run X.g (X.mirrored Y j x.getRight?
      (((s.book.desk i).pool n).elim .ended (·.stage)) (msgOf (s.book.desk i) x) code) s (noted L x)).map fun r =>
        ((r.1.1.1, (r.1.2.readied r.1.1.2).stepped i n x ((s.book.desk i).after n Y j r.1.1.2)), r.2) := by
  rw [M.stepping, M.run_bind, M.run_book, PMF.pure_bind]
  simp only [e]
  rcases x with t | y
  swap; cases y
  case reveal =>
    rw [M.run_bind, M.run_note, PMF.pure_bind]
    refine (M.run_bind ..).trans (congrArg _ (funext fun ⟨⟨⟨o, u⟩, s'⟩, L'⟩ => ?_)); cases u <;> rfl
  all_goals refine (M.run_bind ..).trans (congrArg _ (funext fun ⟨⟨⟨o, u⟩, s'⟩, L'⟩ => ?_)); cases u <;> rfl
theorem keeps_step {x : Command (types Γ) ⊕ In Γ} (h : ∀ c s L, X.Fine c s L → i ∉ X.C → (x.isLeft → ¬ s.book.begun i n) →
    match (s.book.desk i).step X.p i n x with
    | .inl d => X.Fine (stepped c i n x none d ((c.state i).vault n) c.shared) (s.stepped i n x d) L
    | .inr (Y, j, code) => X.Runs Y j x.getRight? (((s.book.desk i).pool n).elim .ended (·.stage)) (msgOf (s.book.desk i) x) code
        ((c.state i).vault n) c.shared s (noted L x) fun a v w s' L' =>
          X.Fine (stepped c i n x a.1 ((s.book.desk i).after n Y j a.2) v w)
            ((s'.readied a.2).stepped i n x ((s.book.desk i).after n Y j a.2)) L') :
    X.Keeps (.step i n x) := fun c s L F => by
  have bad : c.log.Corrupt = (· ∈ X.C) := funext fun l => propext (F.same.corrupt l)
  have iff : (¬ c.log.Corrupt i ∧ True ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) ↔ i ∉ X.C ∧ (x.isLeft → ¬ s.book.begun i n) := by
    simp only [bad, F.same.begun, not_exists, true_and]
  rw [M.move]
  refine Both.book_seq ?_
  by_cases ok : i ∉ X.C ∧ (x.isLeft → ¬ s.book.begun i n)
  swap
  · rw [if_neg ok]
    exact Both.of_eq (congrArg (fixed X.g) (if_neg (mt iff.1 ok))) (.pure ⟨rfl, F⟩)
  have e : fixed X.g ((Model.static fun _ => Γ.row.f).answer (.step i n x) c) = (X.real i ((c.state i).step i n x) c.shared).map
      fun a => (some (a.1.1, []), ⟨c.log.add (.step i n x a.1.1 []), update c.state i a.1.2, a.2⟩) := by
    refine (congrArg (fixed X.g) (if_pos (iff.2 ok))).trans ?_
    rw [fixed_seq, fixed_sample]
    refine (PMF.pure_bind ..).trans ?_
    rw [fixed_seq, serve_map, fixed_map, PMF.bind_map, bad]
    refine congrArg _ (funext fun r => congrArg PMF.pure ?_)
    dsimp only; congr; exact Subsingleton.elim _ _
  obtain ⟨s1, s2, s3, -⟩ := F.same.state i ok.1
  have key := h c s L F ok.1 ok.2
  rw [e, if_pos ok, State.step, s1, s2, s3]
  refine Both.map_real (Both.map ?_)
  rcases e' : (s.book.desk i).step X.p i n x with d | ⟨Y, j, code⟩ <;> simp only [e'] at key ⊢
  · rw [M.stepping]
    refine Both.of_tri (.book_seq ?_)
    simp only [e']
    simp only [stepped, update_eq_self, s1, s2] at key
    exact .sure rfl ⟨rfl, key⟩
  have seat : Y.S j = i := by
    obtain ⟨_, -, D⟩ := F.rest
    rcases x with (_ | _ | _ | _ | _ | Y') | y <;> simp only [Desk.step, reduceCtorEq] at e'
    · split at e' <;> cases e'
      exact Exists.choose_spec (p := fun j => Y.S j = i) _
    · rcases q : (s.book.desk i).pool n with _ | r <;> rw [q] at e' <;> cases e'
      exact (D.pool i n r q).2.1
  subst seat
  unfold Both; rw [run_stepping e', real_map]
  refine Coupled.map (Coupled.mono key (fun a b k => k.imp (fun k => ?_) (fun k => ⟨by rw [← k.1], ?_⟩)) le_rfl le_rfl)
  · generalize b.1.1.2 = u; cases u <;> exact k
  · simpa only [stepped, s1, s2, ← k.1] using k.2
/-- A message to a run that exists. -/
theorem keeps_message {y : In Γ} (h : ∀ c s L r, X.Fine c s L → (s.book.desk i).pool n = some r →
    X.Runs r.L r.j (some y) r.stage (msgOf (s.book.desk i) (.inr y)) (r.stage.step X.p.key (s.book.desk i).approved r.L r.j y)
      ((c.state i).vault n) c.shared s (noted L (.inr y)) fun a v w s' L' =>
        X.Fine (stepped c i n (.inr y) a.1 ((s.book.desk i).after n r.L r.j a.2) v w)
          ((s'.readied a.2).stepped i n (.inr y) ((s.book.desk i).after n r.L r.j a.2)) L') :
    X.Keeps (.step i n (.inr y)) := keeps_step fun c s L F hi _ => by
  rcases e : (s.book.desk i).pool n with _ | r <;> simp only [Desk.step, e, Option.elim_none, Option.elim_some]
  swap; · exact h c s L r F e
  have S := F.same
  have a : s.stepped i n (.inr y) (s.book.desk i) = s := by simp [Mir.stepped]
  have b : update c.state i { c.state i with desk := s.book.desk i, vault := update (c.state i).vault n ((c.state i).vault n) } =
      c.state := by rw [← (S.state i hi).2.2.1]; simp
  rw [a, stepped, b]
  exact { F with same := { S with
    corrupt := fun l => by simpa [Log.Corrupt, Log.add] using S.corrupt l
    begun := fun l m => by simpa [Log.Started, Log.add] using S.begun l m
    approved := fun l m r e => by simpa [Log.Started, Log.add] using S.approved l m r e
    quiet := fun l m t ⟨y', o, u, e, k⟩ => (List.mem_cons.1 e).elim (fun e => by cases e; cases k) fun e =>
      S.quiet l m t ⟨y', o, u, e, k⟩ } }
/-- The end of a step on a message. Here `t` is the mirror before its desk is changed, and the names are read after the change. -/
theorem Fine.close {c s L r} (F : X.Fine c s L) (hr : (s.book.desk i).pool n = some r) {y : In Γ} {out u v w t L' h}
    (fine : ¬ t.truth.bad) (tabs : Tabs X.g X.C X.p.key t L') (shut : Shut X.C t)
    (names : Names X.g X.C X.p.key (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)) L' h)
    (desk : t.book.desk = s.book.desk) (begun : t.book.begun = s.book.begun) (fresh : ∀ x, u ≠ .named x)
    (own : StageOk X.g t L' h n r.L r.j u ∧ VaultOk t (some ⟨r.L, r.j, u⟩) v)
    (others : ∀ i' n' r', (i', n') ≠ (i, n) → (s.book.desk i').pool n' = some r' →
      StageOk X.g t L' h n' r'.L r'.j r'.stage ∧ VaultOk t (some r') ((c.state i').vault n'))
    (shared : w = ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩) :
    X.Fine (stepped c i n (.inr y) out ((s.book.desk i).after n r.L r.j u) v w)
      (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)) L' := by
  obtain ⟨_, -, D⟩ := F.rest
  have S := F.same
  have b : (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)).book.begun = s.book.begun := by simp [Mir.stepped, begun]
  rw [← desk] at hr names others b ⊢
  refine ⟨fine, { tabs with }, shut, ⟨h, names, fun i' n' r' e => ?_, ?_⟩, S.pub, fun l hl => ?_, shared, fun l => ?_, fun l m => ?_,
    fun l m r' e => ?_, fun l m z => ?_⟩
  · rw [b]; rw [Mir.stepped_pool] at e; split_ifs at e with q
    · cases e; cases q
      obtain ⟨a1, a2, a3, a4, -⟩ := D.pool _ _ _ (desk ▸ hr)
      exact ⟨a1, a2, a3, a4, own.1.stepped fresh⟩
    · obtain ⟨a1, a2, a3, a4, -⟩ := D.pool _ _ _ (desk ▸ e)
      exact ⟨a1, a2, a3, a4, (others _ _ _ q e).1.stepped fresh⟩
  · simp only [Mir.stepped_approved, b]; rw [desk]; exact D.approved
  · obtain ⟨s1, s2, s3, s4⟩ := S.state l hl
    have old (m) (q : (l, m) ≠ (i, n)) : VaultOk t ((t.book.desk l).pool m) ((c.state l).vault m) := by
      rcases e : (t.book.desk l).pool m with _ | r'
      · have := s4 m; rwa [← desk, e] at this
      · exact (others _ _ _ q e).2
    by_cases q : l = i
    · subst q
      simp only [stepped, update_self]
      refine ⟨s1, s2, by simp [Mir.stepped], fun m => ?_⟩
      rw [Mir.stepped_pool]; split_ifs with q
      · cases q; rw [update_self]; exact own.2.stepped
      · rw [update_of_ne fun e => q (by rw [e])]; exact (old m q).stepped
    · simp only [stepped, update_of_ne q]
      refine ⟨s1, s2, by simp [Mir.stepped, s3, q, desk], fun m => ?_⟩
      rw [Mir.stepped_pool, if_neg (by simp [q])]; exact (old m (by simp [q])).stepped
  · simpa [Log.Corrupt, Log.add, stepped] using S.corrupt l
  · rw [b]; simpa [Log.Started, Log.add, stepped] using S.begun l m
  · rw [Mir.stepped_approved, desk] at e
    simpa [Log.Started, Log.add, stepped] using S.approved l m r' e
  · rintro ⟨y', o, k, e, q⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; cases q
    · exact S.quiet l m z ⟨y', o, k, e, q⟩
end Ctx
/-- The names stay under a change of a desk to a stage past step 1. -/
theorem Names.stepped {g C key} {t : Mir Γ} {L h} (N : Names g C key t L h) (i n x Y j) {u} (fresh : ∀ x, u ≠ .named x) :
    Names g C key (t.stepped i n x ((t.book.desk i).after n Y j u)) L h := by
  refine { N with owner := fun pid j' n' e => ?_, bound := ?_, msgs := ?_ }
  · obtain ⟨Y', a1, a2, list, a3, a4, a5⟩ := N.owner pid j' n' e
    refine ⟨Y', a1, a2, list, a3, a4, fun i n r e => ?_⟩
    rw [Mir.stepped_pool] at e; split_ifs at e
    · cases e; exact fresh _
    · exact a5 i n r e
  · simp only [Mir.stepped_approved]; exact N.bound
  · simp only [Mir.stepped_approved]; exact N.msgs
end Pingo.Game
