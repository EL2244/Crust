import KeyMoves.Bytes.Proof.Logic

/-! # Code that gives a known value, and loops -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β γ δ A : Type}

theorem val_mapM' (t : Pos (On T) → Val (On T)) (l : List A) (g : A → KeyMoves.Code (On T) β) : val t (l.mapM g) = l.mapM fun x => val t (g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, val_bind, ih, val_pure]; rfl
namespace Case
variable {X : Case F} {S S₀ : Term T → Prop} {u : Store F} {c : Code F α} {a : α} {Q Q' : Book F → Prop}
/-- The code signs nothing and gives `a`, and `Q` holds of the book after it. -/
def Gives (X : Case F) (S : Term T → Prop) (u : Store F) (c : Code F α) (a : α) (Q : Book F → Prop) : Prop :=
  X.Sim S u c (some ()) fun u' x _ => x = a ∧ Q u'.book
/-- The property stays in later books. -/
def Up (Q : Book F → Prop) : Prop := ∀ b b', b ≤ b' → Q b → Q b'
theorem Up.has (σ : Term T) : Up (F := F) (·.Has σ) := fun _ _ l h => h.up l
theorem Up.stays {φ : Book F → α} : Up (X.Stays · φ a) := fun _ _ l h => h.up l
theorem Up.true : Up (F := F) fun _ => True := fun _ _ _ h => h
theorem Up.and (h : Up Q) (h' : Up Q') : Up fun b => Q b ∧ Q' b := fun _ _ l e => ⟨h _ _ l e.1, h' _ _ l e.2⟩
theorem Up.all {Q : A → Book F → Prop} (h : ∀ x, Up (Q x)) : Up fun b => ∀ x, Q x b := fun _ _ l e x => h x _ _ l (e x)

variable {f : α → Code F γ} {o : Option δ} {R : Store F → γ → δ → Prop}
theorem Ends.given (h : X.Gives S u c a Q) (k : ∀ u', X.Next S u u' → Q u'.book → X.Ends S u' (f a) o R) : X.Ends S u (c >>= f) o R :=
  Ends.bind (g := fun _ => o) h fun u' _ _ _ n r => r.1 ▸ k u' n r.2
theorem Sim.given (h : X.Gives S u c a Q) (k : ∀ u', X.Next S u u' → Q u'.book → X.Sim S u' (f a) o R) : X.Sim S u (c >>= f) o R :=
  Sim.bind (g := fun _ => o) h fun u' _ _ _ n r => r.1 ▸ k u' n r.2
theorem Done.given {S : δ → Term T → Prop} (h : X.Gives S₀ u c a Q) (k : ∀ u', X.Next S₀ u u' → Q u'.book → X.Done S₀ S u' (f a) o R) :
    X.Done S₀ S u (c >>= f) o R := Done.bind (g := fun _ => o) h fun u' _ _ _ n r => r.1 ▸ k u' n r.2
theorem Gives.bind {d : γ} (h : X.Gives S u c a Q) (k : ∀ u', X.Next S u u' → Q u'.book → X.Gives S u' (f a) d Q') : X.Gives S u (c >>= f) d Q' := Sim.given h k
theorem Gives.pure (h : Q u.book) : X.Gives S u (pure a) a Q := Sim.pure ⟨rfl, h⟩
theorem Gives.mono (h : X.Gives S u c a Q) (i : ∀ u', X.Next S u u' → Q u'.book → Q' u'.book) : X.Gives S u c a Q' :=
  Sim.mono h fun u' _ _ _ n r => ⟨r.1, i u' n r.2⟩
theorem Gives.map (h : X.Gives S u c a Q) (j : α → γ) : X.Gives S u (j <$> c) (j a) Q := by
  rw [← bind_pure_comp]; exact h.bind fun _ _ q => .pure q
theorem Gives.eq {a' : α} (h : X.Gives S u c a Q) (e : a = a') : X.Gives S u c a' Q := e ▸ h
theorem Gives.intro (h : X.Wf u → X.Fine u.book → X.Gives S u c a Q) : X.Gives S u c a Q := fun w g => h w (w.before g) w g
theorem Sim.intro {o : Option β} {R : Store F → α → β → Prop} (h : X.Wf u → X.Fine u.book → X.Sim S u c o R) : X.Sim S u c o R := Ends.intro h
theorem Sim.map {o : Option β} {R : Store F → α → β → Prop} {R' : Store F → γ → δ → Prop} (h : X.Sim S u c o R) {j : α → γ} {j' : β → δ}
    (i : ∀ u' a b, o = some b → X.Next S u u' → R u' a b → R' u' (j a) (j' b)) : X.Sim S u (j <$> c) (o.map j') R' := by
  rw [← bind_pure_comp, Option.map_eq_bind]; exact h.bind fun u' a b e n r => .pure (i u' a b e n r)
theorem Done.map {S : β → Term T → Prop} {S' : δ → Term T → Prop} {o : Option β} {R : Store F → α → β → Prop} {R' : Store F → γ → δ → Prop}
    (h : X.Done S₀ S u c o R) {j : α → γ} {j' : β → δ} (s : ∀ b σ, S b σ → S' (j' b) σ) (i : ∀ u' a b, R u' a b → R' u' (j a) (j' b)) :
    X.Done S₀ S' u (j <$> c) (o.map j') R' := fun w good => by
  have e : X.run (j <$> c) u = ((X.run c u).1.map j, (X.run c u).2) := by
    rw [← bind_pure_comp, run_bind]; cases (X.run c u).1 <;> rfl
  rw [e] at good ⊢
  obtain ⟨w', m⟩ := h w good
  refine ⟨w', ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | b <;> intro m
  exacts [m, m, m, ⟨m.1.mono fun σ => .imp_right (s b σ), i _ _ _ m.2⟩]

theorem Gives.mapM {l : List A} {f : A → Code F α} {j : A → α} {Q : A → Book F → Prop} (up : ∀ x, Up (Q x))
    (h : ∀ u', X.Next S u u' → ∀ x ∈ l, X.Gives S u' (f x) (j x) (Q x)) : X.Gives S u (l.mapM f) (l.map j) fun b => ∀ x ∈ l, Q x b := by
  induction l generalizing u with
  | nil => exact .pure nofun
  | cons x l ih =>
    refine .intro fun w g => ?_
    rw [List.mapM_cons]
    refine (h u (.refl w g.toGood) x (by simp)).bind fun u₁ n q => (ih fun u' n' y m => h u' (n.trans n') y (by simp [m])).bind fun u₂ n' q' => .pure fun y m => ?_
    exact (List.mem_cons.1 m).elim (fun e => e ▸ up x _ _ n'.le q) (q' y)
theorem Gives.forM {l : List A} {f : A → Code F Unit} {Q : A → Book F → Prop} (up : ∀ x, Up (Q x))
    (h : ∀ u', X.Next S u u' → ∀ x ∈ l, X.Gives S u' (f x) () (Q x)) : X.Gives S u (l.forM f) () fun b => ∀ x ∈ l, Q x b := by
  induction l generalizing u with
  | nil => exact .pure nofun
  | cons x l ih =>
    refine .intro fun w g => ?_
    show X.Gives S u (f x >>= fun _ => l.forM f) _ _
    refine (h u (.refl w g.toGood) x (by simp)).bind fun u₁ n q => (ih fun u' n' y m => h u' (n.trans n') y (by simp [m])).mono fun u₂ n' q' y m => ?_
    exact (List.mem_cons.1 m).elim (fun e => e ▸ up x _ _ n'.le q) (q' y)
/-- A list of tests, each with a known result or a refusal. -/
theorem Sim.all {l : List A} {f : A → Code F Bool} {p : A → Prop}
    (h : ∀ u', X.Next S u u' → ∀ x ∈ l, ∃ o : Option Bool, X.Sim S u' (f x) o (fun _ => Eq) ∧ (o = some true ↔ p x)) :
    X.Sim S u (all l f) (if ∀ x ∈ l, p x then some () else none) fun _ _ _ => True := by
  induction l generalizing u with
  | nil => rw [if_pos nofun]; exact .pure trivial
  | cons x l ih =>
    refine .intro fun w g => ?_
    obtain ⟨o, s, e⟩ := h u (.refl w g.toGood) x (by simp)
    have : (if ∀ y ∈ x :: l, p y then some () else none) = (o.bind fun b => if b = true then some () else none).bind fun _ => if ∀ y ∈ l, p y then some () else none := by
      rcases o with _ | _ | _ <;> simp_all
    rw [this]
    show X.Sim S u ((f x >>= fun b => _root_.guard (b = true)) >>= fun _ => Bytes.all l f) _ _
    exact (s.bind (R' := fun _ _ _ => True) fun u' a b _ _ r => (Sim.guard (p := a = true) (q := b = true) (by rw [r])).mono fun _ _ _ _ _ _ => trivial).bind fun u' _ _ _ n _ => ih fun u'' n' y m => h u'' (n.trans n') y (by simp [m])
/-- A loop whose steps may refuse. -/
theorem Sim.mapM {B : Type} {l : List A} {l' : List B} {P : A → B → Prop} {f : A → Code F α} {g : B → Option β} {R : Book F → α → β → Prop}
    (hl : List.Forall₂ P l l') (up : ∀ a b, Up (R · a b)) (h : ∀ u', X.Next S u u' → ∀ x ∈ l, ∀ y ∈ l', P x y → X.Sim S u' (f x) (g y) fun v => R v.book) :
    X.Sim S u (l.mapM f) (l'.mapM g) fun v => List.Forall₂ (R v.book) := by
  induction hl generalizing u with
  | nil => exact .pure .nil
  | @cons x y l l' p _ ih =>
    refine .intro fun w g => ?_
    rw [List.mapM_cons, List.mapM_cons]
    exact (h u (.refl w g.toGood) x (by simp) y (by simp) p).bind fun u₁ a b _ n r =>
      (ih fun u' n' x' m y' m' => h u' (n.trans n') x' (by simp [m]) y' (by simp [m'])).bind fun u₂ _ _ _ n' r' => .pure (.cons (up _ _ _ _ n'.le r) r')
end Case

end KeyMoves.Bytes
