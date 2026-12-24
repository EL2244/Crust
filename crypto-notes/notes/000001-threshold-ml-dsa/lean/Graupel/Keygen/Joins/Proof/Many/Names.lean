import Graupel.Keygen.Joins.Statement.Many
import Graupel.Keygen.Links.Proof.ManyTied
/-! # A move in a session does not read the later game, and it reads the secret streams of its own name alone -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Many
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Many
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {n : Λ.Name}

theorem Only.and {Q β : Type} {R : Q → Type} {ok : Q → Prop} {P P' : β → Prop} {p : Prog Q R β} (h : Only ok P p)
    (h' : Only (fun _ => True) P' p) : Only ok (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
/-- A party that stores is at round 32 after its step, and it stays there. -/
theorem step_round (s : Seat Λ) (o : Order Λ) : Only (fun _ => True)
    (fun y => (y.2.1.isSome → y.2.2.round = 32) ∧ (s.round = 32 → y.2.2.round = 32)) (s.step T N loads o) := by
  by_cases e : s.round = 32
  · have : s.step T N loads o = pure (none, none, s) := by
      cases o with
      | begin => exact if_pos (by omega)
      | reply p sealed tags =>
        have : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) = none := by rw [e]; cases p <;> rfl
        simp only [Seat.step, this]
    rw [this]; exact ⟨nofun, id⟩
  cases o with
  | begin m past names keys =>
    unfold Seat.step; dsimp only
    refine Only.ite (fun _ => ⟨nofun, id⟩) fun _ => (asks_all _).bind fun _ => Only.ite (fun _ => (asks_all _).bind fun _ => ?_) fun _ => ?_
    all_goals exact Only.map (asks_all _) fun y _ => ⟨nofun, fun c => (e c).elim⟩
  | reply p sealed tags =>
    rcases step_reply s p sealed tags with u | ⟨next, -, u⟩ <;> rw [u]
    · exact ⟨nofun, id⟩
    refine (asks_all _).bind fun ok => Only.ite (fun _ => ⟨nofun, fun c => (e c).elim⟩) fun _ => (asks_all _).bind fun y =>
      (asks_all _).bind fun v => Only.ite (fun _ => ⟨nofun, fun c => (e c).elim⟩) fun _ => Only.ite (fun _ => ?_) fun _ => ?_
    · exact Only.map (asks_all _) fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
    · exact Only.map (asks_all _) fun _ _ => ⟨nofun, fun c => (e c).elim⟩

variable (T N C loads) in
/-- The answers of a session over the key store, with what a store hands on. -/
def ahead : (x : Call Λ F) → (Party → Seat Λ) × Formed → Steps Λ (x.Ans × ((Party → Seat Λ) × Formed) × Option (Stored Λ.Hist))
  | .inl x, u => (fun r => (r.1, u, none)) <$> onOracles Λ (F.answer x F.init)
  | .inr (.inl z), u => .ask (.inl z) fun r => .ret (r, u, none)
  | .inr (.inr (.inl x)), u => (·, u, none) <$> prim (.G x)
  | .inr (.inr (.inr (i, o))), (s, f) => if i ∉ honest N C then pure (none, (s, f), none) else
      (fun y => let b := y.2.2; (y.1, (update s i b, if (s i).round = 28 ∧ b.round = 29 then update f i (stake b) else f),
        y.2.1.map fun p => ⟨p, f, b.hist⟩)) <$> (s i).step T N loads o
variable (T N C loads) in
def visit (x : Call Λ F) (y : Sitting Λ) : Base Λ (x.Ans × Sitting Λ × Option (Stored Λ.Hist)) :=
  (fun r => (r.1.1, (r.1.2.1, r.2), r.1.2.2)) <$> (ahead T N C loads x y.1).serve (below Λ N C) y.2
/-- The state of the later game after a move. -/
def handOn (o : Option (Stored Λ.Hist)) (g : F.S) : F.S := o.elim g (F.store · g)
def join (y : Sitting Λ) (g : F.S) : (wire Λ T N C loads F).S := ((y.1.1, y.1.2, g), y.2)
theorem answer_visit {x : Call Λ F} (f : x.Fits n) (y : Sitting Λ) (g : F.S) : (wire Λ T N C loads F).answer x (join y g) =
    (fun r => (r.1, join r.2.1 (handOn r.2.2 g))) <$> visit T N C loads x y := by
  have e : front Λ T N C loads F x (y.1.1, y.1.2, g) = (fun r => (r.1, r.2.1.1, r.2.1.2, handOn r.2.2 g)) <$> ahead T N C loads x y.1 := by
    obtain ⟨⟨s, u⟩, w⟩ := y
    rcases x with x | z | x | ⟨i, o⟩
    · exact f.elim
    · rfl
    · rfl
    · simp only [front, ahead]
      split_ifs
      · rw [Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        obtain ⟨a, _ | p, b⟩ := y <;> rfl
      · rfl
  show _ <$> (front Λ T N C loads F x (y.1.1, y.1.2, g)).serve _ _ = _
  rw [e, serve_map, visit, Functor.map_map, Functor.map_map]; rfl
theorem sit_visit {x : Call Λ F} (f : x.Fits n) (y : Sitting Λ) (g : F.S) : sit Λ T N C loads F x y g =
    (fun r => (r.1, r.2.1, handOn r.2.2 g)) <$> visit T N C loads x y :=
  (congrArg (_ <$> ·) (answer_visit f y g)).trans (Functor.map_map ..)
variable (n) in
def Seated (y : Sitting Λ) : Prop := ∀ i, Sits n (y.1.1 i)
/-- A party of the session has stored. -/
def Done (y : Sitting Λ) : Prop := ∃ i, (y.1.1 i).round = 32
theorem under_visit (x : Call Λ F) (y : Sitting Λ) (f : x.Fits n) (h : Seated n y) : Only (Under n)
    (fun r => Seated n r.2.1 ∧ (r.2.2.isSome → Done r.2.1) ∧ (Done y → Done r.2.1)) (visit T N C loads x y) := by
  obtain ⟨⟨s, l⟩, w⟩ := y
  refine Only.map (Only.serve (P := fun r : _ × ((Party → Seat Λ) × Formed) × Option (Stored Λ.Hist) => (∀ i, Sits n (r.2.1.1 i)) ∧
    (r.2.2.isSome → ∃ i, (r.2.1.1 i).round = 32) ∧ ((∃ i, (s i).round = 32) → ∃ i, (r.2.1.1 i).round = 32)) ?_ under_below w) fun _ u => u
  rcases x with x | z | x | ⟨i, o⟩
  · exact f.elim
  · exact ⟨trivial, fun _ => ⟨h, nofun, id⟩⟩
  · exact ⟨trivial, fun _ => ⟨h, nofun, id⟩⟩
  · refine Only.ite (fun _ => ⟨h, nofun, id⟩) fun _ => (Only.and (serves_step (h i) o ?_) (step_round ..)).map fun y ⟨u, a, b⟩ =>
      ⟨fun j => ?_, fun c => ⟨i, ?_⟩, fun ⟨j, c⟩ => ⟨j, ?_⟩⟩
    · rintro m a b c rfl; exact f
    · rcases eq_or_ne j i with rfl | e
      · simpa using u
      · simpa [e] using h j
    · simpa using a (by simpa using c)
    · rcases eq_or_ne j i with rfl | e
      · simpa using b c
      · simpa [e] using c
end Graupel.Keygen.Links.Joins.Many
