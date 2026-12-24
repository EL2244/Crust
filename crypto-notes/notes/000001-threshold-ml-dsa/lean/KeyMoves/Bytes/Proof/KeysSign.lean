import KeyMoves.Bytes.Proof.KeysLeaf

/-! # Rules for tests and for steps that sign more than once -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S S₀ : Term T → Prop} {u : Store F} {α β γ δ A : Type} {p : ℕ}
theorem Done.check {S : δ → Term T → Prop} {c : Code F Unit} {Q : Prop} {_ : Decidable Q} {R} {f : Unit → Code F γ} {o : Option δ} {R'}
    (h : X.Sim S₀ u c (if Q then some () else none) R) (no : ¬ Q → o = none) (yes : Q → ∀ u', X.Next S₀ u u' → X.Done S₀ S u' (f ()) o R') :
    X.Done S₀ S u (c >>= f) o R' := by
  have : o = (if Q then some () else none).bind fun _ => o := by
    split
    exacts [rfl, no ‹_›]
  rw [this]
  exact .bind h fun u' _ _ e n _ => yes (by by_contra c; simp [c] at e) u' n
/-- After code that has signed. -/
theorem Ends.after {c : Code F α} {R : Store F → α → Unit → Prop} {f : α → Code F γ} {d : δ} {R' : Store F → γ → δ → Prop} (h : X.Ends S u c (some ()) R)
    (k : ∀ u' a, X.Wf u' → X.Fine u'.book → X.Grows S u u' → R u' a () → X.Ends S u' (f a) (some d) R') : X.Ends S u (c >>= f) (some d) R' := fun w good => by
  have g : X.Good (X.run c u).2.book := by
    rw [run_bind] at good
    rcases e : (X.run c u).1 with _ | a <;> rw [e] at good
    exacts [good, good.down (run_le (run_le w.fit.got c).1 _).2]
  obtain ⟨w', gr, m⟩ := h w g
  rw [run_bind] at good ⊢
  rcases e : (X.run c u).1 with _ | a <;> rw [e] at m good
  · exact m.elim
  obtain ⟨w'', gr', m'⟩ := k _ a w' ⟨g, w'.fit⟩ gr m w' good
  refine ⟨w'', gr.trans gr', ?_⟩
  revert m'
  simp only [Option.elim_some]
  cases (X.run (f a) (X.run c u).2).1 <;> exact id
theorem signs_append (l l' : List (Place × ℕ)) (signed) :
    X.signs (l ++ l') signed = ((X.signs l signed).1 ++ (X.signs l' (X.signs l signed).2).1, (X.signs l' (X.signs l signed).2).2) := by
  induction l generalizing signed with
  | nil => rfl
  | cons y l ih => simp only [List.cons_append, signs, ih]
/-- A loop in which each pass gives the strings `j x` and then signs one word. -/
theorem Ends.signing {l : List A} {f : A → Code F α} {w : A → KeyMoves.Word (On T)} {j : A → ℕ → α} {Q : A → Book F → Prop} (up : ∀ x, Up (Q x))
    (h : ∀ u', u.book ≤ u'.book → ∀ x ∈ l, X.Ends S u' (f x) (some ()) fun v a _ => ∃ σ, a = j x σ ∧ ([σ], v.signed) = X.signs [(p, X.G.H (w x))] u'.signed ∧ Q x v.book) :
    X.Ends S u (l.mapM f) (some ()) fun v a _ => let z := X.signs (l.map fun x => (p, X.G.H (w x))) u.signed
      a = List.zipWith j l z.1 ∧ v.signed = z.2 ∧ ∀ x ∈ l, Q x v.book := by
  induction l generalizing u with
  | nil => exact .pure ⟨rfl, rfl, nofun⟩
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (h u le_rfl x (by simp)).after fun u₁ a _ _ g ⟨σ, ea, es, q⟩ =>
      (ih fun u' le y m => h u' (g.le.trans le) y (by simp [m])).after fun u₂ a' _ _ g' ⟨ea', es', q'⟩ => .pure ?_
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj es
    simp only [signs, List.cons.injEq, and_true] at e₁ e₂
    simp only [List.map_cons, signs, List.zipWith_cons_cons, ← e₁, ← e₂, ea, ea', es', true_and]
    exact fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ up x _ _ g'.le q) (q' y)
theorem signs_length (l : List (Place × ℕ)) (signed) : (X.signs l signed).1.length = l.length := by
  induction l generalizing signed with
  | nil => rfl
  | cons y l ih => simp only [signs, List.length_cons, ih]
end Case

end KeyMoves.Bytes
