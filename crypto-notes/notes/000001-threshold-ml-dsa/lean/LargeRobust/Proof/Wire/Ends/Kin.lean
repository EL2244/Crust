import LargeRobust.Proof.Wire.Ends.Lift

/-! # The code of the translator reads only the values that have shown -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {a b M M' : Notes W} {P : Use → View W → Prop} {u : Use} {v : View W} {j : p.Party}

/-- Two notes with the same messages, pads and set values, which keep the names, values and books of a and b. Pads are fixed only where P holds. -/
structure Kin (a b : Notes W) (P : Use → View W → Prop) (M M' : Notes W) : Prop where
  (sent : M.sent = M'.sent) (pads : M.pads = M'.pads) (set : M.set = M'.set) (names : M.names = a.names ∧ M'.names = a.names)
  (values : M.values = a.values ∧ M'.values = b.values) (book : M.book = a.book ∧ M'.book = b.book) (fixed : ∀ u v, M'.pads u v ≠ none → P u v)
/-- The values agree where the terms of the use read them. -/
def Reads (a b : Notes W) (u : Use) (v : View W) : Prop := match u with
  | .list | .number => (a.values v.list).coin = (b.values v.list).coin | _ => ((a.values v.list).bit ↔ (b.values v.list).bit)
theorem twin_fold {α γ : Type} {Rel : α → α → Prop} {f f' : α → γ → Bare R α} (k : ∀ x y z, Rel x y → Twin Rel (onCells (f x z)) (onCells (f' y z))) (L : List γ) {x y}
    (h : Rel x y) : Twin Rel (onCells (L.foldlM f x)) (onCells (L.foldlM f' y)) := by
  induction L generalizing x y with
  | nil => exact Twin.pure h
  | cons z L ih => rw [List.foldlM_cons, List.foldlM_cons, onCells_bind, onCells_bind]; exact (k x y z h).bind fun _ _ h => ih h
namespace Kin
variable (h : Kin a b P M M')
include h
theorem terms (e : Reads a b u v) : (M.terms C C' u v : Bare R _) = M'.terms C C' u v := by
  have t (y : (Fin p.T → W.E) × W.E) (j) : term R u v (points R C' a.names v { a.values v.list with blind := y.1, refusal := y.2 } j) =
      term R u v (points R C' a.names v { b.values v.list with blind := y.1, refusal := y.2 } j) := by
    funext k i l
    cases u <;> simp only [Reads] at e <;> simp only [term, points, e]
  simp only [Notes.terms, Notes.points, h.names, h.values, bind_map_left, t]
theorem say {last} (e : last ∨ P u v → Reads a b u v) :
    Twin (fun r r' => r.1 = r'.1 ∧ Kin a b P r.2 r'.2) (onCells (M.say (R := R) C C' u v j last)) (onCells (M'.say C C' u v j last)) := by
  simp only [Notes.say, onCells_bind, h.sent, h.pads]
  have go (y) : Twin (R := R) (fun r r' => r.1 = r'.1 ∧ Kin a b P r.2 r'.2) (onCells (pure (y, { M with sent := update M'.sent u (update (M'.sent u) v (update (M'.sent u v) j (some y))), pads := M'.pads })))
      (onCells (pure (y, { M' with sent := update M'.sent u (update (M'.sent u) v (update (M'.sent u v) j (some y))) }))) := Twin.pure ⟨rfl, { h with sent := rfl, pads := rfl }⟩
  rcases w : M'.pads u v with _ | π
  · simp only [Option.elim_none]
    by_cases l : last
    · rw [h.terms (e (.inl l))]; exact Twin.same _ go
    · simp only [if_neg l]; exact Twin.same _ go
  · simp only [Option.elim_some]; rw [h.terms (e (.inr (h.fixed u v (by simp [w]))))]; exact Twin.same _ go
theorem fix (e : Reads a b u v) (f : P u v) : Twin (Kin a b P) (onCells (M.fix (R := R) C C' u v)) (onCells (M'.fix C C' u v)) := by
  simp only [Notes.fix, h.pads, h.sent, h.terms e]
  split_ifs
  · simp only [onCells_bind]
    refine Twin.same _ fun _ => Twin.same _ fun _ => Twin.pure { h with sent := rfl, pads := rfl, fixed := fun u' v' z => ?_ }
    by_cases w : u' = u ∧ v' = v
    · exact w.1 ▸ w.2 ▸ f
    · refine h.fixed u' v' ?_
      by_cases w' : u' = u
      · subst w'; simpa [update_of_ne fun z => w ⟨rfl, z⟩] using z
      · simpa [w'] using z
  · exact Twin.pure h
theorem reveal (e : if v.poly = none then (a.values v.list).number = (b.values v.list).number else (a.values v.list).response = (b.values v.list).response) :
    Twin (Kin a b P) (onCells (M.reveal (R := R) C C' v)) (onCells (M'.reveal C C' v)) := by
  simp only [Notes.reveal, Notes.points, h.names, h.values, bind_map_left, onCells_bind]
  refine Twin.same _ fun y => ?_
  refine twin_fold (fun M M' i h => ?_) _ h
  simp only [onCells_bind]
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => Twin.pure ⟨h.sent, h.pads, ?_, h.names, h.values, h.book, h.fixed⟩
  by_cases w : v.poly = none
  · rw [if_pos w] at e; simp only [if_pos w, h.set, points, e]
  · rw [if_neg w] at e; simp only [if_neg w, h.set, points, e]
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {q q' : Bare R (Notes W)} {γ : Type} {Rel : γ → γ → Prop} {f f' : Notes W → Bare R γ} (e : c ↔ c')
    (t : c → Twin (Kin a b P) (onCells q) (onCells q')) (k : ∀ M M', Kin a b P M M' → Twin Rel (onCells (f M)) (onCells (f' M'))) :
    Twin Rel (onCells (if c then q >>= f else pure M >>= f)) (onCells (if c' then q' >>= f' else pure M' >>= f')) := by
  by_cases z : c
  · rw [if_pos z, if_pos (e.1 z), onCells_bind, onCells_bind]; exact (t z).bind k
  · rw [if_neg z, if_neg (mt e.2 z)]; exact k _ _ h
theorem baring {o : Opening} (bk : a.book.lists j v.list.coin = some (a.names.down C' v) ↔ b.book.lists j v.list.coin = some (a.names.down C' v))
    (e₁ : ∀ x ∈ (o.uses v).1, Reads a b x.1 x.2 ∧ P x.1 x.2) (e₂ : ∀ x ∈ (o.uses v).2, Reads a b x v ∧ P x v ∧
      if v.poly = none then (a.values v.list).number = (b.values v.list).number else (a.values v.list).response = (b.values v.list).response)
    (e₃ : ∀ y : (Fin p.T → W.E) × W.E, o.cut v (points R C' a.names v { a.values v.list with blind := y.1, refusal := y.2 } j) =
      o.cut v (points R C' a.names v { b.values v.list with blind := y.1, refusal := y.2 } j)) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.1 = some (r.1.getD {}) ∧ Kin a b P r.2 r'.2) (onCells (M.baring (R := R) C C' o v j)) (onCells (M'.baring C C' o v j)) := by
  simp only [Notes.baring, onCells_bind]
  refine Twin.bind (Rel := Kin a b P) ?_ fun M M' h => Twin.bind (Rel := Kin a b P) ?_ fun M M' h => ?_
  · rcases w : (o.uses v).1 with _ | x; exacts [Twin.pure h, h.fix (e₁ x w).1 (e₁ x w).2]
  · rcases w : (o.uses v).2 with _ | x
    · exact Twin.pure h
    · simp only [Option.elim_some, onCells_bind]; exact (h.fix (e₂ x w).1 (e₂ x w).2.1).bind fun _ _ h => h.reveal (e₂ x w).2.2
  · simp only [Notes.points, h.names, h.values, h.book, onCells_map, bind_map_left, e₃, bk, h.pads]
    refine Twin.same _ fun y => ?_
    split_ifs
    · simp only [onCells_bind]; exact Twin.same _ fun _ => Twin.pure ⟨rfl, rfl, h⟩
    · exact Twin.pure ⟨rfl, rfl, h⟩
theorem saying {last} (e₁ : ∀ u, last ∨ P u v → (v.toss = none → u = .list) → (v.toss ≠ none → v.poly = none → u = .number) → (v.poly ≠ none → u = .release ∨ u = .refusal) → Reads a b u v)
    (e₂ : last → v.toss ≠ none → v.chal ≠ none → if v.poly = none then (a.values v.list).number = (b.values v.list).number else
      (a.values v.list).bit → (a.values v.list).response = (b.values v.list).response) (sh : v.toss = none → v.poly = none) :
    Twin (fun r r' => r.1 = r'.1 ∧ Kin a b P r.2 r'.2) (onCells (saying (R := R) C C' M v j last)) (onCells (saying C C' M' v j last)) := by
  have last' {γ δ : Type} {q : Bare R γ} {q' : Bare R δ} {f : γ → δ → Sent W} {M M'} (h : Kin a b P M M') : Twin (fun r r' => r.1 = r'.1 ∧ Kin a b P r.2 r'.2)
      (onCells (q >>= fun x => q' >>= fun y => pure (f x y, M))) (onCells (q >>= fun x => q' >>= fun y => pure (f x y, M'))) := by
    simp only [onCells_bind]; exact Twin.same _ fun _ => Twin.same _ fun _ => Twin.pure ⟨rfl, h⟩
  unfold Wire.saying
  by_cases t : v.toss = none
  · rw [if_pos t, if_pos t, onCells_map, onCells_map]
    exact Twin.map ((h.say fun z => e₁ _ z (fun _ => rfl) (fun x => (x t).elim) fun x => (x (sh t)).elim).mono fun _ _ z => ⟨by rw [z.1], z.2⟩)
  rw [if_neg t, if_neg t]
  by_cases c : v.chal = none
  · rw [if_pos c, if_pos c]; exact Twin.pure ⟨rfl, h⟩
  rw [if_neg c, if_neg c]
  by_cases w : v.poly = none
  · rw [if_pos w, if_pos w, onCells_bind, onCells_bind]
    refine (h.say fun z => e₁ _ z (fun x => (t x).elim) (fun _ _ => rfl) fun x => (x w).elim).bind ?_
    rintro ⟨y, M⟩ ⟨_, M'⟩ ⟨rfl, h⟩
    exact h.ite .rfl (fun l => h.reveal (by simpa only [if_pos w] using e₂ l t c)) fun _ _ h => last' h
  · rw [if_neg w, if_neg w, onCells_bind, onCells_bind]
    have rd (u) (x : u = .release ∨ u = .refusal) (z) := e₁ u z (fun x => (t x).elim) (fun _ x => (w x).elim) fun _ => x
    refine (h.say (rd _ (.inl rfl))).bind ?_
    rintro ⟨y, M⟩ ⟨_, M'⟩ ⟨rfl, h⟩
    dsimp only
    rw [onCells_bind, onCells_bind]
    refine (h.say (rd _ (.inr rfl))).bind ?_
    rintro ⟨y', M⟩ ⟨_, M'⟩ ⟨rfl, h⟩
    refine h.ite (and_congr_right fun l => by rw [h.values.1, h.values.2]; exact rd _ (.inl rfl) (.inl l)) (fun l => h.reveal ?_) fun _ _ h => last' h
    have := e₂ l.1 t c
    rw [if_neg w] at this ⊢; exact this (h.values.1 ▸ l.2)
end Kin

end LargeRobust.Wire.Ends
