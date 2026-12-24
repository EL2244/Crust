import Graupel.Keygen.Links.Proof.Costs
/-! # The calls of a move in rounds 23 to 32 and in signing, on all paths

Each draw in these moves can give every value, so a count along the paths that can occur is a count along all paths. -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each draw can give every value. -/
def Full : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b, b ∈ p.support ∧ Full (k b)
  | .ask _ k => ∀ r, Full (k r)
theorem Full.calls {o : Q → Bool} {p : Prog Q R α} {n} (f : Full p) (h : Law.Calls o p n) : p.Calls o n := by
  induction p generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (f b).2 (h b (f b).1)
  | ask x k ih => exact ⟨h.1, fun r => ih r (f r) (h.2 r)⟩
theorem Full.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Full p) (h' : ∀ a, Full (f a)) : Full (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ⟨(h b).1, ih b (h b).2⟩
  | ask x k ih => exact fun r => ih r (h r)
theorem Full.pure (a : α) : Full (pure a : Prog Q R α) := trivial
theorem Full.call (x : Q) : Full (call x : Prog Q R _) := fun _ => trivial
theorem Full.ask (x : Q) : Full (.ask x .ret : Prog Q R _) := fun _ => trivial
theorem Full.unif [Fintype α] [Nonempty α] : Full (sample (unif α) : Prog Q R _) := fun b => ⟨PMF.mem_support_uniformOfFintype b, trivial⟩
theorem Full.map {p : Prog Q R α} {f : α → β} (h : Full p) : Full (f <$> p) := h.bind fun _ => trivial
theorem Full.ite {c : Prop} {i : Decidable c} {p q : Prog Q R α} (h : Full p) (h' : Full q) : Full (@ite _ c i p q) := by
  cases i <;> assumption
theorem Full.elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Full p) (h' : ∀ y, Full (f y)) : Full (x.elim p f) := by
  cases x; exacts [h, h' _]
theorem Full.each {n} {f : Fin n → Prog Q R α} (h : ∀ i, Full (f i)) : Full (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Full.mapM {f : β → Prog Q R α} (h : ∀ i, Full (f i)) (l : List β) : Full (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => trivial
theorem Full.via {p : Prog Q R α} {g : (x : Q) → Prog Q' R' (R x)} (h : Full p) (hg : ∀ x, Full (g x)) : Full (p.via g) := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ⟨(h b).1, ih b (h b).2⟩
  | ask x k ih => exact (hg x).bind fun r => ih r (h r)
theorem Full.serve {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Full p) (hg : ∀ x s, Full (g x s)) (s) :
    Full (p.serve g s) := by
  induction p generalizing s with
  | ret => trivial
  | draw l k ih => exact fun b => ⟨(h b).1, ih b (h b).2 s⟩
  | ask x k ih => exact (hg x s).bind fun r => ih r.1 (h r.1) r.2
end

variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {a : ℕ}
theorem full_step (s : State E) (r x) : Full (Graupel.step s r x) := by
  unfold Graupel.step commitW gated shareValue shareResponse pickChallenge openAll forEach digest shake Graupel.pad coins oracle Graupel.hash
  dsimp only
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .call _ | exact .unif | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
      | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_ | refine .mapM (fun _ => ?_) _
    | split
theorem full_move (x : Move (scheme F T N)) (g) : Full ((model F T N).answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact fun _ => trivial
  · refine .ite (fun _ => ⟨(PMF.mem_support_pure_iff ..).2 rfl, .bind (.pure _) fun _ =>
      .bind (.serve ?_ (fun y _ => ?_) _) fun _ => .pure _⟩) trivial
    · dsimp only [scheme, Threshold.onOracles]
      refine .via (.elim (.pure _) fun _ => .map (.via (full_step ..) fun y => ?_)) fun _ _ => trivial
      cases y; exacts [fun _ => trivial, trivial, trivial]
    · rcases y with y | y; exacts [fun _ => trivial, y.elim]
  · trivial
  · exact x.elim
theorem full_take {v : View} {ι r p} (h : v.take ι r = some p) : Full p := by
  unfold View.take at h
  split at h <;> cases h <;> first | trivial | exact fun _ => trivial | exact fun _ _ _ => trivial
theorem full_seat (s : Seat Λ) (o : Order Λ) : Full (s.step T N loads o) := by
  unfold Seat.step Seat.store Seat.speak Seat.gather Seat.hear Seat.opened Seat.tested Seat.tagsTo among prim
  dsimp only
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .ask _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
      | refine .each fun _ => ?_ | exact .via (full_take ‹_›) fun _ => .ask _
    | split
theorem full_below (x) (w : Ring Λ) : Full (below Λ N C x w) := by
  have stream (i j y) : Full (w.stream C i j y) := .ite trivial fun _ => trivial
  have zero (i ι h) : Full (w.zeroShare N C i ι h) := .map (.each fun _ => .ite (.map (stream ..)) trivial)
  rcases x with z | x
  · exact fun _ => trivial
  cases x with
  | link | reveal => trivial
  | pad => exact .map (zero ..)
  | masks | errors | coinKey | G => exact fun _ => trivial
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact (zero ..).bind fun _ _ _ => trivial
  | _ => exact .map (stream ..)
theorem full_answer (x s) : Full ((wire Λ T N C loads F).answer x s) := by
  refine .map (.serve ?_ full_below _)
  rcases x with x | z | x | ⟨i, o⟩
  exacts [.ite (.map (.via (full_move ..) fun _ _ => trivial)) trivial, fun _ => trivial, fun _ => trivial,
    .ite trivial (.map (full_seat ..))]
theorem calls_last {o} (h : ∀ z, (o (.inl z)).toNat ≤ a) (f s) : ((wire Λ T N C loads F).last f s).Calls o (a * 4) :=
  Prog.Calls.map (Prog.Calls.via (o := fun _ => true) (fun _ => by exact ⟨(h _).trans (mul_one a).ge, fun _ => trivial⟩)
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩)
end Graupel.Keygen.Links.Counts
