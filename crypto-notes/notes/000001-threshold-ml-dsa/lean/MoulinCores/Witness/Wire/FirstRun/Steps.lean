import MoulinCores.Witness.Wire.Run.Steps
import MoulinCores.Proof.Wire.Ends.Facts
import MoulinCores.Statement.Wire.First

/-! # The first kind: what an opening, a reply and a release change in the book, and parts of a run -/
noncomputable section
namespace MoulinCores.Wire.First.Witness.Run
open Common Common.KeyOnly Finset Function Classical
open Wire.Witness.Run (Joint blur)
open Ends (ends_ite ends_vault)
variable {p : Profile} {α β σ τ : Type} (N : Counts) (B : Book p) (n i : ℕ) (j : p.Party)

theorem ends_act {x : Act p} {Φ : Option x.Shows × Book p → Prop} (no : Φ (none, B)) (h : ∀ pk r, Outer.Ends Φ (B.act ∅ N pk n r x)) :
    Outer.Ends Φ (Book.step ∅ N (.act n x) B) := by
  simp only [Book.step]; split
  exacts [h _ _, no]
theorem open_facts (κ : Name) : Outer.Ends (fun o => (∀ l a ph v, o.2.phase l a = some (ph, v) → (∃ s, ph = .after s) ∨ B.phase l a = some (ph, v)) ∧
    ∀ a s l, o.2.opens a s l ≠ none → B.opens a s l ≠ none ∨ ∃ v, B.phase l a = some (.before s, v)) (Book.step ∅ N (.act n (.open i j κ)) B) := by
  refine ends_act N B n ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩ fun pk r => ?_
  simp only [Book.act]; split
  · next s v h =>
    have key (w : View) (P : Item p → Prop) : let B' : Book p := { (B.mark j P .spent).setPhase j (n, i) (some (.after s, w)) with
        opens := update B.opens (n, i) (update (B.opens (n, i)) s (update (B.opens (n, i) s) j (some w))) }
        (∀ l a ph v, B'.phase l a = some (ph, v) → (∃ s, ph = .after s) ∨ B.phase l a = some (ph, v)) ∧
          ∀ a s l, B'.opens a s l ≠ none → B.opens a s l ≠ none ∨ ∃ v, B.phase l a = some (.before s, v) := by
      refine ⟨fun l a ph v e => ?_, fun a s' l e => ?_⟩
      · replace e : ((B.mark j P .spent).setPhase j (n, i) (some (.after s, w))).phase l a = _ := e
        rw [Book.setPhase_phase] at e; split_ifs at e
        · cases e; exact .inl ⟨_, rfl⟩
        · exact .inr e
      · by_cases x : a = (n, i) ∧ s' = s ∧ l = j
        · obtain ⟨rfl, rfl, rfl⟩ := x; exact .inr ⟨_, h⟩
        · refine .inl fun z => e ?_
          show update B.opens (n, i) (update (B.opens (n, i)) s (update (B.opens (n, i) s) j (some w))) a s' l = none
          by_cases x₁ : a = (n, i)
          · subst x₁
            by_cases x₂ : s' = s
            · subst x₂; rw [update_self, update_self, update_of_ne fun x₃ => x ⟨rfl, rfl, x₃⟩]; exact z
            · rw [update_self, update_of_ne x₂]; exact z
          · rw [update_of_ne x₁]; exact z
    simp only [ends_ite, Outer.Ends.map_iff, Outer.Ends.seq_iff, Outer.Ends.pure_iff, ends_vault]
    exact ⟨fun _ _ => ⟨fun _ _ _ => key .., fun _ => key ..⟩, fun _ => ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩⟩
  · exact ⟨fun _ _ _ _ e => .inr e, fun _ _ _ e => .inl e⟩
theorem tell_facts (S : ∀ l a s v, B.phase l a = some (.after s, v) → B.opens a s l = some v) (ψ D) : ∃ r B', Book.step ∅ N (.act n (.tell i j ψ D)) B = pure (r, B') ∧ ∀ l a v, B'.phase l a = some (.releasing, v) →
    B.phase l a = some (.releasing, v) ∨ testing B' (.act n (.tell i j ψ D)) r = some (a, l, v) := by
  have no : ∀ l a v, B.phase l a = some (.releasing, v) →
    B.phase l a = some (.releasing, v) ∨ testing B (.act n (.tell i j ψ D)) none = some (a, l, v) := fun _ _ _ e => .inl e
  simp only [Book.step]; split
  swap
  · exact ⟨_, _, rfl, no⟩
  simp only [Book.act]; split
  swap
  · exact ⟨_, _, rfl, no⟩
  rename_i s w h
  refine ⟨_, _, rfl, fun l a v e => ?_⟩
  by_cases x : l = j ∧ a = (n, i)
  · obtain ⟨rfl, rfl⟩ := x
    refine .inr ?_
    split_ifs at e ⊢ with h₁ h₂ <;> simp only [Book.setPhase_phase, Book.close_phase, and_self, if_true, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and, true_and] at e
    subst h₂ e
    exact congrArg (Option.map _) (S _ _ _ _ h)
  · refine .inl ?_
    split_ifs at e <;> simpa only [Book.setPhase_phase, Book.close_phase, if_neg x] using e
theorem release_facts : Outer.Ends (fun o => o.2.signed = B.signed ∧ o.2.opens = B.opens ∧ ((o.1 = none ∧ o.2 = B) ∨
    ∃ u, B.phase j (n, i) = some (.releasing, u) ∧ (∀ l a, o.2.phase l a = if l = j ∧ a = (n, i) then none else B.phase l a) ∧
      ∀ a l, o.2.releases a l = if a = (n, i) ∧ l = j then some u else B.releases a l)) (Book.step ∅ N (.act n (.release i j)) B) := by
  refine ends_act N B n ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ fun pk r => ?_
  simp only [Book.act]; split
  · next u h =>
    have e₁ (P : Item p → Prop) (l a) : ((B.mark j P .spent).close j (n, i)).phase l a = if l = j ∧ a = (n, i) then none else B.phase l a :=
      Book.close_phase ..
    have e₂ (a l) : update B.releases (n, i) (update (B.releases (n, i)) j (some u)) a l = if a = (n, i) ∧ l = j then some u else B.releases a l := by
      simp only [update_apply]; grind
    refine (ends_ite ..).2 ⟨fun _ => (Outer.Ends.map_iff _ _).2 ((ends_ite ..).2 ⟨fun _ => (Outer.Ends.seq_iff _ _).2 fun t => ?_,
      fun _ => ⟨rfl, rfl, .inr ⟨u, h, e₁ _, e₂⟩⟩⟩), fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
    refine (Outer.Ends.pure_iff _).2 ?_
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, .inr ⟨u, h, e₁ _, e₂⟩⟩
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem and_left {Rel : α → β → Prop} {P : α → Prop} {l : PMF α} {l' : PMF β} (h : Joint Rel l l') (hP : ∀ a ∈ l.support, P a) :
    Joint (fun a b => Rel a b ∧ P a) l l' :=
  let ⟨μ, a, b, c⟩ := h; ⟨μ, a, b, fun x hx => ⟨c x hx, hP _ (a ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩)⟩⟩

/-- The part makes calls that meet `Q`, and reads no part of a reply that the clerk leaves empty. -/
def Part (Q : Call p → Prop) : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Part Q (k b) | .ask (.inl _) k => ∀ r, Part Q (k r)
  | .ask (.inr x) k => Q x ∧ ∀ r, k r = k (blur x r) ∧ Part Q (k r)
variable {Q : Call p → Prop}
theorem Part.bind {m : Adversary p α} {f : α → Adversary p β} (h : Part Q m) (h' : ∀ a, Part Q (f a)) : Part Q (m >>= f) := by
  induction m with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ⟨congrArg (· >>= f) (h.2 r).1, ih r (h.2 r).2⟩⟩
theorem Part.call {x : Call p} (hx : Q x) {f : x.Reply → α} (hf : ∀ r, f r = f (blur x r)) :
    Part Q (f <$> call (R := Two (fun _ => Out) Call.Reply) (.inr x)) := ⟨hx, fun r => ⟨congrArg Prog.ret (hf r), trivial⟩⟩
theorem Part.drop {x : Call p} (hx : Q x) {f : Adversary p α} (hf : Part Q f) :
    Part Q (Common.call (R := Two (fun _ => Out) Call.Reply) (.inr x) >>= fun _ => f) := ⟨hx, fun _ => ⟨rfl, hf⟩⟩
theorem Part.forM {ι : Type} {f : ι → Adversary p Unit} (l : List ι) (h : ∀ j ∈ l, Part Q (f j)) : Part Q (l.forM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j (by simp)).bind fun _ => ih fun i hi => h i (by simp [hi])
theorem Part.mapM {ι : Type} {f : ι → Adversary p α} (l : List ι) (h : ∀ j, Part Q (f j)) : Part Q (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j).bind fun _ => ih.bind fun _ => trivial
/-- Step by step, the two runs of a part keep `Rel` and give one result. -/
theorem Part.joint {I : (x : Bytes ⊕ Call p) → σ → PMF (Two (fun _ => Out) Call.Reply x × σ)}
    {K : (x : Bytes ⊕ Call p) → τ → PMF (Two (fun _ => Out) Call.Reply x × τ)} {H : Bytes → Out} {Rel : σ → τ → Prop}
    (hI : ∀ z s, I (.inl z) s = .pure (H z, s)) (hK : ∀ z t, K (.inl z) t = .pure (H z, t))
    (step : ∀ x s t, Q x → Rel s t → Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {m : Adversary p α} (h : Part Q m) {s : σ} {t : τ} (i : Rel s t) :
    Joint (fun r r' => r'.1 = r.1 ∧ Rel r.2 r'.2) (lawWith I m s) (lawWith K m t) := by
  induction m generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b) i
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _) i
    · refine (step x s t h.1 i).bind fun r r' ⟨e, i'⟩ => ?_
      have := ih r.1 (h.2 r.1).2 i'
      rw [e, ← (h.2 r.1).1]; exact this
/-- A loop of calls whose replies nobody reads. -/
theorem joint_calls {I : (x : Bytes ⊕ Call p) → σ → PMF (Two (fun _ => Out) Call.Reply x × σ)}
    {K : (x : Bytes ⊕ Call p) → τ → PMF (Two (fun _ => Out) Call.Reply x × τ)} {Rel : σ → τ → Prop} {ι : Type} (x : ι → Call p) (l : List ι)
    (step : ∀ j ∈ l, ∀ s t, Rel s t → Joint (fun r r' => Rel r.2 r'.2) (I (.inr (x j)) s) (K (.inr (x j)) t)) {s : σ} {t : τ} (i : Rel s t) :
    let m : Adversary p Unit := l.forM fun j => call (R := Two (fun _ => Out) Call.Reply) (.inr (x j)) >>= fun _ => pure ()
    Joint (fun r r' => Rel r.2 r'.2) (lawWith I m s) (lawWith K m t) := by
  induction l generalizing s t with
  | nil => exact .pure i
  | cons j l ih => exact (step j (by simp) s t i).bind fun r r' i' => ih (fun i hi => step i (by simp [hi])) i'

end MoulinCores.Wire.First.Witness.Run
