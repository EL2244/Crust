import LateApproval.Statement.Gate
import Common.Tools.Law

/-! # The gate adds no call, is transparent for late approvals, and keeps an invariant of its host -/
noncomputable section
namespace LateApproval
open Common Finset Function Classical
open MoulinTables (Profile Listing Name)
variable {p : Profile} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Results on all paths -/
namespace Ends
theorem bind {P : β → Prop} (c : Prog Q R α) (f : α → Prog Q R β) : Leaves P (c >>= f) ↔ Leaves (fun a => Leaves P (f a)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem map {P : β → Prop} (f : α → β) (c : Prog Q R α) : Leaves P (f <$> c) ↔ Leaves (fun a => P (f a)) c := bind c _
theorem mono {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem any {P : α → Prop} (c : Prog Q R α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem and {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem seq {P : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := (bind c f).2 (any c h)
theorem fmap {P : β → Prop} (c : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) := (map f c).2 (any c h)
theorem after {P : β → Prop} {I : α → Prop} {c : Prog Q R α} (hc : Leaves I c) {f : α → Prog Q R β} (h : ∀ a, I a → Leaves P (f a)) :
    Leaves P (c >>= f) := (bind c f).2 (mono hc h)
/-- A host does not add results. -/
theorem served {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw l k ih => exact fun b => ih b (hc b) s
  | ask x k ih => exact seq _ fun r => ih r.1 (hc _) r.2
/-- An invariant of a host. -/
theorem serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (c : Prog Q R α) {s : σ}
    (i : I s) : Leaves (fun r => I r.2) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b i
  | ask x k ih => exact after (keep x s i) fun r e => ih r.1 e
theorem aside {Z : Type} {V : Z → Type} {P : α → Prop} (ν : (z : Z) → PMF (V z)) {c : Prog (Q ⊕ Z) (Two R V) α} (hc : Leaves P c) :
    Leaves P (Common.aside ν c) := (map _ _).2 (served hc _ _)
theorem fixed {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (g : (x : Q) → R x) : ∀ a ∈ (Common.fixed g c).support, P a := by
  intro a ha
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hc _ r hr
/-- An event that implies another at each result has no larger chance. -/
theorem envPr (E : Env Q R) (c : Prog Q R α) {φ ψ : α → Prop} (h : Leaves (fun a => φ a → ψ a) c) : E.Pr (φ <$> c) ≤ E.Pr (ψ <$> c) :=
  E.pr_mono_map c fun a ha => by
    obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact lawWith_leaves h s r hr
theorem pr (c : P α) {φ ψ : α → Prop} (h : Leaves (fun a => φ a → ψ a) c) : Pr (φ <$> c) ≤ Pr (ψ <$> c) := by
  rw [← World.rom_pr, ← World.rom_pr]; exact envPr _ c h
end Ends

/-! ## One call at the gate -/
namespace Door
variable (d : Door p R)
theorem step_open {x : Q} {G : Gate p} (h : ∀ y ∈ d.opens x, ¬ G.Waits y.1 y.2.1) :
    d.step (.inr (.inl x)) G = (fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x) := by
  simp only [step]
  cases e : d.opens x with
  | none => rfl
  | some y => rw [Option.filter_some, if_neg (by simpa using h y e)]; rfl
theorem step_shut {x : Q} {G : Gate p} {y} (e : d.opens x = some y) (h : G.Waits y.1 y.2.1) : d.step (.inr (.inl x)) G = pure (y.2.2, G) := by
  simp only [step]
  rw [e, Option.filter_some, if_pos (by simpa using h)]; rfl
theorem step_cases (x : Q) (G : Gate p) : ((∀ y ∈ d.opens x, ¬ G.Waits y.1 y.2.1) ∧
    d.step (.inr (.inl x)) G = (fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x)) ∨
    ∃ y ∈ d.opens x, G.Waits y.1 y.2.1 ∧ d.step (.inr (.inl x)) G = pure (y.2.2, G) := by
  by_cases h : ∀ y ∈ d.opens x, ¬ G.Waits y.1 y.2.1
  · exact .inl ⟨h, d.step_open h⟩
  · push Not at h
    obtain ⟨y, e, w⟩ := h
    exact .inr ⟨y, e, w, d.step_shut e w⟩
theorem step_calls (o : Bytes ⊕ Q → Bool) (x) (G : Gate p) : (d.step x G).Calls o (1 * (beside (p := p) o x).toNat) := by
  rcases x with z | x | a
  · exact (Prog.Calls.call _).map.mono (by simp [beside])
  · rcases d.step_cases x G with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
    · exact (Prog.Calls.call _).map.mono (by simp [beside])
    · trivial
  · trivial

/-- **An invariant of the gate and the host below it.** It must survive calls of the hash, approvals and the moves that the gate lets pass. -/
theorem keeps {I : Gate p → σ → Prop} {h : (x : Bytes ⊕ Q) → σ → Prog Q' R' (Two (fun _ => Out) R x × σ)}
    (hash : ∀ z G s, I G s → Leaves (fun r => I G r.2) (h (.inl z) s))
    (give : ∀ a G s, I G s → I { G with given := insert a G.given } s)
    (move : ∀ x G s, I G s → (∀ y ∈ d.opens x, ¬ G.Waits y.1 y.2.1) → Leaves (fun r => I (G.join (d.joins x r.1)) r.2) (h (.inr x) s))
    (A : Announcer p R α) {G : Gate p} {s : σ} (i : I G s) : Leaves (fun r => I r.1.2 r.2) ((A.serve d.step G).serve h s) := by
  induction A using Prog.induction_do generalizing G s with
  | hp a => exact i
  | hs β l k ih => exact fun b => ih b i
  | hc x k ih =>
    rw [serve_seq, serve_call, serve_seq]
    rcases x with z | x | a
    · simp only [step, serve_map, serve_call, bind_map_left]
      exact Ends.after (hash z G s i) fun r e => ih _ e
    · rcases d.step_cases x G with ⟨w, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
      · simp only [serve_map, serve_call, bind_map_left]
        exact Ends.after (move x G s i w) fun r e => ih _ e
      · exact ih _ i
    · exact ih _ (give a G s i)
end Door

/-! ## The two claims -/
theorem law_bind {o : Q → Bool} {c : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hc : c.Calls o a) (hf : ∀ x, Law.Calls o (f x) b) {n} (le : a + b ≤ n) :
    Law.Calls o (c >>= f) n := by
  have up {c : Prog Q R β} {a b : ℕ} (h : Law.Calls o c a) (le : a ≤ b) : Law.Calls o c b := by
    induction c generalizing a b with
    | ret a => trivial
    | draw l k ih => exact fun x e => ih x (h x e) le
    | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
  induction c generalizing a n with
  | ret x => exact up (hf x) (by omega)
  | draw l k ih => exact fun x _ => ih x (hc x) le
  | ask x k ih => exact ⟨by have := hc.1; omega, fun r => ih r (hc.2 r) (by have := hc.1; omega)⟩
theorem addsNoCall : AddsNoCall := by
  intro p Q α R d A o n
  refine ⟨fun h => ?_, fun h => by simpa [Door.shut, Door.gated] using (Prog.Calls.serve (d.step_calls o) h {}).map⟩
  suffices ∀ G, Law.Calls o (Prod.fst <$> A.serve d.step G) n from this _
  induction A generalizing n with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun G b e => ih b n (h b e) G
  | ask x k ih =>
    intro G
    rw [Prog.ask_eq, serve_seq, serve_call, map_bind]
    exact law_bind (d.step_calls o x G) (fun r => ih r.1 _ (h.2 r.1) r.2) (by have := h.1; omega)

/-- The approval that a move needs. -/
def Door.needs (d : Door p R) (x : Q) (G : Gate p) : Option (Approval p) :=
  (d.opens x).bind fun y => (G.joined y.1 y.2.1).map fun l => (⟨y.1, l, l.msg⟩ : Approval p)
/-- The host of `Door.prompt`. -/
def Door.prompter (d : Door p R) : (x : Bytes ⊕ Q) → Gate p → Announcer p R (Two (fun _ => Out) R x × Gate p)
  | .inl z, G => (·, G) <$> call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inl z)
  | .inr x, G => do
    (d.needs x G).elim (pure ()) fun a => call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inr (.inr a))
    (fun r => (r, G.join (d.joins x r))) <$> call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inr (.inl x))
theorem Door.prompt_eq (d : Door p R) (A : Mover R α) : d.prompt A = Prod.fst <$> A.serve d.prompter {} := by
  unfold Door.prompt; dsimp only; congr
theorem Gate.join_joined {G G' : Gate p} (e : G.joined = G'.joined) (x) : (G.join x).joined = (G'.join x).joined := by
  rcases x with _ | ⟨j, l⟩ <;> simp [Gate.join, e]
theorem Gate.join_given (G : Gate p) (x) : (G.join x).given = G.given := by rcases x with _ | ⟨j, l⟩ <;> rfl
/-- The gate after the approval that a move needs. -/
def Door.primed (d : Door p R) (x : Q) (G : Gate p) : Gate p := (d.needs x G).elim G fun a => { G with given := insert a G.given }
theorem Door.primed_joined (d : Door p R) (x G) : (d.primed x G).joined = G.joined := by unfold Door.primed; cases d.needs x G <;> rfl
/-- A move with its approval passes the gate. -/
theorem Door.prompter_step (d : Door p R) (x : Q) {G G' : Gate p} (e : G.joined = G'.joined) : (d.prompter (.inr x) G').serve d.step G =
    (fun r => ((r, G'.join (d.joins x r)), (d.primed x G).join (d.joins x r))) <$> call (R := Two (fun _ => Out) R) (.inr x) := by
  have same : d.needs x G' = d.needs x G := by simp only [Door.needs, e]
  have pass : ∀ y ∈ d.opens x, ¬ (d.primed x G).Waits y.1 y.2.1 := by
    rintro y hy ⟨l, hl, no⟩
    rw [d.primed_joined] at hl
    have : d.needs x G = some ⟨y.1, l, l.msg⟩ := by
      simp only [Door.needs, show d.opens x = some y from hy, Option.bind_some, show G.joined y.1 y.2.1 = some l from hl, Option.map_some]
    exact no (by simp [Door.primed, this])
  have := d.step_open pass
  simp only [Door.prompter, same, serve_seq, serve_map, serve_call]
  unfold Door.primed at this ⊢
  cases n : d.needs x G <;> rw [n] at this <;> simp only [Option.elim, serve_pure, serve_call, pure_bind] at this ⊢
  · rw [this, Functor.map_map]
  · rw [show d.step (.inr (.inr _)) G = pure ((), _) from rfl, pure_bind, this, Functor.map_map]
theorem transparent : Transparent := by
  intro p Q α R d A
  rw [Door.shut, Door.gated, Door.prompt_eq]
  suffices ∀ G G' : Gate p, G.joined = G'.joined → Prod.fst <$> (Prod.fst <$> A.serve d.prompter G').serve d.step G = A from this _ _ rfl
  induction A using Prog.induction_do with
  | hp a => exact fun _ _ _ => rfl
  | hs β l k ih => exact fun G G' e => congrArg (Prog.draw l) (funext fun b => ih b G G' e)
  | hc x k ih =>
    intro G G' e
    rw [serve_seq, serve_call, map_bind, serve_seq, map_bind]
    rcases x with z | x
    · simp only [Door.prompter, Door.step, serve_map, serve_call, bind_map_left, Functor.map_map]
      exact congrArg _ (funext fun r => by simpa only [serve_map, Functor.map_map] using ih r G G' e)
    · rw [d.prompter_step x e, bind_map_left]
      exact congrArg _ (funext fun r => ih r _ _ (Gate.join_joined ((d.primed_joined x G).trans e) _))

end LateApproval
