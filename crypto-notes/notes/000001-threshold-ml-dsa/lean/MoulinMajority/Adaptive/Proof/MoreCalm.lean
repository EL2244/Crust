import Common.Hops.Proof.Eval
import MoulinMajority.Adaptive.Proof.MoreBox
/-! # The steps of the simulator draw nothing and keep the list of draws, but for the streams of a new session -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
open Common.Hop (noDraw_bind noDraw_map noDraw_each noDraw_via noDraw_call noDraw_pure)
variable {α β : Type}

theorem leaves_bind {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {U : α → Prop} {V : β → Prop} (h : Leaves U p)
    (hf : ∀ a, U a → Leaves V (f a)) : Leaves V (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_any {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → β} {U : α → Prop} {V : β → Prop} (h : Leaves U p)
    (hf : ∀ a, U a → V (f a)) : Leaves V (f <$> p) := leaves_bind h hf
theorem leaves_mono {Q : Type} {R : Q → Type} {p : Prog Q R α} {U V : α → Prop} (h : Leaves U p) (hf : ∀ a, U a → V a) : Leaves V p :=
  bind_pure p ▸ leaves_bind h hf

/-- The step draws nothing, keeps the list of draws, and each result meets U. -/
def Calm (U : α → Prop) (p : Sims G α) : Prop := ∀ n, NoDraw (p n) ∧ Leaves (fun r => U r.1 ∧ r.2.coins = n.coins) (p n)
section
variable {U : α → Prop} {V : β → Prop} {p : Sims G α}
theorem Calm.pure {a : α} (h : U a) : Calm U (pure a : Sims G α) := fun _ => ⟨trivial, h, rfl⟩
theorem Calm.bind {f : α → Sims G β} (h : Calm U p) (hf : ∀ a, U a → Calm V (f a)) (hn : ∀ a n, NoDraw (f a n)) : Calm V (p >>= f) := fun n =>
  ⟨noDraw_bind (p := p n) (f := fun r => f r.1 r.2) (h n).1 fun r => hn r.1 r.2,
    leaves_bind (p := p n) (f := fun r => f r.1 r.2) (h n).2 fun r e => leaves_mono (hf r.1 e.1 r.2).2 fun _ e' => ⟨e'.1, e'.2.trans e.2⟩⟩
theorem Calm.seq {f : α → Sims G β} (h : Calm U p) (hf : ∀ a, Calm V (f a)) : Calm V (p >>= f) :=
  h.bind (fun a _ => hf a) fun a n => (hf a n).1
theorem Calm.map {f : α → β} (h : Calm U p) (hf : ∀ a, U a → V (f a)) : Calm V (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind (fun a e => .pure (hf a e)) fun _ _ => trivial
theorem Calm.lift {q : OverIdeal α} (h : NoDraw q) : Calm (G := G) (fun _ => True) fun n => (·, n) <$> q :=
  fun _ => ⟨noDraw_map _ h, leaves_map (leaves_any _) fun _ _ => ⟨trivial, rfl⟩⟩
end

theorem noDraw_viaIdeal {p : X α} (h : NoDraw p) : NoDraw (viaIdeal p) := noDraw_via h fun _ => noDraw_call _
theorem noDraw_under (of : ℕ) (x : IdealSigner.Step) : NoDraw (under of x) := noDraw_call _
theorem noDraw_hash (y : Bytes) : NoDraw (hash y) := noDraw_call _
attribute [local irreducible] NoDraw each in
theorem noDraw_pick (r : Row) (A : Mat) (mu : Bytes) (v : Digits) : NoDraw (pickOffset r hash A mu v) := by
  unfold pickOffset
  refine noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_hash _)) fun _ => ?_
  exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_hash _)) fun _ => noDraw_pure _
attribute [local irreducible] NoDraw each pickOffset in
theorem noDraw_serve (s : State G) (a : OnlineRun G) (x : Ask) : NoDraw (s.serve a x) := by
  cases x with
  | matrix | weights => exact noDraw_map _ (noDraw_call _)
  | spend => exact noDraw_map _ (noDraw_bind (noDraw_hash _) fun _ => noDraw_bind (noDraw_hash _) fun _ => noDraw_pure _)
  | offsets r A mu wt =>
    refine noDraw_map _ (noDraw_each fun τ => ?_)
    cases wt τ with
    | none => exact noDraw_pure _
    | some v => exact noDraw_pick r A mu v
  | store | report => exact noDraw_pure _
theorem noDraw_step (key : KeyInfo) (a : OnlineRun G) (secret : OutputShares) (x : Step) (M : Mat) : NoDraw (Sim.step key a secret x M) := by
  unfold Sim.step
  refine noDraw_bind (noDraw_each fun τ => ?_) fun _ => trivial
  cases x with
  | other | commit => trivial
  | w A img => dsimp only; split_ifs; exacts [noDraw_map _ (noDraw_under _ _), trivial]
  | testValue c => dsimp only; cases c τ; exacts [trivial, noDraw_map _ (noDraw_under _ _)]
  | accept c => dsimp only; cases c τ; exacts [trivial, noDraw_map _ (noDraw_under _ _)]
theorem calm_ahead [Bad] (a : OnlineRun G) (x : Step) (s : State G) : Calm (fun _ => True) (Sim.ahead a x s) := by
  intro n
  unfold Sim.ahead
  split
  · split
    · have e (M : Mat) (key y) (f : OutputShares → State G × Notes G) (hf : ∀ v, (f v).2.coins = n.coins) :
          NoDraw (Sim.step key a y x M >>= fun v => pure (f v)) ∧ Leaves (fun r => True ∧ r.2.coins = n.coins) (Sim.step key a y x M >>= fun v => pure (f v)) :=
        ⟨noDraw_bind (noDraw_step ..) fun _ => trivial, leaves_bind (leaves_any _) fun v _ => ⟨trivial, hf v⟩⟩
      dsimp only
      split_ifs
      · exact ⟨noDraw_bind (noDraw_viaIdeal (noDraw_call _)) fun M => (e M _ _ _ fun _ => rfl).1,
          leaves_bind (leaves_any _) fun M _ => (e M _ _ _ fun _ => rfl).2⟩
      · exact e _ _ _ _ fun _ => rfl
    · exact ⟨trivial, trivial, rfl⟩
  · exact ⟨trivial, trivial, rfl⟩
theorem noDraw_opening [Bad] (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (c : Coins G) : NoDraw (Sim.opening w a κ k c) := by
  unfold Sim.opening
  dsimp only
  split
  · split
    · exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_under _ _) fun _ => noDraw_bind (noDraw_under _ _) fun _ =>
        noDraw_bind (noDraw_under _ _) fun _ => noDraw_bind (noDraw_under _ _) fun _ => trivial
    · exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_under _ _)) fun _ => trivial
    · trivial
  · trivial

section
variable [Bad]
omit [Bad] in
theorem calm_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Calm (fun _ => True) (State.settle (Sim.hooksAt D) c p s) := by
  induction p generalizing s with
  | done | fail => exact .pure trivial
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .pure trivial
    | some a => exact (Calm.lift (noDraw_viaIdeal (noDraw_serve s a x))).seq fun r => ih r.1 r.2
  | send f k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .pure trivial
    | some a => exact (@calm_ahead G (Bad.of D) a f.step s).seq fun r => .pure trivial
theorem calm_enter (e : Entry G) (s : State G) : Calm (fun _ => True) (State.enter (Sim.hooksAt D) e s) := by
  unfold State.enter
  dsimp only
  split
  · exact ((Calm.pure (U := fun _ => True) trivial).map (V := fun _ => True) fun _ _ => trivial).seq fun _ => calm_settle _ _ _
  · exact (Calm.pure (U := fun _ => True) trivial).seq fun _ => calm_settle _ _ _
  · exact (Calm.pure (U := fun _ => True) trivial).seq fun _ => calm_settle _ _ _
theorem calm_answer (x : OnlineMove G) (s : State G) : Calm (fun _ => True) (State.answer (Sim.hooksAt D) x s) := by
  cases x with
  | ora z => exact (Calm.lift (noDraw_viaIdeal (noDraw_call z))).map fun _ _ => trivial
  | look => exact .pure trivial
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · rename_i y _
        cases y with
        | inl => exact .pure trivial
        | inr => exact calm_settle _ _ _
      · exact .pure trivial
    · exact .pure trivial
  | sign c ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs <;> first | exact calm_settle _ _ _ | exact .pure trivial
      · exact .pure trivial
    · exact .pure trivial
omit [Bad] in
theorem calm_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Calm (fun _ => True) (State.open (Sim.hooksAt D) c ts msg s) := by
  unfold State.open
  split
  · split
    · split_ifs
      · exact (calm_settle _ _ _).map fun _ _ => trivial
      · exact .pure trivial
    · exact .pure trivial
  · exact .pure trivial
end
end MoulinMajority.Adaptive.More
