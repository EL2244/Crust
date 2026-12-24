import Common.Hops.Proof.Eval
import MoulinHelped.Adaptive.Proof.MoreBox
/-! # The steps of the simulator draw nothing and keep the list of draws, but for the streams of a new session -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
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

/-- The notes keep the number of draws. If b is set, they keep all but the records. -/
def Still (b : Bool) (n n₁ : Notes G) : Prop := n₁.coins.length = n.coins.length ∧
  (b → n₁.coins = n.coins ∧ n₁.masks = n.masks ∧ n₁.sent = n.sent ∧ n₁.sums = n.sums ∧ n₁.extra = n.extra)
variable {b : Bool}
theorem Still.refl : Still b n n := ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
theorem Still.trans {n₂ : Notes G} (h : Still b n n₁) (h' : Still b n₁ n₂) : Still b n n₂ := ⟨h'.1.trans h.1, fun e =>
  let ⟨a₁, a₂, a₃, a₄, a₅⟩ := h.2 e; let ⟨c₁, c₂, c₃, c₄, c₅⟩ := h'.2 e
  ⟨c₁.trans a₁, c₂.trans a₂, c₃.trans a₃, c₄.trans a₄, c₅.trans a₅⟩⟩
/-- The step draws nothing, keeps the notes, and each result meets U. -/
def Calm (b : Bool) (U : α → Prop) (p : Sims G α) : Prop := ∀ n, NoDraw (p n) ∧ Leaves (fun r => U r.1 ∧ Still b n r.2) (p n)
section
variable {U : α → Prop} {V : β → Prop} {p : Sims G α}
theorem Calm.pure {a : α} (h : U a) : Calm b U (pure a : Sims G α) := fun _ => ⟨trivial, h, .refl⟩
theorem Calm.bind {f : α → Sims G β} (h : Calm b U p) (hf : ∀ a, U a → Calm b V (f a)) (hn : ∀ a n, NoDraw (f a n)) : Calm b V (p >>= f) := fun n =>
  ⟨noDraw_bind (p := p n) (f := fun r => f r.1 r.2) (h n).1 fun r => hn r.1 r.2,
    leaves_bind (p := p n) (f := fun r => f r.1 r.2) (h n).2 fun r e => leaves_mono (hf r.1 e.1 r.2).2 fun _ e' => ⟨e'.1, e.2.trans e'.2⟩⟩
theorem Calm.seq {f : α → Sims G β} (h : Calm b U p) (hf : ∀ a, Calm b V (f a)) : Calm b V (p >>= f) :=
  h.bind (fun a _ => hf a) fun a n => (hf a n).1
theorem Calm.map {f : α → β} (h : Calm b U p) (hf : ∀ a, U a → V (f a)) : Calm b V (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind (fun a e => .pure (hf a e)) fun _ _ => trivial
theorem Calm.mono {U' : α → Prop} (h : Calm b U p) (hf : ∀ a, U a → U' a) : Calm b U' p :=
  fun n => ⟨(h n).1, leaves_mono (h n).2 fun _ e => ⟨hf _ e.1, e.2⟩⟩
theorem Calm.lift {q : OverIdeal α} (h : NoDraw q) (hU : Leaves U q) : Calm (G := G) b U fun n => (·, n) <$> q :=
  fun _ => ⟨noDraw_map _ h, leaves_map hU fun _ e => ⟨e, .refl⟩⟩
theorem Calm.over {σ : Type} {q : StateT σ (Sims G) α} {L : σ} (h : Calm b (fun _ => True) (q L)) (f : α → β) : Calm b (fun _ => True) ((f <$> q) L) :=
  h.seq (f := fun r => Pure.pure (f r.1, r.2)) fun _ => .pure trivial
theorem Calm.get : Calm b (fun _ => True) (get : Sims G (Notes G)) := fun _ => ⟨trivial, trivial, .refl⟩
theorem Calm.modify {f : Notes G → Notes G} (h : ∀ n, (f n).coins.length = n.coins.length) : Calm false (fun _ => True) (modify f : Sims G PUnit) :=
  fun n => ⟨trivial, trivial, h n, nofun⟩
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
theorem noDraw_step (key : KeyInfo) (a : OnlineRun G) (q : List ℕ × Bytes) (secret : OutputShares) (x : Step) (M : Mat) :
    NoDraw (Sim.step key a q secret x M) := by
  unfold Sim.step
  refine noDraw_bind (noDraw_each fun τ => ?_) fun _ => trivial
  cases x with
  | other | commit | release | tag => trivial
  | w A img => dsimp only; split_ifs; exacts [noDraw_map _ (noDraw_under _ _), trivial]
  | testValue c => dsimp only; cases c τ; exacts [trivial, noDraw_map _ (noDraw_under _ _)]
  | accept c => dsimp only; cases c τ; exacts [trivial, noDraw_map _ (noDraw_under _ _)]
theorem leaves_via {U : α → Prop} {p : X α} (h : Leaves U p) : Leaves U (viaIdeal p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem serve_side (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.fast = s.fast) (s.serve a x) := by
  cases x with
  | matrix | weights | spend | offsets => exact leaves_map (leaves_any _) fun _ _ => rfl
  | store | report => rfl
theorem steps_calm {γ : Type} (c : Prop) [Decidable c] (z : Ora) (d : z.Ans) (q : z.Ans → OverIdeal OutputShares) (hq : ∀ M, NoDraw (q M)) (f : OutputShares → γ)
    {U : γ → Prop} (hf : ∀ v, U (f v)) : let p : OverIdeal γ := do
      let M ← if c then viaIdeal (call z) else pure d
      let v ← q M
      pure (f v)
    NoDraw p ∧ Leaves U p := by
  have e (M) : NoDraw (q M >>= fun v => pure (f v)) ∧ Leaves U (q M >>= fun v => pure (f v)) :=
    ⟨noDraw_bind (hq M) fun _ => trivial, leaves_bind (leaves_any _) fun v _ => hf v⟩
  dsimp only
  split_ifs
  · exact ⟨noDraw_bind (noDraw_viaIdeal (noDraw_call _)) fun M => (e M).1, leaves_bind (leaves_any _) fun M _ => (e M).2⟩
  · exact e _
theorem calm_ahead [Bad] (a : OnlineRun G) (x : Step) (s : State G) : Calm b (fun r => r.fast = s.fast) (Sim.ahead a x s) := by
  intro n
  unfold Sim.ahead
  split
  · split
    · exact steps_calm _ (.a _) 0 _ (fun _ => noDraw_step ..) _ fun _ => ⟨rfl, .refl⟩
    · exact ⟨trivial, rfl, .refl⟩
  · exact ⟨trivial, rfl, .refl⟩
theorem calm_close [Bad] (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) : Calm false (fun _ => True) (Sim.close a f s) := by
  intro n
  unfold Sim.close
  dsimp only
  split
  · split
    · exact steps_calm _ (.a _) 0 _ (fun _ => noDraw_step ..) _ fun _ => ⟨trivial, rfl, nofun⟩
    · exact ⟨trivial, trivial, .refl⟩
  · exact ⟨trivial, trivial, .refl⟩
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
theorem calm_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Calm b (fun r => r.2.fast = s.fast) (State.settle (Sim.hooksAt D) c p s) := by
  induction p generalizing s with
  | done | fail => exact .pure rfl
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a =>
      exact (Calm.lift (noDraw_viaIdeal (noDraw_serve s a x)) (leaves_via (serve_side s a x))).bind
        (fun r e => (ih r.1 r.2).mono fun _ e' => e'.trans e) fun r n => (ih r.1 r.2 n).1
  | send f k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a => exact (@calm_ahead G b (Bad.of D) a f.step s).bind (fun r e => .pure e) fun _ _ => trivial
theorem calm_enter (e : Entry G) (s : State G) : Calm b (fun r => r.2.fast = s.fast) (State.enter (Sim.hooksAt D) e s) := by
  unfold State.enter
  dsimp only
  split
  · exact ((Calm.pure (U := fun _ => True) trivial).map (V := fun _ => True) fun _ _ => trivial).seq fun _ => calm_settle _ _ _
  · exact (Calm.pure (U := fun _ => True) trivial).seq fun _ => calm_settle _ _ _
  · exact (Calm.pure (U := fun _ => True) trivial).seq fun _ => calm_settle _ _ _
omit [Bad] in
theorem calm_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : Calm b (fun _ => True) (State.peek (Sim.hooksAt D) a s p) := by
  induction p with
  | ask z k ih => exact (Calm.lift (noDraw_viaIdeal (noDraw_serve s a z)) (leaves_any _)).seq fun r => ih r.1
  | _ => exact .pure trivial
theorem calm_answer (x : OnlineMove G) (old : ¬ Four (.online x)) (s : State G) :
    Calm b (fun r => r.2.fast = s.fast) (State.answer (Sim.hooksAt D) x s) := by
  cases x with
  | ora z => exact (Calm.lift (noDraw_viaIdeal (noDraw_call z)) (leaves_any _)).map fun _ _ => rfl
  | look => exact .pure rfl
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · rename_i y _
        cases y with
        | inl => exact .pure rfl
        | inr => exact calm_settle _ _ _
      · exact .pure rfl
    · exact .pure rfl
  | sign c ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs <;> first | exact calm_settle _ _ _ | exact .pure rfl
      · exact .pure rfl
    · exact .pure rfl
  | fastSign | fastNext => exact absurd trivial old
  | peek c r =>
    simp only [State.answer]
    split
    · exact (calm_peek _ _ _).map fun _ _ => rfl
    · exact .pure rfl
omit [Bad] in
theorem calm_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : Calm b (fun r => r.2.fast = s.fast) (State.open (Sim.hooksAt D) c ts msg s) := by
  unfold State.open
  split
  · split
    · split_ifs
      · exact (calm_settle _ _ _).map fun _ e => e
      · exact .pure rfl
    · exact .pure rfl
  · exact .pure rfl
end

/-! ## Rounds of four -/
theorem calm_spend (a : OnlineRun G) (k) : Calm false (fun _ => True) (Sim.spend a k) := fun n => by
  refine ⟨trivial, trivial, ?_, nofun⟩
  cases n.moved[a.own.1]?.bind fun y => n.coins[y.k]?.map (y.k, ·) with
  | none => rfl
  | some y => exact List.length_set
theorem calm_say [Bad] (u : Vals) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : Calm false (fun _ => True) (Sim.say u a f x s) := by
  have rest (y : Vals) : Calm false (fun _ => True) (do
      modify fun n : Notes G => { n with sent := update n.sent a.transcript (update (n.sent a.transcript) a.party y) }
      pure (s.formed a f (y + x)) : Sims G _) := (Calm.modify fun _ => by rfl).seq fun _ => .pure trivial
  unfold Sim.say
  dsimp only
  split_ifs
  · exact ((calm_close a f s).seq fun _ => Calm.get.seq fun _ => .pure (U := fun _ => True) trivial).seq rest
  · exact (Calm.pure (U := fun _ => True) trivial).seq rest
theorem calm_pad (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (L) :
    Calm false (fun _ => True) (((Sim.roundsAt F D).hooks (Sim.hooksAt D)).pad a f x s L) := by
  simp only [Rounds.hooks]
  refine Calm.seq (U := fun _ => True) ?_ fun r => ?_
  · cases L.lookup a.transcript with
    | none =>
      exact Calm.map (U := fun _ => True) ((calm_spend a _).seq fun _ => (Calm.modify fun _ => by rfl).seq fun _ => .pure trivial) fun _ _ => trivial
    | some π => exact .pure trivial
  · split_ifs
    · refine Calm.map (U := fun _ => True) ((calm_spend a _).seq fun v => ?_) fun _ _ => trivial
      unfold Sim.roundAt
      split_ifs
      exacts [.pure trivial, @calm_say G (Bad.of D) _ _ _ _ _]
    · exact .pure trivial
theorem calm_brief (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) (L) :
    Calm false (fun _ => True) (State.fastSettle ((Sim.roundsAt F D).hooks (Sim.hooksAt D)) c x p s L) := by
  induction p generalizing s L with
  | done | fail => exact .pure trivial
  | ask z k ih =>
    rw [State.fastSettle]
    cases s.runs[c]? with
    | none => exact .pure trivial
    | some a =>
      exact ((Calm.lift (noDraw_viaIdeal (noDraw_serve s a z)) (leaves_any _)).map (V := fun _ => True) (f := (·, L)) fun _ _ => trivial).seq
        fun r => ih r.1.1 r.1.2 r.2
  | send f k ih =>
    rw [State.fastSettle]
    cases s.runs[c]? with
    | none => exact .pure trivial
    | some a => exact Calm.over (calm_pad a f x s L) _
theorem calm_patchRound (z : Stand G) (k : ℕ) : Calm false (fun y => ∃ l, y = { z with links := l }) (Stand.patchRound D j z k) := by
  unfold Stand.patchRound
  rcases z.links[k]? with _ | ⟨d, π⟩
  · exact .pure ⟨_, rfl⟩
  dsimp only [Option.elim]
  split
  · beta_reduce
    split
    all_goals try split_ifs
    all_goals refine Calm.seq (U := fun _ => True) ?_ fun _ => (Calm.modify fun _ => by rfl).seq fun _ => .pure ⟨_, rfl⟩
    all_goals first | exact .pure trivial | exact Calm.get.map fun _ _ => trivial |
      exact (@calm_close G (Bad.of _) _ _ _).seq fun _ => Calm.get.seq fun _ => .pure trivial
  · exact .pure ⟨_, rfl⟩
theorem calm_patchRounds (m : List ℕ) (z : Stand G) : Calm false (fun y => ∃ l, y = { z with links := l }) (m.foldlM (Stand.patchRound D j) z) := by
  induction m generalizing z with
  | nil => exact .pure ⟨_, rfl⟩
  | cons k m ih =>
    rw [List.foldlM_cons]
    exact (calm_patchRound z k).bind (fun _ ⟨_, e⟩ => (ih _).mono fun _ ⟨l', e'⟩ => ⟨l', by rw [e', e]⟩) fun y n => (ih y n).1
end MoulinHelped.Adaptive.More
