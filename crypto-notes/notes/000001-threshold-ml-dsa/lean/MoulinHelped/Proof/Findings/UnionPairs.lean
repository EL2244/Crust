import Moulin.Proof.Layer.Prim.Law
import MoulinHelped.Proof.Findings.Empty
open Common.Hop Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {Q : Type} {R : Q → Type} {α β : Type}

def Always (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Always P (k b)
  | .ask _ k => ∀ r, Always P (k r)

theorem always_true (p : Prog Q R α) : Always (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih

theorem always_mono {P P' : α → Prop} (h : ∀ a, P a → P' a) (p : Prog Q R α) : Always P p → Always P' p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun hk b => ih b (hk b)
  | ask x k ih => exact fun hk r => ih r (hk r)

theorem always_bind {P' : α → Prop} {P : β → Prop} (p : Prog Q R α) (f : α → Prog Q R β) (hp : Always P' p)
    (hf : ∀ a, P' a → Always P (f a)) : Always P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

def HAlways (P : β → Prop) (q : Coordinator G β) : Prop := ∀ m, Always (fun r => P r.1) (q m)

theorem hAlways_pure {P : β → Prop} {a : β} (h : P a) : HAlways (G := G) P (pure a) := fun _ => h

theorem hAlways_any (q : Coordinator G β) : HAlways (fun _ => True) q := fun _ => always_mono (fun _ _ => trivial) _ (always_true _)

theorem hAlways_bind {γ : Type} {P' : β → Prop} {P : γ → Prop} (q : Coordinator G β) (f : β → Coordinator G γ) (hq : HAlways P' q)
    (hf : ∀ a, P' a → HAlways P (f a)) : HAlways P (q >>= f) := fun m =>
  always_bind (q m) (fun r => f r.1 r.2) (hq m) fun r hr => hf r.1 hr r.2

theorem hAlways_map {γ : Type} {P : γ → Prop} (q : Coordinator G β) (g : β → γ) (hg : ∀ a, P (g a)) : HAlways P (g <$> q) := by
  rw [← bind_pure_comp]
  exact hAlways_bind q _ (hAlways_any q) fun a _ => hAlways_pure (hg a)

theorem hAlways_map' {γ : Type} {P' : β → Prop} {P : γ → Prop} (q : Coordinator G β) (g : β → γ) (hq : HAlways P' q)
    (hg : ∀ a, P' a → P (g a)) : HAlways P (g <$> q) := by
  rw [← bind_pure_comp]
  exact hAlways_bind q _ hq fun a ha => hAlways_pure (hg a ha)

theorem hAlways_ite {P : β → Prop} {c : Prop} [Decidable c] {a b : Coordinator G β} (ha : HAlways P a) (hb : HAlways P b) :
    HAlways P (if c then a else b) := by split_ifs <;> assumption

def Good2 (f : Finding G) : Prop := ∀ e ∈ f.disputes, #e ≤ 2

theorem taken_good (t : Task G) (w : Party G → Response G) (due : Response G → Prop) (S : Finset (Party G) := t.parties) : Good2 (sortMessages t w due S) := by
  intro e he
  simp only [sortMessages, List.mem_filterMap] at he
  obtain ⟨j, -, hj⟩ := he
  split at hj
  · split_ifs at hj with hi
    · cases hj
      exact (card_insert_le _ _).trans (by simp)
  · cases hj

theorem ended_good (t : Task G) (h : RoundLog G) (w : Party G → Response G) : Good2 (h.ended t w) := by
  unfold RoundLog.ended
  dsimp only
  split_ifs
  · exact taken_good t w _
  · intro e he
    simp only [List.mem_filterMap] at he
    obtain ⟨x, -, hx⟩ := he
    split_ifs at hx
    cases hx
    exact (card_insert_le _ _).trans (by simp)
  · intro e he
    simp at he

theorem ending_good (t : Task G) (h : RoundLog G) (c : Party G → ℕ) : HAlways Good2 (h.discloseAndReplay t c) := by
  rw [endsSplit]
  exact hAlways_map _ _ fun y => ended_good t h y.2.1

theorem early_good (t : Task G) (key : KeyInfo) : ∀ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ),
    HAlways (fun y => ∀ f ∈ y.getLeft?, Good2 f) (coordBeforeCommit t key p h v c) := by
  intro p
  induction p with
  | done κ => intro h v c; exact hAlways_pure (by simp)
  | fail => intro h v c; exact hAlways_map' _ _ (ending_good t h c) fun f hf f' hf' => by cases hf'; exact hf
  | ask x k ih => exact x.elim
  | send s k ih =>
    intro h v c
    unfold coordBeforeCommit
    dsimp only
    refine hAlways_bind _ _ (hAlways_any _) fun x _ => ?_
    obtain ⟨a, w, at'⟩ := x
    dsimp only
    have last : ∀ (c' : Party G → ℕ) (h' : RoundLog G) (v' : View G) (x1 : Broadcast G) (x2 : Party G → Vals) (h1 : RoundLog G),
        HAlways (fun y => ∀ f ∈ y.getLeft?, Good2 f)
          (if h.rounds.length = 3 ∧ (RoundLog.audit t h1 v.broadcast fun j => (w j).body).1 ≠ [] then
              pure (Sum.inl { blamed := (RoundLog.audit t h1 v.broadcast fun j => (w j).body).1 })
            else if h.rounds.length = 3 ∧ ¬(RoundLog.audit t h1 v.broadcast fun j => (w j).body).2 ∨
              h.rounds.length = 2 ∧ ¬ RoundLog.SquaresOk t h1 fun j => (w j).body then Sum.inl <$> RoundLog.discloseAndReplay t h' c'
            else coordBeforeCommit t key (k x1 x2) h' v' c') := by
      intro c' h' v' x1 x2 h1
      split_ifs
      · exact hAlways_pure fun f hf => by cases hf; intro e he; simp at he
      · exact hAlways_map' _ _ (ending_good t h' c') fun f hf f' hf' => by cases hf'; exact hf
      · exact ih _ _ h' v' c'
    refine hAlways_ite (hAlways_pure fun f hf => by cases hf; exact taken_good t w _) (hAlways_ite ?_ ?_)
    all_goals refine hAlways_bind _ _ (hAlways_any _) fun h1 _ => hAlways_ite ?_ (hAlways_ite ?_ ?_)
    all_goals first
      | exact hAlways_bind _ _ (hAlways_any _) fun r _ => last _ _ _ _ _ _
      | (split <;> exact hAlways_bind _ _ (hAlways_any _) fun r _ => last _ _ _ _ _ _)

theorem late_good (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (due : Option Vals), HAlways (fun y => ∀ f ∈ y.getLeft?, Good2 f) (coordAfterCommit t i S p v x new opens c due) := by
  intro p
  induction p with
  | done b =>
    intro v x new opens c due
    unfold coordAfterCommit
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => hAlways_pure ?_
    intro f hf
    split_ifs at hf <;> first | (cases hf; exact fun e he => taken_good t _ (fun _ => True) S e he) | cases hf
  | fail =>
    intro v x new opens c due
    unfold coordAfterCommit
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => hAlways_pure ?_
    intro f hf
    split_ifs at hf <;> first | (cases hf; exact fun e he => taken_good t _ (fun _ => True) S e he) | cases hf
  | ask z k ih =>
    intro v x new opens c due
    unfold coordAfterCommit
    exact hAlways_bind _ _ (hAlways_any _) fun y _ => ih _ _ _ _ _ _ _
  | send s k ih =>
    intro v x new opens c due
    unfold coordAfterCommit
    dsimp only
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => ?_
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    split_ifs
    all_goals first
      | exact hAlways_pure fun f hf => by cases hf; exact taken_good t w _ S
      | exact hAlways_pure fun f hf => by cases hf; intro e he; simp at he
      | exact hAlways_pure fun f hf => by cases hf
      | skip
    all_goals split
    all_goals first
      | exact ih _ _ _ _ _ _ _ _
      | exact hAlways_pure fun f hf => by cases hf; all_goals (intro e he; simp at he)

theorem brief_good (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G))
    (new : Bool) (c : Party G → ℕ), HAlways (fun y => ∀ f ∈ y, Good2 f) (fastSession t i S p v x new c) := by
  intro p
  induction p with
  | done b =>
    intro v x new c
    unfold fastSession
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => hAlways_pure fun f hf => ?_
    split_ifs at hf <;> first | (cases hf; exact fun e he => taken_good _ _ (fun _ => True) S e he) | cases hf
  | fail =>
    intro v x new c
    unfold fastSession
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => hAlways_pure fun f hf => ?_
    split_ifs at hf <;> first | (cases hf; exact fun e he => taken_good _ _ (fun _ => True) S e he) | cases hf
  | ask z k ih =>
    intro v x new c
    unfold fastSession
    exact hAlways_bind _ _ (hAlways_any _) fun y _ => ih _ _ _ _ _
  | send s k ih =>
    intro v x new c
    unfold fastSession
    refine hAlways_bind _ _ (hAlways_any _) fun y _ => ?_
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    refine hAlways_ite (hAlways_pure fun f hf => by cases hf; exact taken_good _ w _ S) ?_
    split_ifs <;> (try split) <;> first | exact ih _ _ _ _ _ _ | exact hAlways_pure fun f hf => by cases hf

theorem waves_good (t : Task G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ∀ (n : ℕ) (p : ReadyBatch) (signed : Bool),
    HAlways (fun y => ∀ f ∈ y.1, Good2 f) (signingSessions t i S c n p signed) := by
  intro n
  induction n with
  | zero => intro p signed; exact hAlways_pure fun f hf => by cases hf
  | succ n ih =>
    intro p signed
    unfold signingSessions
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    split
    · refine hAlways_bind (P' := fun y => ∀ f ∈ Sum.getLeft? y, Good2 f) _ _ (hAlways_ite (hAlways_map' _ _ (brief_good t i S _ _ _ _ _)
        fun r hr f hf => ?_) (late_good t i S _ _ _ _ _ _ _)) fun y hy => ?_
      · cases r <;> cases hf
        exact hr _ rfl
      split
      · exact hAlways_pure hy
      · exact hAlways_bind _ _ (hAlways_any _) fun _ _ => ih _ _
    · exact hAlways_pure fun f hf => by cases hf

theorem batch_good (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) :
    HAlways (fun y => ∀ f ∈ y.1, Good2 f) (batch S i key K n) := by
  unfold batch
  refine hAlways_bind _ _ (early_good _ key _ _ _ _) fun y hy => ?_
  split
  · refine hAlways_bind _ _ (late_good _ i _ _ _ _ _ _ _ _) fun y' hy' => ?_
    split
    · exact waves_good _ i _ _ n _ false
    · exact hAlways_pure hy'
  · exact hAlways_pure hy

theorem always_serve {Q' σ : Type} {R' : Q' → Type} {P : α → Prop} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    ∀ (p : Prog Q R α) (s : σ), Always P p → Always (fun r => P r.1) (p.serve H s) := by
  intro p
  induction p with
  | ret a => intro s h; exact h
  | draw q k ih => intro s h b; exact ih b s (h b)
  | ask x k ih =>
    intro s h
    exact always_bind (H x s) _ (always_true _) fun r _ => ih r.1 r.2 (h r.1)

theorem val_zero {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (bad : α → Prop) :
    ∀ (p : Prog Q R α) (s : σ), Always (fun a => ¬ bad a) p →
      Hop.val h (fun a _ => if bad a then (1 : ENNReal) else 0) p s = 0 := by
  intro p
  induction p with
  | ret a => intro s hp; rw [Tool.Hyb.val_ret, if_neg hp]
  | draw q k ih =>
    intro s hp; rw [Tool.Hyb.val_draw]
    simp only [fun b => ih b s (hp b)]
    exact Tool.Hyb.avg_const _ _
  | ask x k ih =>
    intro s hp; rw [Tool.Hyb.val_ask]
    have e : (fun (r : R x × σ) => Hop.val h (fun a _ => if bad a then (1 : ENNReal) else 0) (k r.1) r.2) = fun _ => 0 :=
      funext fun r => ih r.1 r.2 (hp r.1)
    rw [e]
    exact Tool.Hyb.avg_const _ _

end MoulinHelped.Find
