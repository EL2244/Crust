import Gyre.Engine.Proof.Natural
/-! # The shape of a batch before its lock -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {S α : Type}

/-- A program with a hole for its rest: sums and challenges, then the echo, the ends and the lock. The function w reads the
argument of the rest from the transcript. -/
inductive Hole : ((α → Plan S) → Plan S) → (View p → Option α) → Prop
  | sum (v : List S) (F : List Fq → (α → Plan S) → Plan S) (w) :
      (∀ o, Hole (F o) fun V => w (.sums o :: V)) → Hole (fun k => .sum v fun o => F o k) w
  | coin (F : Ext Fq → (α → Plan S) → Plan S) (w) :
      (∀ r, Hole (F r) fun V => w (.coin r :: V)) → Hole (fun k => .coin fun r => F r k) w
  | stop (w) : Hole (fun _ => .stop) w
  | ends (v : List S) (a : α) (w) : (∀ V, w V = some a) → Hole (fun k => .echo (.show v [] (lockIf (k a)))) w

section Build
variable [CommRing S] [Algebra Fq S]
theorem hole_fold (n m : ℕ) (w : ℕ → Ext Fq) (l X Y : ℕ → Ext S) (Z : Ext S) (a : α)
    (F : Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → (α → Plan S) → Plan S)
    (h : ∀ r X Y Z, Hole (F r X Y Z) fun _ : View p => some a) :
    Hole (fun k => fold n m w l X Y Z fun r X Y Z => F r X Y Z k) fun _ : View p => some a :=
  .sum _ _ _ fun _ => .coin _ _ fun _ => h ..
omit [CommRing S] [Algebra Fq S] in
theorem hole_ends (a : α) (r : Ext Fq) (F G : ℕ → Ext S) (E : Ext S) :
    Hole (fun k : α → Plan S => ends (k a) r F G E) fun _ : View p => some a := by
  unfold ends
  by_cases h : r = 0
  · simp only [if_pos h]; exact .stop _
  · simp only [if_neg h]; exact .ends _ a _ fun _ => rfl
theorem hole_folds (τ : ℕ → S) (a : α) (i m : ℕ) (w : ℕ → Ext Fq) (X Y : ℕ → Ext S) (Z : Ext S) :
    Hole (fun k : α → Plan S => folds τ (k a) i m w X Y Z) fun _ : View p => some a := by
  have last : ∀ X Y Z, Hole (fun k : α → Plan S => lastFold τ (k a) X Y Z) fun _ : View p => some a := fun X Y Z =>
    hole_fold _ _ _ _ _ _ _ a (fun r F G E k => ends (k a) r F G E) (hole_ends a)
  induction i generalizing m w X Y Z with
  | zero => simp only [folds_last _ _ _ _ (.inl rfl)]; exact last ..
  | succ i ih =>
    match m with
    | 0 => simp only [folds_last _ _ _ 0 (.inr (by omega))]; exact last ..
    | 1 => simp only [folds_last _ _ _ 1 (.inr (by omega))]; exact last ..
    | m + 2 =>
      simp only [folds_succ]
      exact hole_fold _ _ _ _ _ _ _ a (fun _ X Y Z k => folds τ (k a) i ((m + 17) / 16) (fun _ => .of 1) X Y Z)
        fun _ X Y Z => ih ..
theorem hole_check (τ : ℕ → S) (cs : List (Claim S)) (a : α) :
    Hole (fun k : α → Plan S => check τ cs (k a)) fun _ : View p => some a := by
  unfold check
  by_cases h : 16 ^ 6 < cs.length
  · simp only [if_pos h]; exact .stop _
  · simp only [if_neg h]; exact .coin _ _ fun γ => hole_folds ..
theorem hole_bySums (τ : ℕ → S) (c : Circ S α) (cs : List (Claim S)) :
    Hole (fun k : α → Plan S => bySums (fun a cs => check τ cs (k a)) c cs) (walk c : View p → _) := by
  induction c generalizing cs with
  | ret a =>
    have : (walk (.ret a : Circ S α) : View p → _) = fun _ => some a := by funext V; cases V <;> rfl
    rw [this]; exact hole_check ..
  | ask r c ih => exact .sum _ _ _ fun o => ih o _
theorem hole_batch (τ : ℕ → S) (c : Circ S α) : Hole (batch τ c) (walk c : View p → _) := hole_bySums τ c []
end Build

theorem Hole.settle {F} {w : View p → Option α} (h : Hole (S := S) F w) (k) : (F k).settle = (F k, false) := by
  cases h <;> rfl
theorem Hole.sum_run {v : List S} {F : List Fq → (α → Plan S) → Plan S} {w : View p → Option α} (h : ∀ o, Hole (S := S) (F o) fun V => w (.sums o :: V)) (k e V) :
    (Plan.sum v fun o => F o k).run (e :: V : View p) = match e with | .sums o => (F o k).run V | _ => (.stop, false) := by
  rw [Plan.run_cons, Plan.after_eq]
  cases e <;> simp only [Plan.pre, (h _).settle, Bool.false_or] <;> simp [Plan.settle, Plan.stop_run]
theorem Hole.coin_run {F : Ext Fq → (α → Plan S) → Plan S} {w : View p → Option α} (h : ∀ r, Hole (S := S) (F r) fun V => w (.coin r :: V)) (k e V) :
    (Plan.coin fun r => F r k).run (e :: V : View p) = match e with | .coin r => (F r k).run V | _ => (.stop, false) := by
  rw [Plan.run_cons, Plan.after_eq]
  cases e <;> simp only [Plan.pre, (h _).settle, Bool.false_or] <;> simp [Plan.settle, Plan.stop_run]
/-- The run from the echo on. -/
def tailRun (v : List S) (k : Plan S) : View p → Plan S × Bool
  | [] => (.echo (.show v [] (lockIf k)), false)
  | [.echoed] => (.show v [] (lockIf k), false)
  | .echoed :: .shown o :: V => if endsMeet o then ((k.run V).1, true) else (.stop, false)
  | _ => (.stop, false)
theorem tail_run (v : List S) (k : Plan S) (V : View p) : (Plan.echo (.show v [] (lockIf k))).run V = tailRun v k V := by
  match V with
  | [] => rfl
  | [e] => cases e <;> rfl
  | e :: e' :: V =>
    rw [Plan.run_cons, Plan.run_cons, Plan.after_eq, Plan.after_eq]
    cases e <;> cases e' <;> simp only [Plan.pre, Plan.settle, tailRun, Plan.stop_run, Bool.or_self]
    rename_i o
    rcases Classical.em (endsMeet o) with h | h
    · rw [lockIf_pos _ h, if_pos h]; rfl
    · rw [lockIf_neg _ h, if_neg h, Plan.stop_run]; rfl
/-- The four cases of the run from the echo on. -/
theorem tail_cases (v : List S) (V : View p) : V = [] ∨ V = [.echoed] ∨
    (∃ o W, V = .echoed :: .shown o :: W ∧ ∀ k : Plan S, tailRun v k V = ((k.run W).1, true)) ∨
    (V ≠ [] ∧ ∀ k : Plan S, tailRun v k V = (.stop, false)) := by
  match V with
  | [] => exact .inl rfl
  | [e] => cases e <;> simp [tailRun]
  | e :: e' :: V =>
    cases e <;> cases e' <;> try exact .inr (.inr (.inr ⟨by simp, fun _ => rfl⟩))
    rename_i o
    rcases Classical.em (endsMeet o) with h | h
    · exact .inr (.inr (.inl ⟨o, V, rfl, fun _ => if_pos h⟩))
    · exact .inr (.inr (.inr ⟨by simp, fun _ => if_neg h⟩))

variable {F : (α → Plan S) → Plan S} {w : View p → Option α}
theorem Hole.before (h : Hole F w) (k k' : α → Plan S) (V : View p) (hV : ((F k).run V).2 = false) :
    ((F k').run V).2 = false ∧ ((F k).run V).1.front = ((F k').run V).1.front ∧
      ((F k).run V).1.front.1 ∈ ({0, 1, 2, 3, 8} : Set ℕ) := by
  induction h generalizing V with
  | sum v F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front]
    | cons e V =>
      simp only [Hole.sum_run h] at hV ⊢
      cases e <;> first | exact ih _ V hV | simp [Plan.front]
  | coin F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front]
    | cons e V =>
      simp only [Hole.coin_run h] at hV ⊢
      cases e <;> first | exact ih _ V hV | simp [Plan.front]
  | stop w => simp [Plan.stop_run, Plan.front]
  | ends v a w h =>
    simp only [tail_run] at hV ⊢
    rcases tail_cases v V with rfl | rfl | ⟨o, W, _, e⟩ | ⟨_, e⟩
    · simp [tailRun, Plan.front]
    · simp [tailRun, Plan.front]
    · simp [e] at hV
    · simp [e, Plan.front]
theorem Hole.locks (h : Hole F w) (k : α → Plan S) (V : View p) (hV : (F k).LocksAt V) :
    ∃ a V₀ o, w V = some a ∧ ((F k).run V).1 = k a ∧ V = V₀ ++ [.echoed, .shown o] ∧ ((F k).run V₀).1.front.1 = 2 := by
  induction h generalizing V with
  | sum v F w h ih =>
    obtain ⟨h1, h2⟩ := hV
    match V with
    | [] => simp [Plan.run_nil] at h1
    | [e] => simp only [Hole.sum_run h] at h1; cases e <;> simp [Plan.run_nil] at h1
    | e :: e' :: V =>
      rw [List.dropLast_cons_cons] at h2
      simp only [Hole.sum_run h] at h1 h2 ⊢
      cases e <;> try (simp at h1; done)
      obtain ⟨a, V₀, o, e1, e2, e3, e4⟩ := ih _ _ ⟨h1, h2⟩
      exact ⟨a, _ :: V₀, o, e1, e2, by rw [e3]; rfl, by rw [Hole.sum_run h]; exact e4⟩
  | coin F w h ih =>
    obtain ⟨h1, h2⟩ := hV
    match V with
    | [] => simp [Plan.run_nil] at h1
    | [e] => simp only [Hole.coin_run h] at h1; cases e <;> simp [Plan.run_nil] at h1
    | e :: e' :: V =>
      rw [List.dropLast_cons_cons] at h2
      simp only [Hole.coin_run h] at h1 h2 ⊢
      cases e <;> try (simp at h1; done)
      obtain ⟨a, V₀, o, e1, e2, e3, e4⟩ := ih _ _ ⟨h1, h2⟩
      exact ⟨a, _ :: V₀, o, e1, e2, by rw [e3]; rfl, by rw [Hole.coin_run h]; exact e4⟩
  | stop w => simp [Plan.LocksAt, Plan.stop_run] at hV
  | ends v a w h =>
    obtain ⟨h1, h2⟩ := hV
    simp only [tail_run] at h1 h2 ⊢
    rcases tail_cases v V with rfl | rfl | ⟨o, W, rfl, e⟩ | ⟨_, e⟩
    · simp [tailRun] at h1
    · simp [tailRun] at h1
    · cases W with
      | nil => exact ⟨a, [], o, h _, by rw [e]; rfl, rfl, rfl⟩
      | cons x W =>
        have hm : endsMeet o := by by_contra hn; simp only [tailRun, if_neg hn] at h1; simp at h1
        rw [List.dropLast_cons_cons, List.dropLast_cons_cons] at h2
        simp only [tailRun, if_pos hm] at h2; simp at h2
    · simp [e] at h1
theorem Hole.oneEcho (h : Hole F w) (k : α → Plan S) (V V' : View p) (hp : V <+: V') (hV : ((F k).run V').2 = false)
    (h1 : ((F k).run V).1.front.1 = 2) (h2 : ((F k).run V').1.front.1 = 2) : V = V' := by
  induction h generalizing V V' with
  | sum v F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front] at h1
    | cons e V =>
      obtain ⟨U, rfl⟩ := hp
      rw [List.cons_append] at hV h2 ⊢
      simp only [Hole.sum_run h] at hV h1 h2
      cases e <;> first | exact congrArg _ (ih _ _ _ ⟨U, rfl⟩ hV h1 h2) | simp [Plan.front] at h1
  | coin F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front] at h1
    | cons e V =>
      obtain ⟨U, rfl⟩ := hp
      rw [List.cons_append] at hV h2 ⊢
      simp only [Hole.coin_run h] at hV h1 h2
      cases e <;> first | exact congrArg _ (ih _ _ _ ⟨U, rfl⟩ hV h1 h2) | simp [Plan.front] at h1
  | stop w => simp [Plan.stop_run, Plan.front] at h1
  | ends v a w h =>
    simp only [tail_run] at hV h2
    rcases tail_cases v V' with rfl | rfl | ⟨o, W, rfl, e⟩ | ⟨_, e⟩
    · exact List.prefix_nil.1 hp
    · simp [tailRun, Plan.front] at h2
    · simp [e] at hV
    · simp [e, Plan.front] at h2
theorem Hole.showAfter (h : Hole F w) (k : α → Plan S) (V : View p) (hV : ((F k).run V).2 = false)
    (h1 : ((F k).run V).1.front.1 = 3) : ∃ V₀, V = V₀ ++ [.echoed] ∧ ((F k).run V₀).1.front.1 = 2 := by
  induction h generalizing V with
  | sum v F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front] at h1
    | cons e V =>
      simp only [Hole.sum_run h] at hV h1
      cases e <;> try (simp [Plan.front] at h1; done)
      obtain ⟨V₀, e1, e2⟩ := ih _ _ hV h1
      exact ⟨_ :: V₀, by rw [e1]; rfl, by rw [Hole.sum_run h]; exact e2⟩
  | coin F w h ih =>
    cases V with
    | nil => simp [Plan.run_nil, Plan.front] at h1
    | cons e V =>
      simp only [Hole.coin_run h] at hV h1
      cases e <;> try (simp [Plan.front] at h1; done)
      obtain ⟨V₀, e1, e2⟩ := ih _ _ hV h1
      exact ⟨_ :: V₀, by rw [e1]; rfl, by rw [Hole.coin_run h]; exact e2⟩
  | stop w => simp [Plan.stop_run, Plan.front] at h1
  | ends v a w h =>
    simp only [tail_run] at hV h1
    rcases tail_cases v V with rfl | rfl | ⟨o, W, rfl, e⟩ | ⟨_, e⟩
    · simp [tailRun, Plan.front] at h1
    · exact ⟨[], rfl, rfl⟩
    · simp [e] at hV
    · simp [e, Plan.front] at h1
theorem shape : Shape := fun _ _ _ _ _ τ c k k' V =>
  have h := hole_batch τ c
  ⟨h.before k k' V, h.locks k V, fun V' => h.oneEcho k V V', h.showAfter k V⟩
/-- A locked transcript has a first place at which it locks. -/
theorem Plan.exists_locksAt (c : Plan S) (V : View p) (h : (c.run V).2 = true) : ∃ V₀, V₀ <+: V ∧ c.LocksAt V₀ := by
  induction V using List.reverseRecOn with
  | nil => simp [Plan.run_nil] at h
  | append_singleton V e ih =>
    cases hV : (c.run V).2
    · exact ⟨_, List.prefix_refl _, h, by simpa using hV⟩
    · obtain ⟨V₀, h1, h2⟩ := ih hV; exact ⟨V₀, h1.trans (List.prefix_append _ _), h2⟩
end Gyre.Engine
